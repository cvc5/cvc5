#!/usr/bin/env python3
###############################################################################
# This file is part of the cvc5 project.
#
# Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
# in the top-level source directory and their institutional affiliations.
# All rights reserved.  See the file COPYING in the top-level source
# directory for licensing information.
# #############################################################################
##
"""
Runs benchmark and checks for correct exit status and output.
"""

import argparse
import collections
import difflib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading
import time

g_args = None

# For maximum reliability, we get a fully qualified path for the executable.
# Bash is only needed to run shell commands (e.g., scrubbers). Executables
# given as a list of arguments are run directly, without a shell: spawning a
# shell for every process is expensive on some platforms (e.g., MSYS2 bash on
# Windows).
bash_bin = shutil.which("bash")

class Color:
    BLUE = "\033[94m"
    GREEN = "\033[92m"
    YELLOW = "\033[93m"
    RED = "\033[91m"
    ENDC = "\033[0m"

is_windows = sys.platform.startswith('win')

class BulletSymbol:
    # On Windows, the special characters cause this error:
    #   UnicodeEncodeError: 'charmap' codec can't encode character
    # when ctest runs the Python script
    INFO = "▶ " if not is_windows else "> "
    OK = "✓ " if not is_windows else "> "
    ERROR = "✖ " if not is_windows else "> "

def print_info(msg):
    print(Color.BLUE + BulletSymbol.INFO + msg + Color.ENDC)

def print_ok(msg):
    print(Color.GREEN + BulletSymbol.OK + msg + Color.ENDC)

def print_error(err):
    print(Color.RED + BulletSymbol.ERROR + err + Color.ENDC)

class Tester:

    def __init__(self, name):
        self.name = name

    def applies(self, benchmark_info):
        return True

    def check_exit_status(self, expected_exit_status, exit_status, output,
                          error, flags):
        if is_timeout(exit_status, output, error):
            print_error("Timeout")
            return EXIT_SKIP if g_args.skip_timeout else EXIT_TIMEOUT
        elif exit_status == EXIT_SKIP:
            return EXIT_SKIP
        elif exit_status != expected_exit_status:
            print_error(
                'Unexpected exit status: expected "{}" but got "{}"'.format(
                    expected_exit_status, exit_status))
            return EXIT_FAILURE
        return EXIT_OK

    def run(self, benchmark_info):
        """Prints information about the test that is about to run and then
        calls the internal run method to execute the test."""

        print()
        print_info(self.name)
        print("  Flags: {}".format(benchmark_info.command_line_args))
        return self.run_internal(benchmark_info)

    def run_internal(self, benchmark_info):
        """Runs cvc5 on a given benchmark and checks the output."""

        output, error, exit_status = run_benchmark(benchmark_info)
        exit_code = self.check_exit_status(benchmark_info.expected_exit_status,
                                           exit_status, output, error,
                                           benchmark_info.command_line_args)

        if exit_code == EXIT_SKIP or exit_code == EXIT_TIMEOUT:
            return exit_code

        if benchmark_info.compare_outputs and output != benchmark_info.expected_output:
            print_error("Unexpected output difference")
            print("  " + "=" * 78)
            print_diff(output, benchmark_info.expected_output)
            print("  " + "=" * 78)
            exit_code = EXIT_FAILURE
        if benchmark_info.compare_outputs and error != benchmark_info.expected_error:
            print_error("Unexpected error output difference")
            print("  " + "=" * 78)
            print_diff(error, benchmark_info.expected_error)
            print("  " + "=" * 78)
            exit_code = EXIT_FAILURE
        if exit_code == EXIT_OK:
            print_ok("OK")
        return exit_code

    def strip_proof_body(self, output):
        # strip the unsat and parentheses
        if not output.startswith("unsat\n(\n".encode()) or not output.endswith("\n)\n".encode()):
            print_error("Failed to parse result for proof")
            return output, EXIT_FAILURE
        output = output[8:-2]
        return output, EXIT_OK


################################################################################
# The testers
#
# Testers use `Tester` as a base class and implement `applies()` and
# `run_internal()` methods. The `applies()` method returns `True` if a tester
# applies to a given benchmark and `run_internal()` runs the actual test. Most
# testers can invoke the `run_internal()` method in the base class, which calls
# the cvc5 binary with a set of arguments and checks the expected output (both
# stdout and stderr) as well as the exit status.
#
# To add a new tester, add a class and add it to the `g_tester` dictionary.
################################################################################


class BaseTester(Tester):

    def __init__(self):
        super().__init__("base")

    def run_internal(self, benchmark_info):
        return super().run_internal(benchmark_info)


class UnsatCoreTester(Tester):

    def __init__(self):
        super().__init__("unsat-core")
        pass

    def applies(self, benchmark_info):
        return (
            benchmark_info.benchmark_ext != ".sy"
            and "unsat" in benchmark_info.expected_output.split()
            and "--no-produce-unsat-cores" not in benchmark_info.command_line_args
            and "--no-check-unsat-cores" not in benchmark_info.command_line_args
            and "--check-unsat-cores" not in benchmark_info.command_line_args
            and "sygus-inference" not in benchmark_info.benchmark_content
            and "--unconstrained-simp" not in benchmark_info.command_line_args
        )

    def run_internal(self, benchmark_info):
        return super().run_internal(
            benchmark_info._replace(
                command_line_args=benchmark_info.command_line_args
                + ["--check-unsat-cores"]
            )
        )


class ProofTester(Tester):

    def __init__(self):
        super().__init__("proof")

    def applies(self, benchmark_info):
        expected_output_lines = benchmark_info.expected_output.split()
        return (
            benchmark_info.benchmark_ext != ".sy"
            and "unsat" in benchmark_info.expected_output.split()
        )

    def run_internal(self, benchmark_info):
        return super().run_internal(
            benchmark_info._replace(
                command_line_args=benchmark_info.command_line_args +
                ["--check-proofs",
                 "--proof-check=lazy"]
            )
        )

class AletheTester(Tester):
    def __init__(self):
        super().__init__("alethe")

    def applies(self, benchmark_info):
        return (
            benchmark_info.benchmark_ext != ".sy"
            and benchmark_info.expected_output.strip() == "unsat"
        )

    def run_internal(self, benchmark_info):
        exit_code = EXIT_OK
        # alethe is not supported in safe mode
        if benchmark_info.safe_mode:
            return EXIT_SKIP
        with tempfile.NamedTemporaryFile(suffix=".smt2.proof") as tmpf:
            cvc5_args = benchmark_info.command_line_args + [
                "--dump-proofs",
                "--proof-format=alethe",
                "--proof-granularity=dsl-rewrite",
                "--proof-alethe-testing"
            ]
            # remove duplicates
            cvc5_args = list(dict.fromkeys(cvc5_args))
            output, error, exit_status = run_process(
                [benchmark_info.cvc5_binary]
                + cvc5_args
                + [benchmark_info.benchmark_basename],
                benchmark_info.benchmark_dir,
                benchmark_info.timeout,
            )
            if (re.search(r'Proof unsupported by Alethe', output.decode()) or re.search(r'Proof unsupported by Alethe', error.decode())):
                return EXIT_SKIP
            exit_code = self.check_exit_status(EXIT_OK, exit_status, output,
                                               error, cvc5_args)
            if exit_code != EXIT_OK:
                return exit_code
            # strip the unsat and parentheses
            output, exit_code = self.strip_proof_body(output)
            if exit_code == EXIT_FAILURE:
                return EXIT_FAILURE
            tmpf.write(output)
            tmpf.flush()
            output, error = output.decode(), error.decode()
            original_file = benchmark_info.benchmark_dir + '/' + benchmark_info.benchmark_basename
            carcara_args = [
                "--allow-int-real-subtyping",
                "--expand-let-bindings",
                "--allowed-rules",
                "undefined",
                "la_mult_sign",
                "la_mult_abs_comparison",
                "--rare-file",
                benchmark_info.carcara_rare,
            ]
            output, error, exit_status = run_process(
                [benchmark_info.carcara_binary] + ["check"] +
                carcara_args + [tmpf.name] + [original_file],
                benchmark_info.benchmark_dir,
                timeout=benchmark_info.timeout,
            )
            output, error = output.decode(), error.decode()
            exit_code = self.check_exit_status(EXIT_OK, exit_status, output,
                                               error, cvc5_args)
            if exit_code != EXIT_OK:
                return exit_code
            if "valid" not in output:
                print_error("Invalid proof")
                print()
                print_outputs(output, error)
                return EXIT_FAILURE
        if exit_code == EXIT_OK:
            print_ok("OK")
        return exit_code

class CpcTesterBase(Tester):
    """Base class for the testers that check proofs in the Cooperating Proof
    Calculus (CPC). Subclasses generate the proof via `gen_proof` and pass it
    to their proof checker."""

    def applies(self, benchmark_info):
        return (
            benchmark_info.benchmark_ext != ".sy"
            and benchmark_info.expected_output.strip() == "unsat"
        )

    def gen_proof(self, benchmark_info, cvc5_args):
        """Runs cvc5 to generate a CPC proof for the given benchmark. Returns
        a pair, where the first component is the body of the proof (as bytes)
        and the second is the exit code, which is EXIT_OK if the proof was
        generated successfully."""
        output, error, exit_status = run_process(
            [benchmark_info.cvc5_binary]
            + cvc5_args
            + [benchmark_info.benchmark_basename],
            benchmark_info.benchmark_dir,
            benchmark_info.timeout,
        )
        exit_code = self.check_exit_status(EXIT_OK, exit_status, output,
                                           error, cvc5_args)
        if exit_code != EXIT_OK:
            return output, exit_code
        # strip the unsat and parentheses
        output, exit_code = self.strip_proof_body(output)
        if exit_code != EXIT_OK:
            return output, exit_code
        if (b"step" not in output) and (b"assume" not in output):
            print_error("Empty proof")
            return output, EXIT_FAILURE
        return output, EXIT_OK


def eo_string_literal(s):
    """Returns `s` as a string literal for Eunoia commands such as include and
    reference. As in SMT-LIB, a double quote is escaped by doubling it."""
    return '"' + s.replace('"', '""') + '"'


def get_ethos_max_code_point_args(benchmark_info):
    """Returns the options to pass to Ethos so that its maximum code point
    corresponds to the alphabet given by strings-alpha-card=N, if it is set on
    the command line or by a set-option command in the benchmark. The CPC
    signature relies on eo::max_code_point being N-1. Ethos requires the
    maximum code point to be at least 127; for smaller alphabets, cvc5 does not
    print the proof steps that depend on it."""
    cvc5_args = benchmark_info.command_line_args
    card = None
    for i, arg in enumerate(cvc5_args):
        if arg.startswith("--strings-alpha-card="):
            card = arg[len("--strings-alpha-card="):]
        elif arg == "--strings-alpha-card" and i + 1 < len(cvc5_args):
            card = cvc5_args[i + 1]
    # commands are executed after the command line options are processed, hence
    # they take precedence
    content = re.sub(r";.*", "", benchmark_info.benchmark_content)
    set_options = re.findall(
        r"\(\s*set-option\s+:strings-alpha-card\s+\"?(\d+)\"?\s*\)", content)
    if set_options:
        card = set_options[-1]
    if card is None or not card.isdigit():
        return []
    card = int(card)
    if card < 128 or card == 196608:
        return []
    return ["--max-code-point=" + str(card - 1)]


class CpcTester(CpcTesterBase):

    def __init__(self):
        super().__init__("cpc")

    def get_smt2_commands(self, benchmark_info):
        """Yield top-level commands without their surrounding parentheses."""
        # Keep strings and quoted symbols as single tokens so embedded text
        # cannot be mistaken for a command. Ignore comments between tokens.
        tokens = re.findall(
            r';[^\n]*|"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s();"|]+',
            benchmark_info.benchmark_content)
        tokens = [t for t in tokens if not t.startswith(";")]
        depth = 0
        start = 0
        for i, token in enumerate(tokens):
            if token == "(":
                if depth == 0:
                    start = i + 1
                depth += 1
            elif token == ")":
                depth -= 1
                if depth == 0:
                    yield tokens[start:i]

    def supports_reference(self, benchmark_info):
        """Whether ethos can check the proof against the benchmark as a
        reference file. Ethos does not support assertion scopes (push/pop) in
        reference files, hence this excludes benchmarks that request
        incremental solving or use scopes. It also excludes benchmarks that
        use (reset), since resetting in a reference file also clears the CPC
        signature. Note that (reset-assertions) is supported."""
        incremental = False
        for arg in benchmark_info.command_line_args:
            # Short flags may be bundled, e.g. -iq or -mi. Only flags without
            # arguments can precede i; -o... and -t... may contain i in a value.
            if arg == "--incremental" or re.match(r"-[vqmVhH]*i", arg):
                incremental = True
            elif arg == "--no-incremental":
                incremental = False
        return not incremental and not any(
            command == ["set-option", ":incremental", "true"]
            or (command and command[0] in ("push", "pop", "reset"))
            for command in self.get_smt2_commands(benchmark_info))

    def uses_real_only_logic(self, benchmark_info):
        """Whether numerals in the input denote reals rather than integers.

        We only read numerals as reals if the logic is restricted to real
        arithmetic. In other logics, e.g. ALL, cvc5 reads numerals as integers
        and allows them as arguments of real arithmetic, e.g. (> x 1) for a
        real x, whereas ethos requires the arguments to have the same type.
        Such benchmarks need "DISABLE-TESTER: cpc-reference", even if they
        use no integer terms otherwise. We do not read their numerals as
        reals, since ethos would then read every numeral of the benchmark,
        including those of integer terms, as a real."""
        # A command-line logic overrides the benchmark's set-logic command.
        logic = None
        args = benchmark_info.command_line_args
        for i, arg in enumerate(args):
            if arg.startswith("--force-logic="):
                logic = arg.split("=", 1)[1]
            elif arg == "--force-logic" and i + 1 < len(args):
                logic = args[i + 1]
        if logic is None:
            # Without (reset), which is not supported by reference checking,
            # a benchmark sets its logic at most once.
            logic = next((command[1].strip("|")
                          for command in self.get_smt2_commands(benchmark_info)
                          if len(command) == 2 and command[0] == "set-logic"),
                         None)
        # LRA, NRA (including NRAT), and RDL use reals. Integer arithmetic
        # fragments contain I, including the mixed fragments LIRA/NIRA/IRDL.
        return (logic is not None
                and any(fragment in logic for fragment in ("LRA", "NRA", "RDL"))
                and "I" not in logic)

    def run_internal(self, benchmark_info):
        with tempfile.NamedTemporaryFile() as tmpf:
            # Reference checking is enabled in safe builds only. These
            # builds disable the features that lack proof support, which
            # excludes most of the inputs that ethos cannot faithfully parse.
            # Benchmarks that are incremental or use (reset) use ordinary
            # proof checking, see supports_reference. Benchmarks can opt out
            # with "DISABLE-TESTER: cpc-reference", and whole runs with
            # "--tester-exc cpc-reference".
            reference = (benchmark_info.safe_mode
                         and benchmark_info.cpc_reference
                         and self.supports_reference(benchmark_info))
            normalize_num = reference and self.uses_real_only_logic(benchmark_info)
            cvc5_args = [
                "--dump-proofs",
                "--proof-print-conclusion",
            ] + (["--proof-print-reference"] if reference else []) \
              + benchmark_info.command_line_args
            proof, exit_code = self.gen_proof(benchmark_info, cvc5_args)
            if exit_code != EXIT_OK:
                return exit_code
            cpc_sig_dir = os.path.abspath(g_args.cpc_sig_dir)
            tmpf.write(("(include " + eo_string_literal(
                cpc_sig_dir + "/cpc/Cpc.eo") + ")").encode())
            # note this line is not necessary if in a safe build
            if not benchmark_info.safe_mode:
                tmpf.write(("(include " + eo_string_literal(
                    cpc_sig_dir + "/cpc/expert/CpcExpert.eo") + ")").encode())
            # Reference the original input file. This makes ethos check that
            # every assumption of the proof is an assertion of the original
            # benchmark, which additionally validates that cvc5 did not
            # silently change the input when parsing it. Note the proof was
            # generated with --proof-print-reference, hence it does not
            # redeclare the symbols of the benchmark; they come from the
            # reference file.
            if reference:
                benchmark_path = os.path.abspath(
                    os.path.join(benchmark_info.benchmark_dir,
                                 benchmark_info.benchmark_basename))
                tmpf.write(("(reference " + eo_string_literal(benchmark_path)
                            + ")").encode())
            if normalize_num:
                # Only the reference input uses implicit real numerals. The
                # generated proof already prints real literals explicitly and
                # still needs integer arguments, e.g. indices for and_elim.
                tmpf.write(b"(set-option :normalize-num false)")
            tmpf.write(proof)
            tmpf.flush()
            # Require a step concluding false, in addition to the non-empty
            # proof check in gen_proof.
            ethos_args = ["--require-proof-of-false"]
            if normalize_num:
                ethos_args.append("--normalize-num")
            output, error, exit_status = run_process(
                [benchmark_info.ethos_binary] + ethos_args +
                get_ethos_max_code_point_args(benchmark_info) +
                [tmpf.name],
                benchmark_info.benchmark_dir,
                timeout=benchmark_info.timeout,
            )
            output, error = output.decode(), error.decode()
            exit_code = self.check_exit_status(EXIT_OK, exit_status, output,
                                               error, cvc5_args)
            if exit_code != EXIT_OK:
                if exit_code == EXIT_FAILURE:
                    # print the output of ethos, which says why it failed, e.g.
                    # a step did not check or the proof did not conclude false.
                    print()
                    print_outputs(output, error)
                return exit_code
            # Proofs that contain trust steps are reported as "incomplete" by
            # ethos. These are tolerated, apart from in safe mode, where all
            # features that lack proof support are disabled and hence proofs
            # are expected to be complete.
            valid = ["correct"] if benchmark_info.safe_mode \
                else ["correct", "incomplete"]
            if not any(v in output for v in valid):
                print_error("Incomplete proof" if "incomplete" in output
                            else "Invalid proof")
                print()
                print_outputs(output, error)
                return EXIT_FAILURE
        if exit_code == EXIT_OK:
            print_ok("OK")
        return exit_code


class CpcKairosTester(CpcTesterBase):
    """Checks CPC proofs with the Kairos proof checker, which is proven to
    accept only proofs that the Logos proof checker accepts, and reports the
    same verdicts. In contrast to Ethos, Kairos does not read Eunoia
    signatures, but instead has the definition of CPC built in."""

    def __init__(self):
        super().__init__("cpc-kairos")

    def run_internal(self, benchmark_info):
        # Kairos only models the fragment of CPC that is covered by the base
        # signature, hence it is only applicable to safe builds.
        if not benchmark_info.safe_mode:
            print_info("Skipped: requires a safe build")
            return EXIT_SKIP
        # The maximum code point is fixed in Kairos, whereas the proof may
        # contain steps that depend on the alphabet.
        if get_ethos_max_code_point_args(benchmark_info):
            print_info("Skipped: requires the default alphabet of strings")
            return EXIT_SKIP
        # Kairos checks the CPC of the Logos commit it is pinned to, which is
        # the CPC of cvc5 only if cvc5 is pinned to the same commit. Otherwise
        # its verdicts say nothing about cvc5's proofs, so we fail before
        # generating a proof. The regress-cpc-kairos target performs the same
        # check once before running any regression.
        check_pin = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                 "..", "..", "..", "contrib",
                                 "get-kairos-checker")
        output, error, exit_status = run_process(
            ["bash", check_pin, "--check", benchmark_info.kairos_binary],
            benchmark_info.benchmark_dir, timeout=benchmark_info.timeout)
        if exit_status != EXIT_OK:
            print_error("Kairos does not refine the Logos commit cvc5 is "
                        "pinned to")
            print_outputs(output.decode(), error.decode())
            return EXIT_FAILURE
        with tempfile.NamedTemporaryFile(suffix=".cpc") as tmpf:
            # Kairos does not support trust steps. In a safe build,
            # --check-proofs implies --check-proofs-complete unless the
            # benchmark explicitly requests a granularity below dsl-rewrite.
            # Such coarse proofs may still be rejected by Kairos. We cannot
            # pass --check-proofs-complete directly, as it is an expert option.
            cvc5_args = [
                "--dump-proofs",
                "--proof-print-conclusion",
                "--check-proofs",
            ] + benchmark_info.command_line_args
            proof, exit_code = self.gen_proof(benchmark_info, cvc5_args)
            if exit_code != EXIT_OK:
                return exit_code
            # A benchmark may print more than one parenthesized block, e.g. if
            # it has several queries, or if it prints an unsat core or a
            # difficulty map in addition to its proof. Stripping the result
            # above then leaves the further blocks in the proof body, which
            # Kairos rejects as trailing input. A block always ends with a line
            # that consists of a single closing parenthesis, and the body no
            # longer contains the one that closed the first block, so any such
            # line means that a further block follows.
            if b"\n)\n" in b"\n" + proof:
                print_info("Skipped: benchmark prints more than one block")
                return EXIT_SKIP
            tmpf.write(proof)
            tmpf.flush()
            output, error, exit_status = run_process(
                [benchmark_info.kairos_binary] +
                [tmpf.name],
                benchmark_info.benchmark_dir,
                timeout=benchmark_info.timeout,
            )
            output, error = output.decode(), error.decode()
            exit_code = self.check_exit_status(EXIT_OK, exit_status, output,
                                               error, cvc5_args)
            if exit_code != EXIT_OK:
                # Kairos explains why it rejected a proof on standard error.
                if exit_code == EXIT_FAILURE:
                    print()
                    print_outputs(output, error)
                return exit_code
            # Kairos prints its verdict as the only line on standard output.
            # We do not accept the verdict "incomplete" here, since Kairos
            # must check a complete proof.
            if output.strip() != "correct":
                print_error("Invalid proof")
                print()
                print_outputs(output, error)
                return EXIT_FAILURE
        print_ok("OK")
        return EXIT_OK

class ModelTester(Tester):

    def __init__(self):
        super().__init__("model")

    def applies(self, benchmark_info):
        expected_output_lines = benchmark_info.expected_output.split()
        return (benchmark_info.benchmark_ext != ".sy"
                and ("sat" in expected_output_lines
                     or "unknown" in expected_output_lines)
                and "--no-debug-check-models"
                not in benchmark_info.command_line_args
                and "--no-check-models" not in benchmark_info.command_line_args
                and "--debug-check-models"
                not in benchmark_info.command_line_args)

    def run_internal(self, benchmark_info):
        return super().run_internal(
            benchmark_info._replace(
                command_line_args=benchmark_info.command_line_args
                + ["--debug-check-models"]
            )
        )


class SynthTester(Tester):

    def __init__(self):
        super().__init__("synth")

    def applies(self, benchmark_info):
        return (
            benchmark_info.benchmark_ext == ".sy"
            and "--no-check-synth-sol" not in benchmark_info.command_line_args
            and "--sygus-rr-synth" not in benchmark_info.command_line_args
            and "--sygus-rr-verify" not in benchmark_info.command_line_args
            and "--check-synth-sol" not in benchmark_info.command_line_args
        )

    def run_internal(self, benchmark_info):
        return super().run_internal(
            benchmark_info._replace(
                command_line_args=benchmark_info.command_line_args
                + ["--check-synth-sol"]
            )
        )


class AbductTester(Tester):

    def __init__(self):
        super().__init__("abduct")

    def applies(self, benchmark_info):
        return (
            benchmark_info.benchmark_ext != ".sy"
            and "--no-check-abducts" not in benchmark_info.command_line_args
            and "--check-abducts" not in benchmark_info.command_line_args
            and "get-abduct" in benchmark_info.benchmark_content
        )

    def run_internal(self, benchmark_info):
        return super().run_internal(
            benchmark_info._replace(
                command_line_args=benchmark_info.command_line_args + ["--check-abducts"]
            )
        )


class DumpTester(Tester):

    def __init__(self):
        super().__init__("dump")

    def applies(self, benchmark_info):
        return True

    def run_internal(self, benchmark_info):
        ext_to_lang = {
            ".smt2": "smt2",
            ".sy": "sygus",
        }

        tmpf_name = None
        with tempfile.NamedTemporaryFile(delete=False) as tmpf:
            dump_args = [
                "--parse-only",
                "-o",
                "raw-benchmark",
                "--output-lang={}".format(ext_to_lang[benchmark_info.benchmark_ext]),
            ]
            dump_output, dump_error, dump_exit_status = run_process(
                [benchmark_info.cvc5_binary]
                + benchmark_info.command_line_args
                + dump_args
                + [benchmark_info.benchmark_basename],
                benchmark_info.benchmark_dir,
                benchmark_info.timeout,
            )
            if is_timeout(dump_exit_status, dump_output, dump_error):
                print_error("Timeout")
                return EXIT_SKIP if g_args.skip_timeout else EXIT_TIMEOUT

            tmpf_name = tmpf.name
            tmpf.write(dump_output)

        if not tmpf_name:
            return EXIT_FAILURE

        exit_code = super().run_internal(
            benchmark_info._replace(
                command_line_args=benchmark_info.command_line_args
                + [
                    "--parse-only",
                    "--lang={}".format(ext_to_lang[benchmark_info.benchmark_ext]),
                ],
                benchmark_basename=tmpf.name,
                expected_exit_status=0,
                compare_outputs=False,
            )
        )
        os.remove(tmpf.name)
        return exit_code


g_testers = {
    "base": BaseTester(),
    "unsat-core": UnsatCoreTester(),
    "proof": ProofTester(),
    "model": ModelTester(),
    "synth": SynthTester(),
    "abduct": AbductTester(),
    "dump": DumpTester(),
    "alethe": AletheTester(),
    "cpc": CpcTester(),
    "cpc-kairos": CpcKairosTester()
}

g_default_testers = [
    "base",
    "unsat-core",
    "proof",
    "model",
    "synth",
    "abduct",
    "dump",
]

################################################################################

BenchmarkInfo = collections.namedtuple(
    "BenchmarkInfo",
    [
        "wrapper",
        "scrubber",
        "error_scrubber",
        "timeout",
        "cvc5_binary",
        "carcara_binary",
        "carcara_rare",
        "ethos_binary",
        "kairos_binary",
        "benchmark_dir",
        "benchmark_basename",
        "benchmark_ext",
        "benchmark_content",
        "expected_output",
        "expected_error",
        "expected_exit_status",
        "command_line_args",
        "compare_outputs",
        "safe_mode",
        "cpc_reference",
    ],
)

SCRUBBER = "SCRUBBER:"
ERROR_SCRUBBER = "ERROR-SCRUBBER:"
EXPECT = "EXPECT:"
EXPECT_ERROR = "EXPECT-ERROR:"
EXIT = "EXIT:"
COMMAND_LINE = "COMMAND-LINE:"
REQUIRES = "REQUIRES:"
DISABLE_TESTER = "DISABLE-TESTER:"
# Not a tester itself. Disabling it makes the cpc tester check proofs without
# referencing the original benchmark.
CPC_REFERENCE = "cpc-reference"

EXIT_OK = 0
EXIT_FAILURE = 1
EXIT_SKIP = 77
EXIT_TIMEOUT = 124
STATUS_TIMEOUT = EXIT_TIMEOUT
CTEST_TIMEOUT_ENV = "CVC5_REGRESSION_TIMEOUT_AS_CTEST_TIMEOUT"
CTEST_TIMEOUT_MARKER = "CVC5_REGRESSION_CTEST_TIMEOUT"
CTEST_TIMEOUT_SLEEP = 2
# Some testers run cvc5 plus an external checker or scrubbers.
CTEST_TIMEOUT_PROCESS_FACTOR = 4
CTEST_TIMEOUT_MARGIN = 60


def ctest_timeout_enabled():
    return os.environ.get(CTEST_TIMEOUT_ENV) == "1"


def emit_ctest_timeout_marker():
    print(CTEST_TIMEOUT_MARKER)
    sys.stdout.flush()
    sys.stderr.flush()


def ctest_timeout_watchdog():
    emit_ctest_timeout_marker()
    while True:
        time.sleep(CTEST_TIMEOUT_SLEEP)


def start_ctest_timeout_watchdog(timeout, num_tests):
    if not ctest_timeout_enabled():
        return None

    watchdog_timeout = int(
        timeout * max(1, num_tests) * CTEST_TIMEOUT_PROCESS_FACTOR
        + CTEST_TIMEOUT_MARGIN
    )
    watchdog = threading.Timer(max(1, watchdog_timeout), ctest_timeout_watchdog)
    watchdog.daemon = True
    watchdog.start()
    return watchdog


def is_timeout(exit_status, output, error):
    """Returns true if the process result indicates a timeout."""
    if exit_status == STATUS_TIMEOUT:
        return True

    for stream in (output, error):
        if isinstance(stream, bytes):
            stream = stream.decode(errors="replace")
        if "interrupted by timeout" in stream:
            return True
    return False


def print_colored(color, text):
    """Prints `text` in color `color`."""

    for line in text.splitlines():
        print(color + line + Color.ENDC)


def print_segment(color, text):
    """Prints colored `text` inside a border."""
    print("  " + "=" * 78)
    for line in text.splitlines():
        print("  " + color + line + Color.ENDC)
    print("  " + "=" * 78)
    print()


def print_outputs(stdout, stderr):
    """Prints standard output and error."""
    if stdout.strip() != "":
        print("  Output:")
        print_segment(Color.BLUE, stdout)
    if stderr.strip() != "":
        print("  Error output:")
        print_segment(Color.YELLOW, stderr)


def print_diff(actual, expected):
    """Prints the difference between `actual` and `expected`."""

    for line in difflib.unified_diff(expected.splitlines(),
                                     actual.splitlines(),
                                     "expected",
                                     "actual",
                                     lineterm=""):
        if line.startswith("+"):
            print_colored(Color.GREEN, "  " + line)
        elif line.startswith("-"):
            print_colored(Color.RED, "  " + line)
        else:
            print("  " + line)


def run_process(args, cwd, timeout, s_input=None):
    """Runs a process with a timeout `timeout` in seconds. `args` are the
    arguments to execute, `cwd` is the working directory and `s_input` is the
    input to be sent to the process over stdin. If `args` is a list, the
    executable is run directly (without a shell). If `args` is a string, it is
    executed as-is by bash (without additional escaping). Returns the output,
    the error output and the exit code of the process. If the process times
    out, the output and the error output are empty and the exit code is 124."""

    if isinstance(args, list):
        print("  $ {}".format(" ".join([shlex.quote(a) for a in args])))
        popen_args = args
    else:
        print("  $ {}".format(args))
        if bash_bin is None:
            raise FileNotFoundError(
                "Bash executable is required but not found.")
        # Instead of setting shell=True, we explicitly call bash. Using
        # shell=True seems to produce different exit codes on different
        # platforms under certain circumstances.
        popen_args = [bash_bin, "-c", args]
    out = bytes()
    err = bytes()
    exit_status = STATUS_TIMEOUT
    try:
        res = subprocess.run(
            popen_args,
            cwd=cwd,
            input=s_input,
            timeout=timeout,
            stderr=subprocess.PIPE,
            stdout=subprocess.PIPE,
        )
        out = res.stdout
        err = res.stderr
        exit_status = res.returncode
        # A process terminated by signal N has a negative return code -N.
        # Report it as 128 + N, as a shell would.
        if exit_status < 0:
            exit_status = 128 - exit_status
    except subprocess.TimeoutExpired:
        exit_status = STATUS_TIMEOUT

    return out, err, exit_status


def binary_cache_key(cvc5_binary):
    """Returns a key that identifies the current version of the binary
    `cvc5_binary`."""
    st = os.stat(cvc5_binary)
    return [os.path.abspath(cvc5_binary), st.st_size, st.st_mtime_ns]


def read_show_config_cache(cache_file, cvc5_binary):
    """Returns the output of `cvc5_binary --show-config` stored in
    `cache_file`, or None if there is no valid entry for the binary."""
    try:
        with open(cache_file, "r") as f:
            cache = json.load(f)
        if cache["key"] == binary_cache_key(cvc5_binary):
            return cache["output"]
    except (OSError, ValueError, KeyError, TypeError):
        pass
    return None


def write_show_config_cache(cache_file, cvc5_binary, output):
    """Stores the output of `cvc5_binary --show-config` in `cache_file`. The
    file is replaced atomically, since regressions run in parallel. Errors
    are ignored: the cache is only an optimization."""
    tmp_name = None
    try:
        cache = {"key": binary_cache_key(cvc5_binary), "output": output}
        with tempfile.NamedTemporaryFile("w",
                                         dir=os.path.dirname(cache_file),
                                         prefix=".show-config-",
                                         delete=False) as f:
            tmp_name = f.name
            json.dump(cache, f)
        os.replace(tmp_name, cache_file)
        tmp_name = None
    except OSError:
        pass
    finally:
        if tmp_name is not None:
            try:
                os.remove(tmp_name)
            except OSError:
                pass


def get_cvc5_features(cvc5_binary, timeout):
    """Returns a list of features supported by the cvc5 binary `cvc5_binary`.
    If a cache file is given with --cvc5-config-cache, the output of
    `cvc5 --show-config` is read from it when it is valid for the binary,
    which saves starting a process for every regression."""

    cache_file = g_args.cvc5_config_cache if g_args else None
    output = None
    if cache_file:
        output = read_show_config_cache(cache_file, cvc5_binary)

    if output is None:
        output, error, exit_status = run_process(
            [cvc5_binary, "--show-config"], None, timeout)
        if is_timeout(exit_status, output, error):
            print_error("Timeout")
            return None, None

        if isinstance(output, bytes):
            output = output.decode()

        if cache_file and exit_status == 0:
            write_show_config_cache(cache_file, cvc5_binary, output)

    features = []
    disabled_features = []
    for line in output.split("\n"):
        tokens = [t.strip() for t in line.split(":")]
        if len(tokens) == 2:
            key, value = tokens
            if value == "yes":
                features.append(key)
            elif value == "no":
                disabled_features.append(key)

    # Safe and stable builds are both "restricted" builds. This synthetic
    # feature allows a benchmark that is not admissible in either to be
    # excluded with a single "REQUIRES: unrestricted-mode".
    if "safe-mode" in features or "stable-mode" in features:
        disabled_features.append("unrestricted-mode")
    else:
        features.append("unrestricted-mode")

    return features, disabled_features

def check_scrubber(scrubber_error, scrubber):
    if len(scrubber_error) != 0:
        print_error("The scrubber's error output is not empty")
        print()
        print("  Command: {}".format(scrubber))
        print()
        print("  Error output")
        print("  " + "=" * 78)
        print(scrubber_error)
        print("  " + "=" * 78)
        return EXIT_FAILURE

def run_benchmark(benchmark_info):
    """Runs cvc5 on a benchmark with the given `benchmark_info`. It runs on the
    file `benchmark_basename` in the directory `benchmark_dir` using the binary
    `cvc5_binary` with the command line options `command_line_args`. The output
    is scrubbed using `scrubber` and `error_scrubber` for stdout and stderr,
    respectively."""

    bin_args = benchmark_info.wrapper[:]
    bin_args.append(benchmark_info.cvc5_binary)

    output = None
    error = None
    exit_status = None
    output, error, exit_status = run_process(
        bin_args
        + benchmark_info.command_line_args
        + [benchmark_info.benchmark_basename],
        benchmark_info.benchmark_dir,
        benchmark_info.timeout,
    )
    if is_timeout(exit_status, output, error):
        return (output, error, STATUS_TIMEOUT)

    # If a scrubber command has been specified then apply it to the output.
    scrubber_error = ""
    if benchmark_info.scrubber:
        output, scrubber_error, scrubber_exit_status = run_process(
            benchmark_info.scrubber,
            benchmark_info.benchmark_dir,
            benchmark_info.timeout,
            output,
        )
        if scrubber_exit_status == STATUS_TIMEOUT:
            return (output, scrubber_error, STATUS_TIMEOUT)
    # Make sure that the scrubber itself did not print anything to its error output
    check_result =  check_scrubber(scrubber_error, benchmark_info.scrubber)
    if check_result != None:
      return check_result

    scrubber_error = ""
    if benchmark_info.error_scrubber:
        error, scrubber_error, scrubber_exit_status = run_process(
            benchmark_info.error_scrubber,
            benchmark_info.benchmark_dir,
            benchmark_info.timeout,
            error,
        )
        if scrubber_exit_status == STATUS_TIMEOUT:
            return (output, scrubber_error, STATUS_TIMEOUT)
    # Make sure that the error scrubber itself did not print anything to its error output
    check_result =  check_scrubber(scrubber_error, benchmark_info.error_scrubber)
    if check_result != None:
      return check_result

    # Popen in Python 3 returns a bytes object instead of a string for
    # stdout/stderr.
    if isinstance(output, bytes):
        output = output.decode()
    if isinstance(error, bytes):
        error = error.decode()
    output = re.sub(r"^[ \t]*|\r", "", output.strip(), flags=re.MULTILINE)
    error = re.sub(r"^[ \t]*|\r", "", error.strip(), flags=re.MULTILINE)
    # qemu (used for arm nightlies) emits additional error output for non-zero exit codes
    error = re.sub(r"qemu: uncaught target signal.*", "", error).strip()
    return (output, error, exit_status)


def run_regression(
    testers,
    wrapper,
    cvc5_binary,
    carcara_binary,
    carcara_rare,
    ethos_binary,
    kairos_binary,
    benchmark_path,
    timeout,
    cpc_reference=True,
):
    """Determines the expected output for a benchmark, runs cvc5 on it using
    all the specified `testers` and then checks whether the output corresponds
    to the expected output. Optionally uses a wrapper `wrapper`. If
    `cpc_reference` is false, the cpc tester does not use reference checking,
    as for benchmarks with "DISABLE-TESTER: cpc-reference"."""
    if not os.access(cvc5_binary, os.X_OK):
        sys.exit('"{}" does not exist or is not executable'.format(cvc5_binary))
    if not os.path.isfile(benchmark_path):
        sys.exit('"{}" does not exist or is not a file'.format(benchmark_path))

    cvc5_features, cvc5_disabled_features = get_cvc5_features(cvc5_binary,
                                                              timeout)
    if cvc5_features is None:
        return EXIT_TIMEOUT

    basic_command_line_args = []

    benchmark_basename = os.path.basename(benchmark_path)
    benchmark_filename, benchmark_ext = os.path.splitext(benchmark_basename)
    benchmark_dir = os.path.dirname(benchmark_path)
    comment_char = "%"
    status_regex = None
    status_to_output = lambda s: s
    if benchmark_ext == ".smt2":
        status_regex = r"set-info\s*:status\s*(sat|unsat)"
        comment_char = ";"
    elif benchmark_ext == ".sy":
        comment_char = ";"
    else:
        sys.exit('"{}" must be *.smt2 or *.sy'.format(benchmark_basename))

    benchmark_lines = None
    with open(benchmark_path, "r") as benchmark_file:
        benchmark_lines = benchmark_file.readlines()
    benchmark_content = "".join(benchmark_lines)

    # Extract the metadata for the benchmark.
    scrubber = None
    error_scrubber = None
    expected_output = ""
    expected_error = ""
    expected_exit_status = None
    command_lines = []
    requires = []
    for line in benchmark_lines:
        # Skip lines that do not start with a comment character.
        if line[0] != comment_char:
            continue
        line = line[1:].lstrip()

        if line.startswith(SCRUBBER):
            scrubber = line[len(SCRUBBER) :].strip()
        elif line.startswith(ERROR_SCRUBBER):
            error_scrubber = line[len(ERROR_SCRUBBER) :].strip()
        elif line.startswith(EXPECT):
            expected_output += line[len(EXPECT) :].strip() + "\n"
        elif line.startswith(EXPECT_ERROR):
            expected_error += line[len(EXPECT_ERROR) :].strip() + "\n"
        elif line.startswith(EXIT):
            expected_exit_status = int(line[len(EXIT) :].strip())
        elif line.startswith(COMMAND_LINE):
            command_lines.append(line[len(COMMAND_LINE) :].strip())
        elif line.startswith(REQUIRES):
            requires.append(line[len(REQUIRES) :].strip())
        elif line.startswith(DISABLE_TESTER):
            disable_tester = line[len(DISABLE_TESTER) :].strip()
            if disable_tester == CPC_REFERENCE:
                cpc_reference = False
                continue
            if disable_tester not in g_testers:
                print("Unknown tester: {}".format(disable_tester))
                return EXIT_FAILURE
            if disable_tester in testers:
                testers.remove(disable_tester)
            if disable_tester == "proof":
                if "alethe" in testers:
                    testers.remove("alethe")
                if "cpc" in testers:
                    testers.remove("cpc")
            if disable_tester in ("proof", "cpc"):
                if "cpc-kairos" in testers:
                    testers.remove("cpc-kairos")

    expected_output = expected_output.strip()
    expected_error = expected_error.strip()

    # Expected output/expected error has not been defined in the metadata for
    # the benchmark. Try to extract the information from the benchmark itself.
    if expected_output == "" and expected_error == "":
        match = None
        if status_regex:
            match = re.findall(status_regex, benchmark_content)

        if match:
            expected_output = status_to_output("\n".join(match))
        elif expected_exit_status is None:
            # If there is no expected output/error and the exit status has not
            # been set explicitly, the benchmark is invalid.
            print_error('Cannot determine status of benchmark')
            return EXIT_FAILURE
    if expected_exit_status is None:
        expected_exit_status = 0

    if "CVC5_REGRESSION_ARGS" in os.environ:
        basic_command_line_args += shlex.split(os.environ["CVC5_REGRESSION_ARGS"])

    for req_feature in requires:
        is_negative = False
        if req_feature.startswith("no-"):
            req_feature = req_feature[len("no-") :]
            is_negative = True
        if req_feature not in (cvc5_features + cvc5_disabled_features):
            print_error(
                "Illegal requirement in regression: {}".format(req_feature))
            print("  Allowed requirements: {}".format(
                " ".join(cvc5_features + cvc5_disabled_features)))
            return EXIT_FAILURE
        if is_negative:
            if req_feature in cvc5_features:
                print_info("Skipped regression: not compatible with {}".format(
                    req_feature))
                return EXIT_SKIP if g_args.use_skip_return_code else EXIT_OK
        elif req_feature not in cvc5_features:
            print_info("Skipped regression: requires {}".format(req_feature))
            return EXIT_SKIP if g_args.use_skip_return_code else EXIT_OK

    if not command_lines:
        command_lines.append("")

    tests = []
    expected_output_lines = expected_output.split()
    command_line_args_configs = []
    for command_line in command_lines:
        args = shlex.split(command_line)
        all_args = basic_command_line_args + args

        command_line_args_configs.append(all_args)

        benchmark_info = BenchmarkInfo(
            wrapper=wrapper,
            scrubber=scrubber,
            error_scrubber=error_scrubber,
            timeout=timeout,
            cvc5_binary=cvc5_binary,
            carcara_binary=carcara_binary,
            carcara_rare=carcara_rare,
            ethos_binary=ethos_binary,
            kairos_binary=kairos_binary,
            benchmark_dir=benchmark_dir,
            benchmark_basename=benchmark_basename,
            benchmark_ext=benchmark_ext,
            benchmark_content=benchmark_content,
            expected_output=expected_output,
            expected_error=expected_error,
            expected_exit_status=expected_exit_status,
            command_line_args=all_args,
            compare_outputs=True,
            safe_mode=("safe-mode" in cvc5_features),
            cpc_reference=cpc_reference,
        )
        for tester_name, tester in g_testers.items():
            if tester_name in testers and tester.applies(benchmark_info):
                tests.append((tester, benchmark_info))

    if len(tests) == 0:
        print("Skipped regression: no tests to run")
        return EXIT_SKIP if g_args.use_skip_return_code else EXIT_OK

    # Run cvc5 on the benchmark with the different testers and check whether
    # the exit status, stdout output, stderr output are as expected.
    # Report a skip only if every tester skips.
    exit_code = EXIT_SKIP
    watchdog = start_ctest_timeout_watchdog(timeout, len(tests))
    try:
        for tester, benchmark_info in tests:
            test_exit_code = tester.run(benchmark_info)
            if exit_code == EXIT_FAILURE or test_exit_code == EXIT_FAILURE:
                exit_code = EXIT_FAILURE
            elif exit_code == EXIT_TIMEOUT or test_exit_code == EXIT_TIMEOUT:
                exit_code = EXIT_TIMEOUT
            elif test_exit_code == EXIT_OK:
                exit_code = EXIT_OK
    finally:
        if watchdog is not None:
            watchdog.cancel()

    return exit_code


def main():
    """Parses the command line arguments and then calls the core of the
    script."""

    global g_args

    parser = argparse.ArgumentParser(
        description="Runs benchmark and checks for correct exit status and output."
    )

    g_testers_keys = list(g_testers.keys())
    tester_choices = ["all"] + g_testers_keys
    parser.add_argument("--use-skip-return-code", action="store_true")
    parser.add_argument("--skip-timeout", action="store_true")
    parser.add_argument("--tester", choices=tester_choices, action="append")
    # cpc-reference is not a tester, but excluding it disables the reference
    # checking of the cpc tester, as "DISABLE-TESTER: cpc-reference" does.
    parser.add_argument("--tester-exc", choices=g_testers_keys + [CPC_REFERENCE],
                        action="append", default=[])
    parser.add_argument("--carcara-binary", default="")
    parser.add_argument("--carcara-rare", default="")
    parser.add_argument("--ethos-binary", default="")
    parser.add_argument("--kairos-binary", default="")
    parser.add_argument("--cpc-sig-dir", default="")
    parser.add_argument("--cvc5-config-cache", default="",
                        help="file to cache the output of `cvc5 --show-config`")
    parser.add_argument("wrapper", nargs="*")
    parser.add_argument("cvc5_binary")
    parser.add_argument("benchmark")

    argv = sys.argv[1:]
    # Append options passed via RUN_REGRESSION_ARGS to argv
    if os.environ.get("RUN_REGRESSION_ARGS"):
        argv.extend(shlex.split(os.getenv("RUN_REGRESSION_ARGS")))

    g_args = parser.parse_args(argv)

    cvc5_binary = os.path.abspath(g_args.cvc5_binary)
    carcara_binary = os.path.abspath(g_args.carcara_binary)
    carcara_rare = os.path.abspath(g_args.carcara_rare)
    ethos_binary = os.path.abspath(g_args.ethos_binary)
    kairos_binary = os.path.abspath(g_args.kairos_binary)

    wrapper = g_args.wrapper
    if os.environ.get("VALGRIND") == "1" and not wrapper:
        wrapper = ["libtool", "--mode=execute", "valgrind"]

    timeout = float(os.getenv("TEST_TIMEOUT", "600"))

    testers = g_args.tester
    if not testers:
        testers = g_default_testers
    elif "all" in testers:
        testers = g_testers_keys

    testers = [t for t in testers if t not in g_args.tester_exc]

    cpc_sig_dir = os.path.abspath(g_args.cpc_sig_dir)
    exit_code = run_regression(
        testers,
        wrapper,
        cvc5_binary,
        carcara_binary,
        carcara_rare,
        ethos_binary,
        kairos_binary,
        g_args.benchmark,
        timeout,
        cpc_reference=CPC_REFERENCE not in g_args.tester_exc,
    )
    if exit_code == EXIT_TIMEOUT and ctest_timeout_enabled():
        # Let CTest terminate this process so its native summary reports the
        # test as a timeout.
        emit_ctest_timeout_marker()
        time.sleep(CTEST_TIMEOUT_SLEEP)
    return exit_code


if __name__ == "__main__":
    exit_code = main()
    sys.exit(exit_code)
