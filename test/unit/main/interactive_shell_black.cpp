/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Black box testing of cvc5::InteractiveShell.
 */

#include <cvc5/cvc5.h>
#include <cvc5/cvc5_parser.h>

#include <memory>
#include <sstream>
#include <vector>

#include "main/command_executor.h"
#include "main/interactive_shell.h"
#include "options/base_options.h"
#include "options/language.h"
#include "options/options.h"
#include "test.h"

using namespace cvc5::parser;

namespace cvc5::internal {
namespace test {

class TestMainBlackInteractiveShell : public TestInternal
{
 protected:
  void SetUp() override
  {
    TestInternal::SetUp();

    d_sin = std::make_unique<std::stringstream>();
    d_sout = std::make_unique<std::stringstream>();

    d_solver.reset(new cvc5::Solver(d_tm));
    d_solver->setOption("input-language", "smt2");
    d_cexec.reset(new main::CommandExecutor(d_solver));
  }

  void TearDown() override
  {
    d_sin.reset(nullptr);
    d_sout.reset(nullptr);
    // ensure that command executor is destroyed before solver
    d_cexec.reset(nullptr);
    d_solver.reset(nullptr);
  }

  /**
   * Read up to maxIterations+1 from the shell and throw an assertion error if
   * it's fewer than minIterations and more than maxIterations.  Note that an
   * empty string followed by EOF may be returned as an empty command, and
   * not NULL (subsequent calls to readAndExecCommands() should return nullptr).
   * E.g., "(check-sat)\n" may return two commands: the check-sat, followed by
   * an empty command, followed by nullptr.
   */
  void countCommands(InteractiveShell& shell,
                     uint32_t minIterations,
                     uint32_t maxIterations)
  {
    uint32_t n = 0;
    while (n <= maxIterations)
    {
      if (!shell.readAndExecCommands())
      {
        break;
      }
      n++;
    }
    ASSERT_LE(n, maxIterations);
    ASSERT_GE(n, minIterations);
  }

  std::unique_ptr<std::stringstream> d_sin;
  std::unique_ptr<std::stringstream> d_sout;
  std::unique_ptr<main::CommandExecutor> d_cexec;
  cvc5::TermManager d_tm;
  std::unique_ptr<cvc5::Solver> d_solver;
};

TEST_F(TestMainBlackInteractiveShell, assert_true)
{
  *d_sin << "(assert true)\n" << std::flush;
  InteractiveShell shell(d_cexec.get(), *d_sin, *d_sout);
  countCommands(shell, 1, 1);
}

TEST_F(TestMainBlackInteractiveShell, query_false)
{
  *d_sin << "(check-sat)\n" << std::flush;
  InteractiveShell shell(d_cexec.get(), *d_sin, *d_sout);
  countCommands(shell, 1, 1);
}

TEST_F(TestMainBlackInteractiveShell, def_use1)
{
  InteractiveShell shell(d_cexec.get(), *d_sin, *d_sout);
  *d_sin << "(declare-const x Real) (assert (> x 0))\n" << std::flush;
  // may read two commands in a single line
  countCommands(shell, 1, 2);
}

TEST_F(TestMainBlackInteractiveShell, def_use2)
{
  InteractiveShell shell(d_cexec.get(), *d_sin, *d_sout);
  /* readCommand may return a sequence, see above. */
  *d_sin << "(declare-const x Real)\n" << std::flush;
  shell.readAndExecCommands();
  *d_sin << "(assert (> x 0))\n" << std::flush;
  countCommands(shell, 1, 1);
}

TEST_F(TestMainBlackInteractiveShell, empty_line)
{
  InteractiveShell shell(d_cexec.get(), *d_sin, *d_sout);
  *d_sin << std::flush;
  countCommands(shell, 0, 0);
}

TEST_F(TestMainBlackInteractiveShell, repeated_empty_lines)
{
  *d_sin << "\n\n\n";
  InteractiveShell shell(d_cexec.get(), *d_sin, *d_sout);
  /* Might return up to four empties, might return nothing */
  countCommands(shell, 0, 3);
}

TEST_F(TestMainBlackInteractiveShell, quit_on_unrecoverable_error)
{
  // Arithmetic throws an exception for the non-linear term during solving,
  // which is not recoverable, see issue #13328.
  *d_sin << "(set-logic QF_LIA)\n"
         << "(declare-const x Int)\n"
         << "(check-sat-assuming ((= (* x x) 7)))\n"
         << "(check-sat)\n"
         << std::flush;
  InteractiveShell shell(d_cexec.get(), *d_sin, *d_sout);
  // note that the result of commands is printed on the output of the solver
  testing::internal::CaptureStdout();
  // quits on the third command
  countCommands(shell, 2, 2);
  std::string out = testing::internal::GetCapturedStdout();
  ASSERT_NE(out.find("A non-linear term was asserted"), std::string::npos);
  ASSERT_TRUE(shell.hasFailed());
  ASSERT_FALSE(shell.readAndExecCommands());
}

TEST_F(TestMainBlackInteractiveShell, continue_on_rejected_command)
{
  d_solver->setOption("incremental", "false");
  // The assumption is not Boolean, and multiple queries are not allowed. Both
  // commands are rejected without being processed, hence we continue.
  *d_sin << "(set-logic QF_LIA)\n"
         << "(declare-const x Int)\n"
         << "(check-sat-assuming (x))\n"
         << "(check-sat)\n"
         << "(check-sat)\n"
         << "(echo \"done\")\n"
         << std::flush;
  InteractiveShell shell(d_cexec.get(), *d_sin, *d_sout);
  testing::internal::CaptureStdout();
  countCommands(shell, 6, 6);
  std::string out = testing::internal::GetCapturedStdout();
  ASSERT_NE(out.find("Expected term with sort Bool"), std::string::npos);
  ASSERT_NE(out.find("cannot make multiple queries"), std::string::npos);
  ASSERT_NE(out.find("done"), std::string::npos);
  ASSERT_FALSE(shell.hasFailed());
}
}  // namespace test
}  // namespace cvc5::internal
