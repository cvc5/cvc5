/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Implementation of proof rule.
 // */

#include <cvc5/cvc5_proof_rule.h>

#include <iostream>

namespace cvc5 {

const char* toString(ProofRule rule)
{
  switch (rule)
  {
    //================================================= Core rules
    case ProofRule::ASSUME: return "ASSUME";
    case ProofRule::SCOPE: return "SCOPE";
    case ProofRule::SUBS: return "SUBS";
    case ProofRule::MACRO_REWRITE: return "MACRO_REWRITE";
    case ProofRule::EVALUATE: return "EVALUATE";
    case ProofRule::DISTINCT_VALUES: return "DISTINCT_VALUES";
    case ProofRule::ACI_NORM: return "ACI_NORM";
    case ProofRule::ABSORB: return "ABSORB";
    case ProofRule::MACRO_SR_EQ_INTRO: return "MACRO_SR_EQ_INTRO";
    case ProofRule::MACRO_SR_PRED_INTRO: return "MACRO_SR_PRED_INTRO";
    case ProofRule::MACRO_SR_PRED_ELIM: return "MACRO_SR_PRED_ELIM";
    case ProofRule::MACRO_SR_PRED_TRANSFORM: return "MACRO_SR_PRED_TRANSFORM";
    case ProofRule::ENCODE_EQ_INTRO: return "ENCODE_EQ_INTRO";
    case ProofRule::DSL_REWRITE: return "DSL_REWRITE";
    case ProofRule::THEORY_REWRITE: return "THEORY_REWRITE";
    case ProofRule::ITE_EQ: return "ITE_EQ";
    //================================================= Trusted rules
    case ProofRule::TRUST: return "TRUST";
    case ProofRule::ANNOTATE: return "ANNOTATE";
    case ProofRule::TRUST_THEORY_REWRITE: return "TRUST_THEORY_REWRITE";
    case ProofRule::SAT_REFUTATION: return "SAT_REFUTATION";
    case ProofRule::DRAT_REFUTATION: return "DRAT_REFUTATION";
    case ProofRule::SAT_EXTERNAL_PROVE: return "SAT_EXTERNAL_PROVE";
    //================================================= Boolean rules
    case ProofRule::RESOLUTION: return "RESOLUTION";
    case ProofRule::CHAIN_RESOLUTION: return "CHAIN_RESOLUTION";
    case ProofRule::FACTORING: return "FACTORING";
    case ProofRule::REORDERING: return "REORDERING";
    case ProofRule::CHAIN_M_RESOLUTION: return "CHAIN_M_RESOLUTION";
    case ProofRule::SPLIT: return "SPLIT";
    case ProofRule::EQ_RESOLVE: return "EQ_RESOLVE";
    case ProofRule::MODUS_PONENS: return "MODUS_PONENS";
    case ProofRule::NOT_NOT_ELIM: return "NOT_NOT_ELIM";
    case ProofRule::CONTRA: return "CONTRA";
    case ProofRule::AND_ELIM: return "AND_ELIM";
    case ProofRule::AND_INTRO: return "AND_INTRO";
    case ProofRule::NOT_OR_ELIM: return "NOT_OR_ELIM";
    case ProofRule::IMPLIES_ELIM: return "IMPLIES_ELIM";
    case ProofRule::NOT_IMPLIES_ELIM1: return "NOT_IMPLIES_ELIM1";
    case ProofRule::NOT_IMPLIES_ELIM2: return "NOT_IMPLIES_ELIM2";
    case ProofRule::EQUIV_ELIM1: return "EQUIV_ELIM1";
    case ProofRule::EQUIV_ELIM2: return "EQUIV_ELIM2";
    case ProofRule::NOT_EQUIV_ELIM1: return "NOT_EQUIV_ELIM1";
    case ProofRule::NOT_EQUIV_ELIM2: return "NOT_EQUIV_ELIM2";
    case ProofRule::XOR_ELIM1: return "XOR_ELIM1";
    case ProofRule::XOR_ELIM2: return "XOR_ELIM2";
    case ProofRule::NOT_XOR_ELIM1: return "NOT_XOR_ELIM1";
    case ProofRule::NOT_XOR_ELIM2: return "NOT_XOR_ELIM2";
    case ProofRule::ITE_ELIM1: return "ITE_ELIM1";
    case ProofRule::ITE_ELIM2: return "ITE_ELIM2";
    case ProofRule::NOT_ITE_ELIM1: return "NOT_ITE_ELIM1";
    case ProofRule::NOT_ITE_ELIM2: return "NOT_ITE_ELIM2";
    case ProofRule::NOT_AND: return "NOT_AND";
    //================================================= CNF rules
    case ProofRule::CNF_AND_POS: return "CNF_AND_POS";
    case ProofRule::CNF_AND_NEG: return "CNF_AND_NEG";
    case ProofRule::CNF_OR_POS: return "CNF_OR_POS";
    case ProofRule::CNF_OR_NEG: return "CNF_OR_NEG";
    case ProofRule::CNF_IMPLIES_POS: return "CNF_IMPLIES_POS";
    case ProofRule::CNF_IMPLIES_NEG1: return "CNF_IMPLIES_NEG1";
    case ProofRule::CNF_IMPLIES_NEG2: return "CNF_IMPLIES_NEG2";
    case ProofRule::CNF_EQUIV_POS1: return "CNF_EQUIV_POS1";
    case ProofRule::CNF_EQUIV_POS2: return "CNF_EQUIV_POS2";
    case ProofRule::CNF_EQUIV_NEG1: return "CNF_EQUIV_NEG1";
    case ProofRule::CNF_EQUIV_NEG2: return "CNF_EQUIV_NEG2";
    case ProofRule::CNF_XOR_POS1: return "CNF_XOR_POS1";
    case ProofRule::CNF_XOR_POS2: return "CNF_XOR_POS2";
    case ProofRule::CNF_XOR_NEG1: return "CNF_XOR_NEG1";
    case ProofRule::CNF_XOR_NEG2: return "CNF_XOR_NEG2";
    case ProofRule::CNF_ITE_POS1: return "CNF_ITE_POS1";
    case ProofRule::CNF_ITE_POS2: return "CNF_ITE_POS2";
    case ProofRule::CNF_ITE_POS3: return "CNF_ITE_POS3";
    case ProofRule::CNF_ITE_NEG1: return "CNF_ITE_NEG1";
    case ProofRule::CNF_ITE_NEG2: return "CNF_ITE_NEG2";
    case ProofRule::CNF_ITE_NEG3: return "CNF_ITE_NEG3";
    //================================================= Equality rules
    case ProofRule::REFL: return "REFL";
    case ProofRule::SYMM: return "SYMM";
    case ProofRule::TRANS: return "TRANS";
    case ProofRule::CONG: return "CONG";
    case ProofRule::NARY_CONG: return "NARY_CONG";
    case ProofRule::PAIRWISE_CONG: return "PAIRWISE_CONG";
    case ProofRule::TRUE_INTRO: return "TRUE_INTRO";
    case ProofRule::TRUE_ELIM: return "TRUE_ELIM";
    case ProofRule::FALSE_INTRO: return "FALSE_INTRO";
    case ProofRule::FALSE_ELIM: return "FALSE_ELIM";
    case ProofRule::HO_APP_ENCODE: return "HO_APP_ENCODE";
    case ProofRule::HO_CONG: return "HO_CONG";
    case ProofRule::UBV_TO_INT_RANGE: return "UBV_TO_INT_RANGE";
    //================================================= Array rules
    case ProofRule::ARRAYS_READ_OVER_WRITE: return "ARRAYS_READ_OVER_WRITE";
    case ProofRule::ARRAYS_READ_OVER_WRITE_CONTRA:
      return "ARRAYS_READ_OVER_WRITE_CONTRA";
    case ProofRule::ARRAYS_READ_OVER_WRITE_1: return "ARRAYS_READ_OVER_WRITE_1";
    case ProofRule::ARRAYS_EXT: return "ARRAYS_EXT";
    //================================================= Bit-Vector rules
    case ProofRule::MACRO_BV_BITBLAST: return "MACRO_BV_BITBLAST";
    case ProofRule::BV_BITBLAST_STEP: return "BV_BITBLAST_STEP";
    case ProofRule::BV_EAGER_ATOM: return "BV_EAGER_ATOM";
    case ProofRule::BV_POLY_NORM: return "BV_POLY_NORM";
    case ProofRule::BV_POLY_NORM_EQ: return "BV_POLY_NORM_EQ";
    //================================================= Datatype rules
    case ProofRule::DT_SPLIT: return "DT_SPLIT";
    case ProofRule::DT_INST: return "DT_INST";
    //================================================= Quantifiers rules
    case ProofRule::SKOLEM_INTRO: return "SKOLEM_INTRO";
    case ProofRule::SKOLEMIZE: return "SKOLEMIZE";
    case ProofRule::INSTANTIATE: return "INSTANTIATE";
    case ProofRule::ALPHA_EQUIV: return "ALPHA_EQUIV";
    case ProofRule::QUANT_VAR_REORDERING: return "QUANT_VAR_REORDERING";
    case ProofRule::EXISTS_STRING_LENGTH: return "EXISTS_STRING_LENGTH";
    //================================================= Sets rules
    case ProofRule::SETS_SINGLETON_INJ: return "SETS_SINGLETON_INJ";
    case ProofRule::SETS_EXT: return "SETS_EXT";
    case ProofRule::SETS_CHOOSE_MEMBER: return "SETS_CHOOSE_MEMBER";
    case ProofRule::SETS_FILTER_DOWN: return "SETS_FILTER_DOWN";
    case ProofRule::SETS_FILTER_UP: return "SETS_FILTER_UP";
    //================================================= Bags rules
    case ProofRule::BAGS_COUNT_NON_NEG: return "BAGS_COUNT_NON_NEG";
    case ProofRule::BAGS_COUNT_DEF: return "BAGS_COUNT_DEF";
    case ProofRule::BAGS_MAKE_SPLIT: return "BAGS_MAKE_SPLIT";
    case ProofRule::BAGS_EXT: return "BAGS_EXT";
    case ProofRule::BAGS_FILTER_UP: return "BAGS_FILTER_UP";
    case ProofRule::BAGS_FILTER_DOWN: return "BAGS_FILTER_DOWN";
    case ProofRule::BAGS_MAP_UP: return "BAGS_MAP_UP";
    case ProofRule::BAGS_MAP_UP_INJECTIVE: return "BAGS_MAP_UP_INJECTIVE";
    case ProofRule::BAGS_MAP_DOWN_INJECTIVE: return "BAGS_MAP_DOWN_INJECTIVE";
    case ProofRule::BAGS_MAP_DOWN: return "BAGS_MAP_DOWN";
    case ProofRule::BAGS_MAP_UP2: return "BAGS_MAP_UP2";
    case ProofRule::TABLES_PRODUCT_UP: return "TABLES_PRODUCT_UP";
    case ProofRule::TABLES_GROUP_EMPTY: return "TABLES_GROUP_EMPTY";
    case ProofRule::TABLES_GROUP_UP1: return "TABLES_GROUP_UP1";
    case ProofRule::TABLES_GROUP_UP2: return "TABLES_GROUP_UP2";
    case ProofRule::TABLES_GROUP_DOWN: return "TABLES_GROUP_DOWN";
    case ProofRule::TABLES_GROUP_PART_COUNT: return "TABLES_GROUP_PART_COUNT";
    case ProofRule::TABLES_GROUP_SAME_PROJECTION:
      return "TABLES_GROUP_SAME_PROJECTION";
    case ProofRule::TABLES_GROUP_SAME_PART: return "TABLES_GROUP_SAME_PART";
    //================================================= String rules
    case ProofRule::CONCAT_EQ: return "CONCAT_EQ";
    case ProofRule::CONCAT_UNIFY: return "CONCAT_UNIFY";
    case ProofRule::CONCAT_SPLIT: return "CONCAT_SPLIT";
    case ProofRule::CONCAT_CSPLIT: return "CONCAT_CSPLIT";
    case ProofRule::CONCAT_LPROP: return "CONCAT_LPROP";
    case ProofRule::CONCAT_CPROP: return "CONCAT_CPROP";
    case ProofRule::STRING_DECOMPOSE: return "STRING_DECOMPOSE";
    case ProofRule::STRING_LENGTH_POS: return "STRING_LENGTH_POS";
    case ProofRule::STRING_LENGTH_NON_EMPTY: return "STRING_LENGTH_NON_EMPTY";
    case ProofRule::STRING_REDUCTION: return "STRING_REDUCTION";
    case ProofRule::STRING_EAGER_REDUCTION: return "STRING_EAGER_REDUCTION";
    case ProofRule::RE_INTER: return "RE_INTER";
    case ProofRule::RE_CONCAT: return "RE_CONCAT";
    case ProofRule::RE_UNFOLD_POS: return "RE_UNFOLD_POS";
    case ProofRule::RE_UNFOLD_NEG: return "RE_UNFOLD_NEG";
    case ProofRule::RE_UNFOLD_NEG_CONCAT_FIXED:
      return "RE_UNFOLD_NEG_CONCAT_FIXED";
    case ProofRule::STRING_CODE_INJ: return "STRING_CODE_INJ";
    case ProofRule::STRING_SEQ_UNIT_INJ: return "STRING_SEQ_UNIT_INJ";
    case ProofRule::STRING_EXT: return "STRING_EXT";
    case ProofRule::MACRO_STRING_INFERENCE: return "MACRO_STRING_INFERENCE";
    //================================================= Arith rules
    case ProofRule::MACRO_ARITH_SCALE_SUM_UB: return "MACRO_ARITH_SCALE_SUM_UB";
    case ProofRule::ARITH_SUM_UB: return "ARITH_SUM_UB";
    case ProofRule::ARITH_TRICHOTOMY: return "ARITH_TRICHOTOMY";
    case ProofRule::INT_TIGHT_LB: return "INT_TIGHT_LB";
    case ProofRule::INT_TIGHT_UB: return "INT_TIGHT_UB";
    case ProofRule::ARITH_MULT_SIGN: return "ARITH_MULT_SIGN";
    case ProofRule::ARITH_MULT_POS: return "ARITH_MULT_POS";
    case ProofRule::ARITH_MULT_NEG: return "ARITH_MULT_NEG";
    case ProofRule::ARITH_MULT_TANGENT: return "ARITH_MULT_TANGENT";
    case ProofRule::ARITH_MULT_ABS_COMPARISON:
      return "ARITH_MULT_ABS_COMPARISON";
    case ProofRule::ARITH_POW2_INIT: return "ARITH_POW2_INIT";
    case ProofRule::ARITH_POW2_MONOTONE: return "ARITH_POW2_MONOTONE";
    case ProofRule::ARITH_POW2_DIV0: return "ARITH_POW2_DIV0";
    case ProofRule::ARITH_POW2_LOWER_BOUND: return "ARITH_POW2_LOWER_BOUND";
    case ProofRule::ARITH_REDUCTION: return "ARITH_REDUCTION";
    case ProofRule::ARITH_POLY_NORM: return "ARITH_POLY_NORM";
    case ProofRule::ARITH_POLY_NORM_REL: return "ARITH_POLY_NORM_REL";
    case ProofRule::ARITH_TRANS_PI: return "ARITH_TRANS_PI";
    case ProofRule::ARITH_TRANS_EXP_NEG: return "ARITH_TRANS_EXP_NEG";
    case ProofRule::ARITH_TRANS_EXP_POSITIVITY:
      return "ARITH_TRANS_EXP_POSITIVITY";
    case ProofRule::ARITH_TRANS_EXP_SUPER_LIN:
      return "ARITH_TRANS_EXP_SUPER_LIN";
    case ProofRule::ARITH_TRANS_EXP_ZERO: return "ARITH_TRANS_EXP_ZERO";
    case ProofRule::ARITH_TRANS_EXP_APPROX_ABOVE_NEG:
      return "ARITH_TRANS_EXP_APPROX_ABOVE_NEG";
    case ProofRule::ARITH_TRANS_EXP_APPROX_ABOVE_POS:
      return "ARITH_TRANS_EXP_APPROX_ABOVE_POS";
    case ProofRule::ARITH_TRANS_EXP_APPROX_BELOW:
      return "ARITH_TRANS_EXP_APPROX_BELOW";
    case ProofRule::ARITH_TRANS_SINE_BOUNDS: return "ARITH_TRANS_SINE_BOUNDS";
    case ProofRule::ARITH_TRANS_SINE_SHIFT: return "ARITH_TRANS_SINE_SHIFT";
    case ProofRule::ARITH_TRANS_SINE_SYMMETRY:
      return "ARITH_TRANS_SINE_SYMMETRY";
    case ProofRule::ARITH_TRANS_SINE_TANGENT_ZERO:
      return "ARITH_TRANS_SINE_TANGENT_ZERO";
    case ProofRule::ARITH_TRANS_SINE_TANGENT_PI:
      return "ARITH_TRANS_SINE_TANGENT_PI";
    case ProofRule::ARITH_TRANS_SINE_APPROX_ABOVE_NEG:
      return "ARITH_TRANS_SINE_APPROX_ABOVE_NEG";
    case ProofRule::ARITH_TRANS_SINE_APPROX_ABOVE_POS:
      return "ARITH_TRANS_SINE_APPROX_ABOVE_POS";
    case ProofRule::ARITH_TRANS_SINE_APPROX_BELOW_NEG:
      return "ARITH_TRANS_SINE_APPROX_BELOW_NEG";
    case ProofRule::ARITH_TRANS_SINE_APPROX_BELOW_POS:
      return "ARITH_TRANS_SINE_APPROX_BELOW_POS";
    //================================================= Finite fields
    case ProofRule::FF_ROOT_BRANCH: return "FF_ROOT_BRANCH";
    case ProofRule::FF_EXHAUST_BRANCH: return "FF_EXHAUST_BRANCH";
    case ProofRule::FF_FIELD_POLYS: return "FF_FIELD_POLYS";
    case ProofRule::FF_ONE_UNSAT: return "FF_ONE_UNSAT";
    case ProofRule::FF_POLY_CONVERSION: return "FF_POLY_CONVERSION";
    case ProofRule::FF_IDEAL_GENERATOR: return "FF_IDEAL_GENERATOR";
    case ProofRule::MACRO_FF_POLY_COMBINATION:
      return "MACRO_FF_POLY_COMBINATION";
    case ProofRule::FF_POLY_COMBINATION: return "FF_POLY_COMBINATION";
    case ProofRule::FF_DISEQ: return "FF_DISEQ";
    case ProofRule::FF_POLY_NORM: return "FF_POLY_NORM";
    case ProofRule::FF_POLY_NORM_EQ: return "FF_POLY_NORM_EQ";
    //================================================= Unknown rule
    case ProofRule::UNKNOWN: return "UNKNOWN";
    default: return "?";
  }
}

std::ostream& operator<<(std::ostream& out, ProofRule rule)
{
  out << toString(rule);
  return out;
}

const char* toString(cvc5::ProofRewriteRule rule)
{
  switch (rule)
  {
    case ProofRewriteRule::NONE: return "NONE";
    //================================================= ad-hoc rules
    case ProofRewriteRule::DISTINCT_ELIM: return "distinct-elim";
    case ProofRewriteRule::DISTINCT_CARD_CONFLICT:
      return "distinct-card-conflict";
    case ProofRewriteRule::UBV_TO_INT_ELIM: return "ubv-to-int-elim";
    case ProofRewriteRule::INT_TO_BV_ELIM: return "int-to-bv-elim";
    case ProofRewriteRule::MACRO_BOOL_NNF_NORM: return "macro-bool-nnf-norm";
    case ProofRewriteRule::MACRO_BOOL_EQ_CONST_EQ:
      return "macro-bool-eq-const-eq";
    case ProofRewriteRule::MACRO_BOOL_BV_INVERT_SOLVE:
      return "macro-bool-bv-invert-solve";
    case ProofRewriteRule::MACRO_ARITH_INT_EQ_CONFLICT:
      return "macro-arith-int-eq-conflict";
    case ProofRewriteRule::MACRO_ARITH_INT_GEQ_TIGHTEN:
      return "macro-arith-int-geq-tighten";
    case ProofRewriteRule::ARITH_STRING_PRED_ENTAIL:
      return "arith-string-pred-entail";
    case ProofRewriteRule::ARITH_STRING_PRED_SAFE_APPROX:
      return "arith-string-pred-safe-approx";
    case ProofRewriteRule::MACRO_ARITH_STRING_PRED_ENTAIL:
      return "macro-arith-string-pred-entail";
    case ProofRewriteRule::ARITH_POW_ELIM: return "arith-pow-elim";
    case ProofRewriteRule::DISTINCT_FALSE: return "distinct-false";
    case ProofRewriteRule::DISTINCT_TRUE: return "distinct-true";
    case ProofRewriteRule::BETA_REDUCE: return "beta-reduce";
    case ProofRewriteRule::LAMBDA_ELIM: return "lambda-elim";
    case ProofRewriteRule::MACRO_LAMBDA_CAPTURE_AVOID:
      return "macro-lambda-capture-avoid";
    case ProofRewriteRule::ARRAYS_SELECT_CONST: return "arrays-select-const";
    case ProofRewriteRule::MACRO_ARRAYS_NORMALIZE_OP:
      return "macro-arrays-normalize-op";
    case ProofRewriteRule::MACRO_ARRAYS_NORMALIZE_CONSTANT:
      return "macro-arrays-normalize-constant";
    case ProofRewriteRule::EXISTS_ELIM: return "exists-elim";
    case ProofRewriteRule::QUANT_UNUSED_VARS: return "quant-unused-vars";
    case ProofRewriteRule::MACRO_QUANT_ELIM_SHADOW:
      return "macro-quant-elim-shadow";
    case ProofRewriteRule::MACRO_QUANT_MERGE_PRENEX:
      return "macro-quant-merge-prenex";
    case ProofRewriteRule::QUANT_MERGE_PRENEX: return "quant-merge-prenex";
    case ProofRewriteRule::MACRO_QUANT_PRENEX: return "macro-quant-prenex";
    case ProofRewriteRule::MACRO_QUANT_MINISCOPE:
      return "macro-quant-miniscope";
    case ProofRewriteRule::QUANT_MINISCOPE_AND: return "quant-miniscope-and";
    case ProofRewriteRule::QUANT_MINISCOPE_OR: return "quant-miniscope-or";
    case ProofRewriteRule::QUANT_MINISCOPE_ITE: return "quant-miniscope-ite";
    case ProofRewriteRule::QUANT_DT_SPLIT: return "quant-dt-split";
    case ProofRewriteRule::MACRO_QUANT_DT_VAR_EXPAND:
      return "macro-quant-dt-var-expand";
    case ProofRewriteRule::MACRO_QUANT_PARTITION_CONNECTED_FV:
      return "macro-quant-partition-connected-fv";
    case ProofRewriteRule::MACRO_QUANT_AGG_MINISCOPE:
      return "macro-quant-agg-miniscope";
    case ProofRewriteRule::MACRO_QUANT_VAR_ELIM_EQ:
      return "macro-quant-var-elim-eq";
    case ProofRewriteRule::MACRO_QUANT_VAR_ELIM_INEQ:
      return "macro-quant-var-elim-ineq";
    case ProofRewriteRule::QUANT_VAR_ELIM_EQ: return "quant-var-elim-eq";
    case ProofRewriteRule::MACRO_QUANT_REWRITE_BODY:
      return "macro-quant-rewrite-body";
    case ProofRewriteRule::MACRO_DT_INST: return "macro-dt-inst";
    case ProofRewriteRule::DT_COLLAPSE_SELECTOR: return "dt-collapse-selector";
    case ProofRewriteRule::DT_COLLAPSE_TESTER: return "dt-collapse-tester";
    case ProofRewriteRule::DT_COLLAPSE_TESTER_SINGLETON:
      return "dt-collapse-tester-singleton";
    case ProofRewriteRule::MACRO_DT_CONS_EQ: return "macro-dt-cons-eq";
    case ProofRewriteRule::DT_CONS_EQ: return "dt-cons-eq";
    case ProofRewriteRule::DT_CONS_EQ_CLASH: return "dt-cons-eq-clash";
    case ProofRewriteRule::DT_CYCLE: return "dt-cycle";
    case ProofRewriteRule::DT_COLLAPSE_UPDATER: return "dt-collapse-updater";
    case ProofRewriteRule::DT_UPDATER_ELIM: return "dt-updater-elim";
    case ProofRewriteRule::DT_NULLABLE_LIFT_ELIM:
      return "dt-nullable-lift-elim";
    case ProofRewriteRule::DT_NULLABLE_LIFT_NULL:
      return "dt-nullable-lift-null";
    case ProofRewriteRule::DT_NULLABLE_LIFT_SOME:
      return "dt-nullable-lift-some";
    case ProofRewriteRule::DT_MATCH_ELIM: return "dt-match-elim";
    case ProofRewriteRule::DT_TUPLE_PROJECT_ELIM:
      return "dt-tuple-project-elim";
    case ProofRewriteRule::MACRO_BV_EXTRACT_CONCAT:
      return "macro-bv-extract-concat";
    case ProofRewriteRule::MACRO_BV_OR_SIMPLIFY: return "macro-bv-or-simplify";
    case ProofRewriteRule::MACRO_BV_AND_SIMPLIFY:
      return "macro-bv-and-simplify";
    case ProofRewriteRule::MACRO_BV_XOR_SIMPLIFY:
      return "macro-bv-xor-simplify";
    case ProofRewriteRule::MACRO_BV_AND_OR_XOR_CONCAT_PULLUP:
      return "macro-bv-and-or-xor-concat-pullup";
    case ProofRewriteRule::MACRO_BV_MULT_SLT_MULT:
      return "macro-bv-mult-slt-mult";
    case ProofRewriteRule::MACRO_BV_CONCAT_EXTRACT_MERGE:
      return "macro-bv-concat-extract-merge";
    case ProofRewriteRule::MACRO_BV_CONCAT_CONSTANT_MERGE:
      return "macro-bv-concat-constant-merge";
    case ProofRewriteRule::MACRO_BV_EQ_SOLVE: return "macro-bv-eq-solve";
    case ProofRewriteRule::BV_UMULO_ELIM: return "bv-umulo-elim";
    case ProofRewriteRule::BV_SMULO_ELIM: return "bv-smulo-elim";
    case ProofRewriteRule::BV_BITWISE_SLICING: return "bv-bitwise-slicing";
    case ProofRewriteRule::BV_REPEAT_ELIM: return "bv-repeat-elim";
    case ProofRewriteRule::STR_CTN_MULTISET_SUBSET:
      return "str-ctn-multiset-subset";
    case ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY_PREFIX:
      return "macro-str-eq-len-unify-prefix";
    case ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY:
      return "macro-str-eq-len-unify";
    case ProofRewriteRule::MACRO_STR_SPLIT_CTN: return "macro-str-split-ctn";
    case ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS:
      return "macro-str-strip-endpoints";
    case ProofRewriteRule::STR_OVERLAP_SPLIT_CTN:
      return "str-overlap-split-ctn";
    case ProofRewriteRule::STR_OVERLAP_ENDPOINTS_CTN:
      return "str-overlap-endpoints-ctn";
    case ProofRewriteRule::STR_OVERLAP_ENDPOINTS_INDEXOF:
      return "str-overlap-endpoints-indexof";
    case ProofRewriteRule::STR_OVERLAP_ENDPOINTS_REPLACE:
      return "str-overlap-endpoints-replace";
    case ProofRewriteRule::MACRO_STR_COMPONENT_CTN:
      return "macro-str-component-ctn";
    case ProofRewriteRule::MACRO_STR_COMPONENT_NCTN:
      return "macro-str-component-nctn";
    case ProofRewriteRule::MACRO_STR_CONST_NCTN_CONCAT:
      return "macro-str-const-nctn-concat";
    case ProofRewriteRule::MACRO_STR_IN_RE_INCLUSION:
      return "macro-str-in-re-inclusion";
    case ProofRewriteRule::MACRO_RE_INTER_UNION_CONST_ELIM:
      return "macro-re-inter-union-const-elim";
    case ProofRewriteRule::SEQ_EVAL_OP: return "seq-eval-op";
    case ProofRewriteRule::STR_INDEXOF_RE_EVAL: return "str-indexof-re-eval";
    case ProofRewriteRule::STR_REPLACE_RE_EVAL: return "str-replace-re-eval";
    case ProofRewriteRule::STR_REPLACE_RE_ALL_EVAL:
      return "str-replace-re-all-eval";
    case ProofRewriteRule::RE_LOOP_ELIM: return "re-loop-elim";
    case ProofRewriteRule::RE_EQ_ELIM: return "re-eq-elim";
    case ProofRewriteRule::MACRO_RE_INTER_UNION_INCLUSION:
      return "macro-re-inter-union-inclusion";
    case ProofRewriteRule::RE_INTER_INCLUSION: return "re-inter-inclusion";
    case ProofRewriteRule::RE_UNION_INCLUSION: return "re-union-inclusion";
    case ProofRewriteRule::STR_IN_RE_EVAL: return "str-in-re-eval";
    case ProofRewriteRule::STR_IN_RE_CONSUME: return "str-in-re-consume";
    case ProofRewriteRule::STR_IN_RE_CONCAT_STAR_CHAR:
      return "str-in-re-concat-star-char";
    case ProofRewriteRule::STR_IN_RE_SIGMA: return "str-in-re-sigma";
    case ProofRewriteRule::STR_IN_RE_SIGMA_STAR: return "str-in-re-sigma-star";
    case ProofRewriteRule::MACRO_SUBSTR_STRIP_SYM_LENGTH:
      return "macro-substr-strip-sym-length";
    case ProofRewriteRule::BAGS_TABLE_PROJECT_ELIM:
      return "bags-table-project-elim";
    case ProofRewriteRule::BAGS_TABLE_AGGR_ELIM: return "bags-table-aggr-elim";
    case ProofRewriteRule::BAGS_ALL_ELIM: return "bags-all-elim";
    case ProofRewriteRule::BAGS_MAP_EMPTY: return "bags-map-empty";
    case ProofRewriteRule::BAGS_MAP_BAG_MAKE: return "bags-map-bag-make";
    case ProofRewriteRule::BAGS_FOLD_BAG_MAKE: return "bags-fold-bag-make";
    case ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_SYM_LENGTH:
      return "macro-str-indexof-strip-sym-length";
    case ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_CONST_PREFIX:
      return "macro-str-indexof-strip-const-prefix";
    case ProofRewriteRule::MACRO_STR_CTN_CONST_SPLIT:
      return "macro-str-ctn-const-split";
    case ProofRewriteRule::SETS_EVAL_OP:
      return "sets-eval-op";
      //================================================= RARE rules
      // clang-format off
      ${printer}$
          // clang-format on
          default : return "?";
  }
}

std::ostream& operator<<(std::ostream& out, ProofRewriteRule rule)
{
  out << toString(rule);
  return out;
}

const char* toString(AnnotationId id)
{
  switch (id)
  {
    case AnnotationId::NONE: return "NONE";
    case AnnotationId::THEORY_LEMMA: return "THEORY_LEMMA";
    default: return "?";
  }
}

std::ostream& operator<<(std::ostream& out, AnnotationId id)
{
  out << toString(id);
  return out;
}

}  // namespace cvc5

namespace std {

size_t hash<cvc5::ProofRule>::operator()(cvc5::ProofRule rule) const
{
  return static_cast<size_t>(rule);
}

std::string to_string(cvc5::ProofRule rule) { return cvc5::toString(rule); }

size_t hash<cvc5::ProofRewriteRule>::operator()(
    cvc5::ProofRewriteRule rule) const
{
  return static_cast<size_t>(rule);
}

std::string to_string(cvc5::ProofRewriteRule rule)
{
  return cvc5::toString(rule);
}

size_t hash<cvc5::AnnotationId>::operator()(cvc5::AnnotationId id) const
{
  return static_cast<size_t>(id);
}

std::string to_string(cvc5::AnnotationId id) { return cvc5::toString(id); }

}  // namespace std
