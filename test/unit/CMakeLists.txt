###############################################################################
# This file is part of the cvc5 project.
#
# Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
# in the top-level source directory and their institutional affiliations.
# All rights reserved.  See the file COPYING in the top-level source
# directory for licensing information.
# #############################################################################
#
# The build system configuration.
##

find_package(GTest 1.10.0 REQUIRED)

include_directories(.)
include_directories(${PROJECT_SOURCE_DIR}/src)
include_directories(${PROJECT_SOURCE_DIR}/src/include)
include_directories(${PROJECT_BINARY_DIR}/src)

#-----------------------------------------------------------------------------#
# Add target 'units', builds and runs
# > unit tests

add_custom_target(build-units)
add_dependencies(build-tests build-units)


# See the comment about 'make test' in test/regress/cli/CMakeLists.txt
# Disabled temporarily due to problems in the nightly builds
# add_test(build_units_test "${CMAKE_COMMAND}" --build "${PROJECT_BINARY_DIR}" --config "$<CONFIG>" --target build-units)
# set_tests_properties(build_units_test PROPERTIES FIXTURES_SETUP build_units_fixture)

add_custom_target(units
  COMMAND ctest --output-on-failure -L "unit" -j${CTEST_NTHREADS} $$ARGS
  DEPENDS build-units)

set(CVC5_UNIT_TEST_FLAGS_BLACK
  -D__BUILDING_CVC5LIB_UNIT_TEST -D__BUILDING_CVC5PARSERLIB_UNIT_TEST -Dcvc5_obj_EXPORTS)

# Enable slow (exhaustive) unit tests with -DENABLE_SLOW_TESTS=ON.
option(ENABLE_SLOW_TESTS "Enable slow (exhaustive) unit tests" OFF)
if(ENABLE_SLOW_TESTS)
  list(APPEND CVC5_UNIT_TEST_FLAGS_BLACK -DCVC5_SLOW_TESTS)
endif()

# Per-test timeout (in seconds) for unit tests. Unit tests are otherwise
# unbounded: a test that hangs or becomes pathologically slow stalls the whole
# ctest run until the CI job's own inactivity timeout kills it, which reports
# no indication of which test was responsible. Regression tests already get an
# equivalent watchdog via TIMEOUT_AFTER_MATCH in test/regress/cli/CMakeLists.txt.
set(CVC5_UNIT_TEST_TIMEOUT "" CACHE STRING
    "Per-test timeout in seconds for unit tests (default: 900, or 7200 with -DENABLE_SLOW_TESTS=ON)")
if(CVC5_UNIT_TEST_TIMEOUT STREQUAL "")
  if(ENABLE_SLOW_TESTS)
    # Exhaustive tests iterate over all Float16 values and are ~30x slower.
    set(unit_test_timeout 7200)
  else()
    set(unit_test_timeout 900)
  endif()
else()
  set(unit_test_timeout ${CVC5_UNIT_TEST_TIMEOUT})
endif()

# Generate and add unit test.
macro(cvc5_add_unit_test is_white name output_dir)
  # Only enable white box unit tests if the compiler supports it and the build
  # requires it
  if((NOT ${is_white}) OR ENABLE_WHITEBOX_UNIT_TESTING)
    set(test_src ${CMAKE_CURRENT_LIST_DIR}/${name}.cpp)
    add_executable(${name} ${test_src})
    target_compile_definitions(${name} PRIVATE ${CVC5_UNIT_TEST_FLAGS_BLACK})
    target_include_directories(${name} PRIVATE ${GTest_INCLUDE_DIR})
    target_link_libraries(${name} PUBLIC main-test GMP)
    target_link_libraries(${name} PUBLIC GTest::Main)
    target_link_libraries(${name} PUBLIC GTest::GTest)

    if(USE_NORMALIZ)
      # theory/arith/theory_arith.h includes the liastar extension, whose
      # header includes Normaliz, so tests that include it need the Normaliz
      # headers and, through them, GMP's C++ bindings. Make both available
      # explicitly: cvc5-obj has the Normaliz include directory privately, and
      # it is on the include path of a test only when another dependency,
      # e.g. a downloaded GMP or GTest, happens to live in the same directory.
      target_include_directories(${name} SYSTEM PRIVATE ${Normaliz_INCLUDE_DIR})
      target_link_libraries(${name} PUBLIC GMPXX)
    endif()

    if(USE_POLY)
      # Make libpoly headers available for tests
      target_include_directories(${name} PRIVATE "${Poly_INCLUDE_DIR}")
    endif()

    if(${is_white})
      target_compile_options(${name} PRIVATE -fno-access-control)
    endif()

    # Disable the Wunused-comparison warnings for the unit tests.
    # We check for `-Wunused-comparison` and then add `-Wno-unused-comparison`
    check_cxx_compiler_flag("-Wunused-comparison" HAVE_CXX_FLAGWunused_comparison)
    if(HAVE_CXX_FLAGWunused_comparison)
      target_compile_options(${name} PRIVATE -Wno-unused-comparison)
    endif()
    add_dependencies(build-units ${name})
    # Generate into bin/test/unit/<output_dir>.
    set(test_bin_dir ${PROJECT_BINARY_DIR}/bin/test/unit/${output_dir})
    set_target_properties(${name}
      PROPERTIES RUNTIME_OUTPUT_DIRECTORY ${test_bin_dir})
    # The test target is prefixed with test identifier 'unit/' and the path,
    # e.g., for '<output_dir>/myunittest.h'
    #   we create test target 'unit/<output_dir>/myunittest'
    #   and run it with 'ctest -R "example/<output_dir>/myunittest"'.
    if("${output_dir}" STREQUAL "")
      set(test_name unit/${name})
    else()
      set(test_name unit/${output_dir}/${name})
    endif()
    add_test(${test_name} ${test_bin_dir}/${name})
    set_tests_properties(${test_name} PROPERTIES
      LABELS "unit"
      TIMEOUT ${unit_test_timeout}
      ENVIRONMENT "${CVC5_TEST_ENV}")
    # set_tests_properties(${test_name} PROPERTIES FIXTURES_REQUIRED build_units_fixture)
  endif()
endmacro()

macro(cvc5_add_unit_test_black name output_dir)
  cvc5_add_unit_test(FALSE ${name} ${output_dir})
endmacro()
macro(cvc5_add_unit_test_white name output_dir)
  cvc5_add_unit_test(TRUE ${name} ${output_dir})
endmacro()

add_subdirectory(api)
add_subdirectory(base)
add_subdirectory(context)
add_subdirectory(main)
add_subdirectory(node)
add_subdirectory(options)
add_subdirectory(parser)
add_subdirectory(printer)
add_subdirectory(proof)
add_subdirectory(prop)
add_subdirectory(theory)
add_subdirectory(preprocessing)
add_subdirectory(util)
add_subdirectory(expr)
