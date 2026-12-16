###############################################################################
# This file is part of the cvc5 project.
#
# Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
# in the top-level source directory and their institutional affiliations.
# All rights reserved.  See the file COPYING in the top-level source
# directory for licensing information.
# #############################################################################
#
# Find SymFPU
# SymFPU_FOUND - should always be true
# SymFPU - interface target for the SymFPU headers
##

find_path(SymFPU_INCLUDE_DIR NAMES symfpu/core/unpackedFloat.h)

# Minimum supported version. Only used for diagnostics, SymFPU does not ship
# any version information (no version header, no pkg-config file), so we probe
# for an API change instead, see below.
set(SymFPU_FIND_VERSION "1.2.0")

# Patches applied to SymFPU. The first two fix incorrect encodings for some
# experimental floating-point formats (--fp-exp). They do not affect Float16,
# Float32, Float64 and Float128. The fourth fixes a precondition failure in
# the literal back end when converting to signed bit-vectors. The third patch
# defines SYMFPU_CVC5_PATCH_LEVEL, every later patch increments it. It must be
# at least SymFPU_PATCH_LEVEL. Keep SymFPU_PATCH_LEVEL in sync with the checks
# in src/util/floatingpoint_literal_symfpu_traits.h and
# src/theory/fp/fp_word_blaster.h.
set(SymFPU_PATCH_1
  "${CMAKE_CURRENT_LIST_DIR}/deps-utils/symfpu-0001-fix-conversions-for-experimental-formats.patch")
set(SymFPU_PATCH_2
  "${CMAKE_CURRENT_LIST_DIR}/deps-utils/symfpu-0002-fix-unpacked-exponent-width-for-small-formats.patch")
set(SymFPU_PATCH_3
  "${CMAKE_CURRENT_LIST_DIR}/deps-utils/symfpu-0003-define-cvc5-patch-level.patch")
set(SymFPU_PATCH_4
  "${CMAKE_CURRENT_LIST_DIR}/deps-utils/symfpu-0004-fix-convert-float-to-sbv-precondition.patch")
set(SymFPU_PATCH_LEVEL 4)

set(SymFPU_FOUND_SYSTEM FALSE)
if(SymFPU_INCLUDE_DIR)
  # Found SymFPU to be installed system-wide. Since SymFPU does not expose its
  # version, check for `symfpu::unpackedFloat<t>::makeOne()`, the only
  # declaration added in SymFPU 1.2.0. Earlier versions, including the tagged
  # 1.1.0 release, compute wrong bit-widths for several floating-point
  # conversions, which makes cvc5 fail with errors like "resulting bit-vector
  # size is too large" or crash (cvc5#12662, cvc5#12958).
  include(CheckCXXSourceCompiles)
  include(CMakePushCheckState)
  # RESET, else we inherit CMAKE_REQUIRED_LIBRARIES from earlier find modules
  # (FindGLPK) and turn a header-only check into a link test.
  cmake_push_check_state(RESET)
  set(CMAKE_REQUIRED_INCLUDES "${SymFPU_INCLUDE_DIR}")
  check_cxx_source_compiles(
    "
    #include <symfpu/core/unpackedFloat.h>

    // Minimal stand-in for a SymFPU traits class, enough to instantiate
    // symfpu::unpackedFloat<> without pulling in a back end. Instantiating
    // the class only instantiates the declarations of its members.
    struct probeBitVector {
      probeBitVector(unsigned);
      unsigned getWidth() const;
    };
    struct probeTraits {
      typedef unsigned bwt;
      typedef unsigned fpt;
      typedef bool prop;
      typedef probeBitVector ubv;
      typedef probeBitVector sbv;
    };

    using probe = decltype(&symfpu::unpackedFloat<probeTraits>::makeOne);

    int main() { return 0; }
    "
    SymFPU_COMPATIBLE_VERSION
  )
  cmake_pop_check_state()

  if(SymFPU_COMPATIBLE_VERSION)
    # Without the patches, cvc5 may answer incorrectly for experimental
    # floating-point formats, so we fall back to the bundled version if they
    # are missing.
    file(STRINGS "${SymFPU_INCLUDE_DIR}/symfpu/core/unpackedFloat.h"
         SymFPU_PATCH_LEVEL_DEFINE
         REGEX "^#define SYMFPU_CVC5_PATCH_LEVEL [0-9]+")
    string(REGEX MATCH "[0-9]+$" SymFPU_SYSTEM_PATCH_LEVEL
           "${SymFPU_PATCH_LEVEL_DEFINE}")
    if(SymFPU_SYSTEM_PATCH_LEVEL
       AND NOT SymFPU_SYSTEM_PATCH_LEVEL LESS SymFPU_PATCH_LEVEL)
      set(SymFPU_FOUND_SYSTEM TRUE)
    else()
      message(STATUS "System version for SymFPU at ${SymFPU_INCLUDE_DIR} is \
missing the patches in cmake/deps-utils/symfpu-*.patch")
    endif()
    unset(SymFPU_PATCH_LEVEL_DEFINE)
    unset(SymFPU_SYSTEM_PATCH_LEVEL)
  else()
    message(STATUS "System version for SymFPU at ${SymFPU_INCLUDE_DIR} has \
incompatible version: minimum required ${SymFPU_FIND_VERSION}")
  endif()
endif()

if(NOT SymFPU_FOUND_SYSTEM)
  check_ep_downloaded("SymFPU-EP")
  if(NOT SymFPU-EP_DOWNLOADED)
    check_auto_download("SymFPU" "")
  endif()

  include(ExternalProject)
  include(deps-helper)

  find_package(Patch)
  if(NOT Patch_FOUND)
    message(FATAL_ERROR "Can not build SymFPU, missing binary for patch")
  endif()

  set(SymFPU_COMMIT "40bdec00e99f8ea1b96c3dac0a05eed11c541639")
  set(SymFPU_CHECKSUM "ba17877fbf0c851e113fddaab225152f1c0b2044429396b56b2f113832e36ce5")

  ExternalProject_Add(
    SymFPU-EP
    ${COMMON_EP_CONFIG}
    URL https://github.com/martin-cs/symfpu/archive/${SymFPU_COMMIT}.tar.gz
    URL_HASH SHA256=${SymFPU_CHECKSUM}
    PATCH_COMMAND ${Patch_EXECUTABLE} -p1 -d <SOURCE_DIR> -i ${SymFPU_PATCH_1}
    COMMAND ${Patch_EXECUTABLE} -p1 -d <SOURCE_DIR> -i ${SymFPU_PATCH_2}
    COMMAND ${Patch_EXECUTABLE} -p1 -d <SOURCE_DIR> -i ${SymFPU_PATCH_3}
    COMMAND ${Patch_EXECUTABLE} -p1 -d <SOURCE_DIR> -i ${SymFPU_PATCH_4}
    CONFIGURE_COMMAND ""
    BUILD_COMMAND ""
    INSTALL_COMMAND ${CMAKE_COMMAND} -E copy_directory <SOURCE_DIR>/core
                    <INSTALL_DIR>/include/symfpu/core
    COMMAND ${CMAKE_COMMAND} -E copy_directory <SOURCE_DIR>/utils
            <INSTALL_DIR>/include/symfpu/utils
  )
  # Re-extract the sources if a patch changes, since the patch step fails on
  # already patched sources.
  ExternalProject_Add_StepDependencies(
    SymFPU-EP download ${SymFPU_PATCH_1} ${SymFPU_PATCH_2} ${SymFPU_PATCH_3}
    ${SymFPU_PATCH_4})

  set(SymFPU_INCLUDE_DIR "${DEPS_BASE}/include/")
endif()

set(SymFPU_FOUND TRUE)

add_library(SymFPU INTERFACE IMPORTED GLOBAL)
set_target_properties(
  SymFPU PROPERTIES INTERFACE_SYSTEM_INCLUDE_DIRECTORIES "${SymFPU_INCLUDE_DIR}"
)

mark_as_advanced(SymFPU_FOUND)
mark_as_advanced(SymFPU_FOUND_SYSTEM)
mark_as_advanced(SymFPU_INCLUDE_DIR)
mark_as_advanced(SymFPU_COMPATIBLE_VERSION)

if(SymFPU_FOUND_SYSTEM)
  message(STATUS "Found SymFPU: ${SymFPU_INCLUDE_DIR}")
else()
  message(STATUS "Building SymFPU: ${SymFPU_INCLUDE_DIR}")
  add_dependencies(SymFPU SymFPU-EP)
endif()
