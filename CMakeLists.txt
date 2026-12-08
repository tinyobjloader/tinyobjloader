#Tiny Object Loader Cmake configuration file.
#This configures the Cmake system with multiple properties, depending
#on the platform and configuration it is set to build in.
cmake_minimum_required(VERSION 3.16)
project(tinyobjloader CXX)
set(TINYOBJLOADER_SOVERSION 2)
set(TINYOBJLOADER_VERSION 2.0.1)

#optional double precision support
option(TINYOBJLOADER_USE_DOUBLE "Build library with double precision instead of single (float)" OFF)

list(APPEND CMAKE_MODULE_PATH ${PROJECT_SOURCE_DIR}/cmake)
list(APPEND CMAKE_MODULE_PATH ${PROJECT_SOURCE_DIR}/cmake/sanitizers)
find_package(Sanitizers) # Address sanitizer (-DSANITIZE_ADDRESS=ON)


if(TINYOBJLOADER_USE_DOUBLE)
  set(LIBRARY_NAME ${PROJECT_NAME}_double)
else()
  set(LIBRARY_NAME ${PROJECT_NAME})
endif()

#Folder Shortcuts
set(TINYOBJLOADEREXAMPLES_DIR ${CMAKE_CURRENT_SOURCE_DIR}/examples)

set(tinyobjloader-Source
  ${CMAKE_CURRENT_SOURCE_DIR}/tiny_obj_loader.h
  ${CMAKE_CURRENT_SOURCE_DIR}/tiny_obj_loader.cc
  )

set(tinyobjloader-Example-Source
  ${CMAKE_CURRENT_SOURCE_DIR}/loader_example.cc
  )

set(tinyobjloader-examples-objsticher
  ${TINYOBJLOADEREXAMPLES_DIR}/obj_sticher/obj_writer.h
  ${TINYOBJLOADEREXAMPLES_DIR}/obj_sticher/obj_writer.cc
  ${TINYOBJLOADEREXAMPLES_DIR}/obj_sticher/obj_sticher.cc
  )

#Install destinations
include(GNUInstallDirs)

set(TINYOBJLOADER_CMAKE_DIR ${CMAKE_INSTALL_LIBDIR}/${PROJECT_NAME}/cmake)
set(TINYOBJLOADER_DOC_DIR ${CMAKE_INSTALL_DOCDIR})
set(TINYOBJLOADER_INCLUDE_DIR ${CMAKE_INSTALL_INCLUDEDIR})
set(TINYOBJLOADER_LIBRARY_DIR ${CMAKE_INSTALL_LIBDIR})
set(TINYOBJLOADER_PKGCONFIG_DIR ${CMAKE_INSTALL_LIBDIR}/pkgconfig)
set(TINYOBJLOADER_RUNTIME_DIR ${CMAKE_INSTALL_BINDIR})

option(TINYOBJLOADER_BUILD_TEST_LOADER "Build Example Loader Application" OFF)

set(CMAKE_CXX_STANDARD 11)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)



add_library(${LIBRARY_NAME} ${tinyobjloader-Source})
add_sanitizers(${LIBRARY_NAME})

if(BUILD_SHARED_LIBS)
  set_target_properties(${LIBRARY_NAME} PROPERTIES
    SOVERSION ${TINYOBJLOADER_SOVERSION}
    WINDOWS_EXPORT_ALL_SYMBOLS ON
  )
endif()

if(TINYOBJLOADER_USE_DOUBLE)
  target_compile_definitions(${LIBRARY_NAME} PUBLIC TINYOBJLOADER_USE_DOUBLE)
endif()

set_target_properties(${LIBRARY_NAME} PROPERTIES VERSION ${TINYOBJLOADER_VERSION})

target_include_directories(${LIBRARY_NAME} INTERFACE
  $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}>
  $<INSTALL_INTERFACE:${TINYOBJLOADER_INCLUDE_DIR}>
  )

export(TARGETS ${LIBRARY_NAME} FILE ${PROJECT_NAME}-targets.cmake)

if(TINYOBJLOADER_BUILD_TEST_LOADER)
  add_executable(test_loader ${tinyobjloader-Example-Source})
  target_link_libraries(test_loader ${LIBRARY_NAME})
endif()

option(TINYOBJLOADER_BUILD_OBJ_STICHER "Build OBJ Sticher Application" OFF)
if(TINYOBJLOADER_BUILD_OBJ_STICHER)
  add_executable(obj_sticher ${tinyobjloader-examples-objsticher})
  target_link_libraries(obj_sticher ${LIBRARY_NAME})

  install(TARGETS
    obj_sticher
    DESTINATION
    ${TINYOBJLOADER_RUNTIME_DIR}
    )
endif()

# ---------------------------------------------------------------------------
# Pure C11 loader (tiny_obj_c + tobj_tess)
# ---------------------------------------------------------------------------
option(TINYOBJLOADER_BUILD_C_LIBRARY "Build the pure-C11 loader (tiny_obj_c)" ON)
option(TINYOBJLOADER_C_ENABLE_FILE_IO "tiny_obj_c: file loading helpers" ON)
option(TINYOBJLOADER_C_ENABLE_MMAP "tiny_obj_c: mmap-based file loading" OFF)
option(TINYOBJLOADER_C_ENABLE_SIMD "tiny_obj_c: SIMD newline scan" OFF)
option(TINYOBJLOADER_C_ENABLE_MULTITHREADING "tiny_obj_c: multithreaded parse" OFF)
option(TINYOBJLOADER_BUILD_PHYS_LIBRARY "Build the hosted C11 physics sidecar" ON)
option(TINYOBJLOADER_BUILD_REFINE_LIBRARY "Build the hosted C11 face refinement sidecar" ON)
option(TINYOBJLOADER_C_BUILD_TESTS "tiny_obj_c: build C test drivers" OFF)

if(TINYOBJLOADER_BUILD_C_LIBRARY)
  enable_language(C)
  set(CMAKE_C_STANDARD 11)
  set(CMAKE_C_STANDARD_REQUIRED ON)
  set(CMAKE_C_EXTENSIONS OFF)

  add_library(tinyobjloader_c
    ${CMAKE_CURRENT_SOURCE_DIR}/tiny_obj_c.c
    ${CMAKE_CURRENT_SOURCE_DIR}/tobj_tess.c)
  add_sanitizers(tinyobjloader_c)
  target_include_directories(tinyobjloader_c PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}>
    $<INSTALL_INTERFACE:${TINYOBJLOADER_INCLUDE_DIR}>)

  if(TINYOBJLOADER_BUILD_PHYS_LIBRARY)
    add_library(tinyobjloader_phys tobj_phys.c)
    target_link_libraries(tinyobjloader_phys PUBLIC tinyobjloader_c)
    if(UNIX)
      target_link_libraries(tinyobjloader_phys PUBLIC m)
    endif()
    add_sanitizers(tinyobjloader_phys)
    install(TARGETS tinyobjloader_phys
      EXPORT ${PROJECT_NAME}-targets
      DESTINATION ${TINYOBJLOADER_LIBRARY_DIR})
    install(FILES tobj_phys.h DESTINATION ${TINYOBJLOADER_INCLUDE_DIR})
  endif()

  if(TINYOBJLOADER_BUILD_REFINE_LIBRARY)
    add_library(tinyobjloader_refine tobj_refine.c)
    target_link_libraries(tinyobjloader_refine PUBLIC tinyobjloader_c)
    if(UNIX)
      target_link_libraries(tinyobjloader_refine PUBLIC m)
    endif()
    add_sanitizers(tinyobjloader_refine)
    install(TARGETS tinyobjloader_refine
      EXPORT ${PROJECT_NAME}-targets
      DESTINATION ${TINYOBJLOADER_LIBRARY_DIR})
    install(FILES tobj_refine.h DESTINATION ${TINYOBJLOADER_INCLUDE_DIR})
  endif()

  if(TINYOBJLOADER_C_ENABLE_FILE_IO)
    target_compile_definitions(tinyobjloader_c PUBLIC TOBJ_ENABLE_FILE_IO)
  endif()
  if(TINYOBJLOADER_C_ENABLE_MMAP)
    target_compile_definitions(tinyobjloader_c PUBLIC TOBJ_ENABLE_MMAP)
  endif()
  if(TINYOBJLOADER_C_ENABLE_SIMD)
    target_compile_definitions(tinyobjloader_c PUBLIC TOBJ_ENABLE_SIMD)
  endif()
  if(TINYOBJLOADER_C_ENABLE_MULTITHREADING)
    find_package(Threads REQUIRED)
    target_compile_definitions(tinyobjloader_c PUBLIC TOBJ_ENABLE_MULTITHREADING)
    target_link_libraries(tinyobjloader_c PUBLIC Threads::Threads)
  endif()

  install(TARGETS tinyobjloader_c
    EXPORT ${PROJECT_NAME}-targets
    DESTINATION ${TINYOBJLOADER_LIBRARY_DIR})
  install(FILES
    tiny_obj_c.h tiny_obj_c_pub.inc tiny_obj_c_impl.inc
    tobj_tess.h tobj_tess_pub.inc tobj_tess_impl.inc
    DESTINATION ${TINYOBJLOADER_INCLUDE_DIR})

  if(TINYOBJLOADER_C_BUILD_TESTS)
    add_executable(tester_c tests/tester_c.c)
    target_link_libraries(tester_c tinyobjloader_c)
    target_compile_definitions(tester_c PRIVATE TOBJ_ENABLE_FILE_IO)
    add_executable(tess_tester tests/tess_tester.c
      ${CMAKE_CURRENT_SOURCE_DIR}/tobj_tess.c)
    target_include_directories(tess_tester PRIVATE ${CMAKE_CURRENT_SOURCE_DIR})
    if(UNIX)
      target_link_libraries(tester_c m)
      target_link_libraries(tess_tester m)
    endif()
    enable_testing()
    if(TARGET tinyobjloader_refine)
      add_executable(refine_tester tests/refine_tester.c)
      target_link_libraries(refine_tester tinyobjloader_refine)
      add_test(NAME refine_tester COMMAND refine_tester)
    endif()
    if(TARGET tinyobjloader_phys)
      add_executable(phys_test tests/phys_test.c)
      target_link_libraries(phys_test tinyobjloader_phys)
      add_test(NAME phys_test COMMAND phys_test
               WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR}/tests)
    endif()
    add_test(NAME tester_c COMMAND tester_c
             WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR}/tests)
    add_test(NAME tess_tester COMMAND tess_tester)
  endif()

  if(DEFINED ENV{LIB_FUZZING_ENGINE})
    add_executable(fuzz_tobj_c fuzzer/fuzz_tobj_c.c)
    target_link_libraries(fuzz_tobj_c tinyobjloader_c $ENV{LIB_FUZZING_ENGINE})
  endif()
endif()

#Write CMake package config files
include(CMakePackageConfigHelpers)

configure_package_config_file(
  ${PROJECT_NAME}-config.cmake.in
  ${PROJECT_NAME}-config.cmake
  INSTALL_DESTINATION
  ${TINYOBJLOADER_CMAKE_DIR}
  PATH_VARS
  TINYOBJLOADER_INCLUDE_DIR
  TINYOBJLOADER_LIBRARY_DIR
  NO_CHECK_REQUIRED_COMPONENTS_MACRO
  )

write_basic_package_version_file(${PROJECT_NAME}-config-version.cmake
  VERSION
  ${TINYOBJLOADER_VERSION}
  COMPATIBILITY
  SameMajorVersion
  )

#pkg-config file
configure_file(${PROJECT_NAME}.pc.in ${LIBRARY_NAME}.pc @ONLY)

if(DEFINED ENV{LIB_FUZZING_ENGINE})
  add_executable(fuzz_ParseFromString fuzzer/fuzz_ParseFromString.cc)
  target_link_libraries(fuzz_ParseFromString ${LIBRARY_NAME} $ENV{LIB_FUZZING_ENGINE})
endif()

#Installation
install(TARGETS
  ${LIBRARY_NAME}
  EXPORT ${PROJECT_NAME}-targets
  DESTINATION
  ${TINYOBJLOADER_LIBRARY_DIR}
  PUBLIC_HEADER DESTINATION
  ${TINYOBJLOADER_INCLUDE_DIR}
  RUNTIME DESTINATION
  ${TINYOBJLOADER_RUNTIME_DIR}
  )
install(EXPORT
  ${PROJECT_NAME}-targets
  NAMESPACE
  tinyobjloader::
  DESTINATION
  ${TINYOBJLOADER_CMAKE_DIR}
  )
install(FILES
  tiny_obj_loader.h
  DESTINATION
  ${TINYOBJLOADER_INCLUDE_DIR}
  )
install(FILES
  LICENSE
  DESTINATION
  ${TINYOBJLOADER_DOC_DIR}
  )
install(FILES
  "${CMAKE_CURRENT_BINARY_DIR}/${PROJECT_NAME}-config.cmake"
  "${CMAKE_CURRENT_BINARY_DIR}/${PROJECT_NAME}-config-version.cmake"
  DESTINATION
  ${TINYOBJLOADER_CMAKE_DIR}
  )
install(FILES
  "${CMAKE_CURRENT_BINARY_DIR}/${LIBRARY_NAME}.pc"
  DESTINATION
  ${TINYOBJLOADER_PKGCONFIG_DIR}
  )

if(NOT TARGET uninstall)
  configure_file(
    ${CMAKE_CURRENT_SOURCE_DIR}/cmake_uninstall.cmake.in
    ${CMAKE_CURRENT_BINARY_DIR}/cmake_uninstall.cmake IMMEDIATE @ONLY)

  add_custom_target(
    uninstall COMMAND ${CMAKE_COMMAND} -P
                      ${CMAKE_CURRENT_BINARY_DIR}/cmake_uninstall.cmake)
endif()

# Independent exact C11 triangulation/remeshing project (opt in).
option(TINYOBJLOADER_BUILD_TESS "Build lib/tess and its OBJ adapter" OFF)
if(TINYOBJLOADER_BUILD_TESS)
  add_subdirectory(lib/tess)
endif()
