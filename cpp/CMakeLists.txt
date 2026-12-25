cmake_minimum_required(VERSION 4.5)
project(mtg VERSION 0.1.0 LANGUAGES CXX)

if(NOT CMAKE_CXX_COMPILER_ID STREQUAL "GNU" OR NOT CMAKE_CXX_COMPILER_VERSION VERSION_EQUAL 15.2.0)
  message(FATAL_ERROR "g++ 15.2.0 is required, found ${CMAKE_CXX_COMPILER_ID} ${CMAKE_CXX_COMPILER_VERSION}")
endif()

set(CMAKE_CXX_STANDARD 23)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_CXX_SCAN_FOR_MODULES OFF)
add_compile_options(
  -Wall
  -Wextra
  -Wpedantic
  -Wcast-align
  -Wcast-qual
  -Wconversion
  -Wdouble-promotion
  -Wduplicated-branches
  -Wduplicated-cond
  -Wextra-semi
  -Wformat=2
  -Wimplicit-fallthrough
  -Wlogical-op
  -Wmisleading-indentation
  -Wmissing-declarations
  -Wnon-virtual-dtor
  -Wnull-dereference
  -Wold-style-cast
  -Woverloaded-virtual
  -Wshadow
  -Wsign-conversion
  -Wswitch-enum
  -Wundef
  -Wuseless-cast)

enable_testing()
find_package(Catch2 3 CONFIG REQUIRED)
include(Catch)
find_package(rapidcheck CONFIG REQUIRED)

add_subdirectory(packages/seeded-shuffle)
add_subdirectory(packages/turn-game)
add_subdirectory(apps/mtg)
