find_package(CLI11 CONFIG REQUIRED)
find_package(reproc++ CONFIG REQUIRED)

add_executable(mtg src/main.cpp)
target_compile_definitions(mtg PRIVATE MTG_VERSION="${PROJECT_VERSION}")
target_link_libraries(mtg PRIVATE CLI11::CLI11 seeded-shuffle)

set(spec_dir ${PROJECT_SOURCE_DIR}/spec)
if(NOT EXISTS ${spec_dir})
  set(spec_dir ${PROJECT_SOURCE_DIR}/../spec)
endif()

add_executable(mtg_tests tests/cli_test.cpp)
target_compile_definitions(mtg_tests PRIVATE MTG_BINARY="$<TARGET_FILE:mtg>"
  MTG_VECTORS="${spec_dir}/vectors/shuffle.txt")
target_link_libraries(mtg_tests PRIVATE Catch2::Catch2WithMain rapidcheck reproc++
  seeded-shuffle)
add_dependencies(mtg_tests mtg)
catch_discover_tests(mtg_tests PROPERTIES TIMEOUT 120)
