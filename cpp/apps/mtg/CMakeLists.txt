find_package(CLI11 CONFIG REQUIRED)
find_package(reproc++ CONFIG REQUIRED)

add_executable(mtg src/main.cpp)
target_compile_definitions(mtg PRIVATE MTG_VERSION="${PROJECT_VERSION}")
target_link_libraries(mtg PRIVATE CLI11::CLI11)

add_executable(mtg_tests tests/cli_test.cpp)
target_compile_definitions(mtg_tests PRIVATE MTG_BINARY="$<TARGET_FILE:mtg>")
target_link_libraries(mtg_tests PRIVATE Catch2::Catch2WithMain reproc++)
add_dependencies(mtg_tests mtg)
catch_discover_tests(mtg_tests)
