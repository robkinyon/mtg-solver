find_package(CLI11 CONFIG REQUIRED)
find_package(reproc++ CONFIG REQUIRED)
find_package(tomlplusplus CONFIG REQUIRED)

add_library(mtg_game STATIC src/events.cpp src/game.cpp src/reading.cpp src/mana.cpp
  src/strategy.cpp)
target_include_directories(mtg_game PUBLIC include)
target_link_libraries(mtg_game PUBLIC turn-game
  PRIVATE seeded-shuffle tomlplusplus::tomlplusplus)

add_executable(mtg src/main.cpp)
target_compile_definitions(mtg PRIVATE MTG_VERSION="${PROJECT_VERSION}")
target_link_libraries(mtg PRIVATE CLI11::CLI11 mtg_game seeded-shuffle)

set(spec_dir ${PROJECT_SOURCE_DIR}/spec)
if(NOT EXISTS ${spec_dir})
  set(spec_dir ${PROJECT_SOURCE_DIR}/../spec)
endif()

add_executable(mtg_tests tests/cli_test.cpp tests/events_test.cpp tests/game_test.cpp
  tests/reading_test.cpp
  tests/statements_test.cpp tests/strategy_test.cpp)
target_compile_definitions(mtg_tests PRIVATE MTG_BINARY="$<TARGET_FILE:mtg>"
  MTG_VECTORS="${spec_dir}/vectors")
target_link_libraries(mtg_tests PRIVATE Catch2::Catch2WithMain rapidcheck reproc++
  mtg_game seeded-shuffle)
add_dependencies(mtg_tests mtg)
catch_discover_tests(mtg_tests PROPERTIES TIMEOUT 120)
