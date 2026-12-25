add_library(turn-game INTERFACE)
target_sources(turn-game INTERFACE FILE_SET HEADERS BASE_DIRS include
  FILES include/turn_game/game.hpp)
target_compile_features(turn-game INTERFACE cxx_std_23)

add_executable(turn_game_tests tests/game_test.cpp)
target_link_libraries(turn_game_tests PRIVATE turn-game Catch2::Catch2WithMain rapidcheck)
catch_discover_tests(turn_game_tests PROPERTIES TIMEOUT 120)
