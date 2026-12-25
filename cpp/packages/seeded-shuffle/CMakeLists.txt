add_library(seeded-shuffle INTERFACE)
target_sources(seeded-shuffle INTERFACE FILE_SET HEADERS BASE_DIRS include
  FILES include/seeded_shuffle/shuffle.hpp)
target_compile_features(seeded-shuffle INTERFACE cxx_std_23)

add_executable(seeded_shuffle_tests tests/shuffle_test.cpp)
target_link_libraries(seeded_shuffle_tests PRIVATE seeded-shuffle Catch2::Catch2WithMain rapidcheck)
catch_discover_tests(seeded_shuffle_tests PROPERTIES TIMEOUT 120)
