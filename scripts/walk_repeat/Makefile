CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra

all: repeat_sa minimizer null_generator
repeat_sa: repeat_sa.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<
minimizer: minimizer.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<
null_generator: null_generator.cpp
	$(CXX) $(CXXFLAGS) -o $@ $< -lcrypto

test: all
	python3 test_repeat.py
	python3 test_minimizer.py
	python3 test_convert.py
	python3 test_null_generator.py
	python3 test_diagnostics.py
	python3 test_scalar_distance_export.py
	python3 test_pattern_occurrence_closure.py
	python3 test_subpattern_clusters.py
	cd ../.. && python3 -m unittest discover -s scripts/walk_repeat -p test_reference_walk.py
	cd ../.. && python3 -m unittest discover -s scripts/walk_repeat -p test_fixed_reference_patterns.py
clean:
	rm -f repeat_sa minimizer null_generator
.PHONY: all test clean
