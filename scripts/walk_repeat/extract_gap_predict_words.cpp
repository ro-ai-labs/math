// Extract fixed 16-bit words from a packed, MSB-first bit stream.
// Usage: extract_gap_predict_words FILE WORD16 [WORD16 ...] > occurrences.csv
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    std::vector<uint16_t> patterns;
    for (int j = 2; j < argc; ++j) {
        unsigned word = 0;
        for (const char *s = argv[j]; *s; ++s) {
            if (*s != '0' && *s != '1') return 2;
            word = (word << 1) | (*s - '0');
        }
        if (__builtin_strlen(argv[j]) != 16) return 2;
        patterns.push_back(word);
    }
    int fd = open(argv[1], O_RDONLY);
    struct stat st{};
    if (fd < 0 || fstat(fd, &st) || st.st_size < 2) return 2;
    auto *data = (const unsigned char *) mmap(nullptr, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    if (data == MAP_FAILED) return 2;
    uint16_t word = 0;
    uint64_t pos = 0;
    std::puts("pattern_index,bit_offset");
    for (uint64_t j = 0; j < uint64_t(st.st_size); ++j) {
        for (int b = 7; b >= 0; --b, ++pos) {
            word = uint16_t((word << 1) | ((data[j] >> b) & 1));
            if (pos < 15) continue;
            for (size_t t = 0; t < patterns.size(); ++t)
                if (word == patterns[t]) std::printf("%zu,%llu\n", t, (unsigned long long)(pos - 15));
        }
    }
    return ferror(stdout) ? 2 : 0;
}
