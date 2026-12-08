// Exact overlapping 16-bit word census of an MSB-first packed bitstream.
// Usage: census_16bit input.bits bit_count output.csv
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>

int main(int argc, char **argv) {
  try {
    if (argc != 4) throw std::runtime_error("usage: census_16bit input.bits bit_count output.csv");
    const std::string arg(argv[2]);
    if (arg.empty() || arg.find_first_not_of("0123456789") != std::string::npos)
      throw std::runtime_error("bit_count must be a nonnegative integer");
    const uint64_t n = std::stoull(arg);
    if (n < 16) throw std::runtime_error("bit_count must be at least 16");
    const int fd = open(argv[1], O_RDONLY);
    if (fd < 0) throw std::runtime_error("cannot open input");
    struct stat st{};
    if (fstat(fd, &st) || st.st_size < 0 || uint64_t(st.st_size) < n / 8 + (n % 8 != 0))
      throw std::runtime_error("input is shorter than bit_count");
    const size_t nbytes = n / 8 + (n % 8 != 0);
    auto *buf = static_cast<const uint8_t *>(mmap(nullptr, nbytes, PROT_READ, MAP_PRIVATE, fd, 0));
    if (buf == MAP_FAILED) throw std::runtime_error("mmap failed");
    std::array<uint64_t, 65536> counts{};
    uint32_t word = (uint32_t(buf[0]) << 8) | buf[1];
    ++counts[word];
    auto step = [&](uint32_t bit) { word = ((word << 1) | bit) & 65535; ++counts[word]; };
    for (uint64_t i = 2; i < n / 8; ++i) {
      const uint32_t b = buf[i];
      step((b >> 7) & 1); step((b >> 6) & 1); step((b >> 5) & 1); step((b >> 4) & 1);
      step((b >> 3) & 1); step((b >> 2) & 1); step((b >> 1) & 1); step(b & 1);
    }
    if (n % 8) {
      uint32_t b = buf[n / 8];
      for (unsigned j = 0; j < n % 8; ++j) step((b >> (7 - j)) & 1);
    }
    munmap(const_cast<uint8_t *>(buf), nbytes);
    close(fd);
    std::ofstream out(argv[3]);
    if (!out) throw std::runtime_error("cannot open output");
    out << "pattern,count\n";
    uint64_t total = 0;
    for (size_t i = 0; i < counts.size(); ++i) {
      out << std::bitset<16>(i) << ',' << counts[i] << '\n';
      total += counts[i];
    }
    out.close();
    if (!out) throw std::runtime_error("error writing output");
    if (total != n - 15) throw std::runtime_error("internal window count mismatch");
    std::cout << "windows=" << total << "\n";
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
}
