#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>

// Finite relaxation only. Both front pairs share the actual outer-clock
// transition; their deeper ports remain independent binary controls.
static constexpr std::uint32_t pair_count = 19 * 19;
static constexpr std::uint32_t state_count = 18 * pair_count * pair_count;

static std::uint32_t encode(unsigned a, unsigned left, unsigned right) {
  assert(1 <= a && a <= 18 && left < pair_count && right < pair_count);
  return ((a - 1) * pair_count + left) * pair_count + right;
}

static unsigned front_step(unsigned g, unsigned p, unsigned f, unsigned e) {
  const unsigned c = (f + e) / 10;
  const unsigned b = (p + c) / 10;
  const unsigned z = (p + c) % 10 + p % 10;
  unsigned p1, f1;
  if (g == 0) {
    if (b == 1) { p1 = 1; f1 = z; }
    else { p1 = z; f1 = (f + e) % 10 + (f + p / 10) % 10; }
  } else {
    p1 = p % 10 + b;
    f1 = (p + c) % 10 + (f + p / 10) % 10;
  }
  assert(p1 <= 18 && f1 <= 18);
  return p1 * 19 + f1;
}

int main() {
  const auto begin = std::chrono::steady_clock::now();
  unsigned target_count;
  if (!(std::cin >> target_count)) return 2;
  std::array<bool,18 * pair_count> target{};
  for (unsigned i = 0; i < target_count; ++i) {
    unsigned a,p,f; std::cin >> a >> p >> f;
    assert(1 <= a && a <= 18 && p <= 18 && f <= 18);
    target[(a - 1) * pair_count + p * 19 + f] = true;
  }
  unsigned next_front[2][pair_count][2];
  for (unsigned g=0; g<2; ++g)
    for (unsigned p=0; p<19; ++p)
      for (unsigned f=0; f<19; ++f)
        for (unsigned e=0; e<2; ++e)
          next_front[g][p*19+f][e] = front_step(g,p,f,e);
  std::vector<std::int32_t> parent(state_count, -1);
  std::vector<std::uint8_t> port(state_count, 0);
  std::vector<std::uint32_t> queue;
  queue.reserve(state_count);
  unsigned a0=8, pl0=3, fl0=8, pr0=5, fr0=13;
  std::cin >> a0 >> pl0 >> fl0 >> pr0 >> fr0;
  const std::uint32_t start = encode(a0,pl0*19+fl0,pr0*19+fr0);
  parent[start] = static_cast<std::int32_t>(start);
  queue.push_back(start);
  std::uint32_t found = state_count;
  std::uint64_t examined_edges = 0;
  std::size_t head = 0;
  for (; head < queue.size() && found == state_count; ++head) {
    const auto v = queue[head];
    const unsigned right = v % pair_count;
    const unsigned left = (v / pair_count) % pair_count;
    const unsigned a = v / (pair_count * pair_count) + 1;
    for (unsigned d=0; d<2 && found == state_count; ++d) {
      const unsigned g = (a+d)/10;
      const unsigned a1 = g == 0 ? 2*a+d : a%10+1;
      for (unsigned el=0; el<2 && found == state_count; ++el)
        for (unsigned er=0; er<2; ++er) {
          ++examined_edges;
          const unsigned l1 = next_front[g][left][el];
          const unsigned r1 = next_front[g][right][er];
          const auto w = encode(a1,l1,r1);
          if (parent[w] != -1) continue;
          parent[w] = static_cast<std::int32_t>(v);
          port[w] = static_cast<std::uint8_t>(4*d+2*el+er);
          queue.push_back(w);
          if (l1 == r1 && target[(a1-1)*pair_count+l1]) {
            found = w;
            break;
          }
        }
    }
  }
  std::vector<std::uint32_t> reverse_path;
  if (found != state_count) {
    for (auto v=found;;v=static_cast<std::uint32_t>(parent[v])) {
      reverse_path.push_back(v);
      if (v==start) break;
    }
  }
  std::cout << "{\"found\":" << (found != state_count ? "true":"false")
    << ",\"domain_size\":" << state_count
    << ",\"discovered\":" << queue.size()
    << ",\"expanded\":" << head
    << ",\"examined_edges\":" << examined_edges
    << ",\"elapsed_seconds\":"
    << std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()
    << ",\"states\":[";
  bool comma=false;
  for (auto it=reverse_path.rbegin();it!=reverse_path.rend();++it) {
    const auto v=*it;
    const unsigned r=v%pair_count,l=(v/pair_count)%pair_count;
    const unsigned a=v/(pair_count*pair_count)+1;
    if(comma) std::cout<<','; comma=true;
    std::cout << '['<<a<<','<<l/19<<','<<l%19<<','<<r/19<<','<<r%19<<']';
  }
  std::cout << "],\"controls\":[";
  comma=false;
  for (std::size_t i=reverse_path.size();i>1;--i) {
    const unsigned u=port[reverse_path[i-2]];
    if(comma) std::cout<<','; comma=true;
    std::cout << '['<<u/4<<','<<(u/2)%2<<','<<u%2<<']';
  }
  std::cout << "]}\n";
}
