#include "core.hpp"

int main() {
    constexpr int bound = 900;
    constexpr int length = 96;
    constexpr int horizon = 144;
    auto actual = orbit(bound);
    size_t tested = 0;
    for (int t = 0; t <= bound; ++t) {
        const W& original = actual[t];
        for (int i = 0; i < int(original.size()); ++i) {
            if (i && original[i-1] == 's') continue;
            W candidate = original;
            candidate.insert(i,length,'s');
            ++tested;
            int d = eventually(candidate,horizon);
            if (d < 0) continue;
            cout << t << ' ' << i << ' ' << d << ' ' << original << '\n';
        }
    }
    cout << "TESTED " << tested << '\n';
}
