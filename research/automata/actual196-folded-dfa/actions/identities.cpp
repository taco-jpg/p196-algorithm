#include "core.hpp"

int main() {
    constexpr int last = 240;
    constexpr int horizon = 60;
    map<pair<int,int>, tuple<int,int,int,W,W>> same;
    map<int, tuple<int,int,int,W,W>> square;
    size_t replacements = 0, repetitions = 0;
    auto orbit0 = orbit(last);
    for (int t = 0; t <= last; ++t) {
        const W& word = orbit0[t];
        for (int i = 0; i + 1 < int(word.size()); ++i) {
            int x = word[i]-'a';
            for (int y = i == 0; y < 19; ++y) {
                if (x == y) continue;
                pair<int,int> edge = minmax(x,y);
                if (same.count(edge)) continue;
                W swap = word;
                swap[i] = char('a'+y);
                ++replacements;
                int d = eventually(swap,horizon);
                if (d >= 0) same.emplace(edge, tuple{t,i,d,word,swap});
            }
            if (square.count(x)) continue;
            W altered = word;
            altered.insert(i, 1, word[i]);
            ++repetitions;
            int d = eventually(altered,horizon);
            if (d >= 0) square.emplace(x, tuple{t,i,d,word,altered});
        }
    }
    cout << "tests " << replacements << ' ' << repetitions << '\n';
    for (auto& [edge, row] : same) {
        auto& [t,i,d,u,v] = row;
        cout << "distinct " << edge.first << ' ' << edge.second << ' ' << t << ' ' << i << ' ' << d << ' ' << u << ' ' << v << '\n';
    }
    for (auto& [x, row] : square) {
        auto& [t,i,d,u,v] = row;
        cout << "square " << x << ' ' << x << ' ' << t << ' ' << i << ' ' << d << ' ' << u << ' ' << v << '\n';
    }
}
