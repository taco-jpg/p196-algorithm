#include "core.hpp"
#include <map>

struct Witness { int time, pos, distance; W original, changed; };

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int last = atoi(argv[1]), horizon = atoi(argv[2]);
    auto words = orbit(last);
    map<pair<char,char>, Witness> found;
    size_t trials = 0;
    for (int t=0; t<=last; ++t) {
        const W& original = words[t];
        for (int i=0; i+2<int(original.size()); ++i) {
            auto [a, b] = minmax(original[i], original[i+1]);
            if (a == b || found.count({a,b}) || (i == 0 && original[i+1]=='a')) continue;
            W altered = original;
            swap(altered[i], altered[i+1]);
            ++trials;
            int distance = eventually(altered, horizon);
            if (distance >= 0) found.emplace(pair{a,b}, Witness{t,i,distance,original,altered});
        }
    }
    cout << "trials " << trials << " found " << found.size() << "\n";
    for (const auto& [letters, w] : found) {
        cout << letters.first << letters.second << ' ' << w.time << ' ' << w.pos << ' ' << w.distance
             << ' ' << w.original << ' ' << w.changed << "\n";
    }
}
