#include "terminals.hpp"

namespace {
struct Layer {
    vector<int> parent;
    vector<unsigned char> letter;
    vector<int> frontier;
    explicit Layer(int n) : parent(n, -2), letter(n) {}
};

void exact(const DFA& base, istream& requested, int limit, int max_depth) {
    const int size = base.table.size();
    vector<vector<unsigned char>> wanted(max_depth + 1, vector<unsigned char>(size));
    for (int q, d; requested >> q >> d;) {
        assert(0 <= q && q < size && 1 <= d && d <= max_depth);
        wanted[d][q] = limit;
    }
    vector<Layer> layers;
    for (int d = 0; d <= max_depth; ++d) layers.emplace_back(size);
    layers[0].frontier.push_back(0);
    for (int d = 1; d <= max_depth; ++d) {
        auto& current = layers[d];
        for (int q : layers[d-1].frontier) {
            for (int x = (d == 1 ? 1 : 0); x < 19; ++x) {
                int r = base.table[q][x];
                if (current.parent[r] == -2) {
                    current.parent[r] = q;
                    current.letter[r] = x;
                    current.frontier.push_back(r);
                }
                if (wanted[d][r]) {
                    --wanted[d][r];
                    W word(d, 'a');
                    word[d-1] += x;
                    int v = q;
                    for (int h = d-1; h >= 1; --h) {
                        word[h-1] += layers[h].letter[v];
                        v = layers[h].parent[v];
                    }
                    cout << r << ' ' << d << ' ' << word << '\n';
                }
            }
        }
    }
}
}

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) return 2;
    ifstream source(argv[1]), wanted(argv[2]);
    DFA base;
    if (!read_table(source, base) || !wanted) return 3;
    const int size = base.table.size();
    const int limit = stoi(argv[3]);
    assert(0 < limit && limit <= 255);
    if (argc == 5) {
        int max_depth = stoi(argv[4]);
        assert(1 <= max_depth && max_depth <= 24);
        exact(base, wanted, limit, max_depth);
        return 0;
    }
    vector<int> remaining(size);
    for (int q; wanted >> q;) {
        assert(0 <= q && q < size);
        remaining[q] = limit;
    }

    // The edge from a separate initial vertex enforces a positive first pair.
    vector<int> parent(size, -2), letter(size), todo;
    auto discover = [&](int q, int p, int x) {
        if (parent[q] != -2) return;
        parent[q] = p;
        letter[q] = x;
        todo.push_back(q);
    };
    for (int x = 1; x < 19; ++x) discover(base.table[0][x], -1, x);
    for (size_t i = 0; i < todo.size(); ++i) {
        int q = todo[i];
        for (int x = 0; x < 19; ++x) discover(base.table[q][x], q, x);
    }
    auto spell = [&](int q) {
        W word;
        for (; q != -1; q = parent[q]) word.push_back(char(97 + letter[q]));
        reverse(word.begin(), word.end());
        return word;
    };

    for (int x = 1; x < 19; ++x) {
        int r = base.table[0][x];
        if (remaining[r]) {
            --remaining[r];
            cout << r << ' ' << char(97 + x) << '\n';
        }
    }
    for (int q : todo) {
        for (int x = 0; x < 19; ++x) {
            int r = base.table[q][x];
            if (remaining[r]) {
                --remaining[r];
                cout << r << ' ' << spell(q) << char(97 + x) << '\n';
            }
        }
    }
}
