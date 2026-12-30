#pragma once

// A Moore quotient of the exact CURRENT terminal-mask vector.  It is rebuilt
// for every call: a quotient for an earlier mask assignment is never reused.
// The archived exact signature equality is retained; a separate finite
// certificate checker validates every original state, symbol, and mask.
#include "compact_reused.hpp"
#include "automata.hpp"

namespace current_mask {

struct Certified {
    DFA quotient;
    vector<int> projection;
    size_t refinement_rounds = 0;
};

inline bool valid_dfa(const DFA& d, string* reason = nullptr) {
    auto reject = [&](const string& text) {
        if (reason) *reason = text;
        return false;
    };
    if (d.table.empty()) return reject("empty state set");
    if (d.table.size() > size_t(INT_MAX)) return reject("too many states");
    if (d.masks.size() != d.table.size()) return reject("mask/state size mismatch");
    for (size_t i = 0; i < d.table.size(); ++i) {
        if (d.masks[i] < 0 || d.masks[i] > 2047)
            return reject("mask outside eleven terminal slots");
        for (int x = 0; x < 19; ++x)
            if (d.table[i][x] < 0 || size_t(d.table[i][x]) >= d.table.size())
                return reject("transition outside state set");
    }
    return true;
}

// This checker does not run minimization, compare hashes, or trust a producer's
// partition data.  Exact masks keep no-center (bit 0) and center zero (bit 1)
// distinct.  Every one of the 19 transitions is checked independently.
inline bool validates(const DFA& d, const Certified& c, string* reason = nullptr) {
    auto reject = [&](const string& text) {
        if (reason) *reason = text;
        return false;
    };
    string detail;
    if (!valid_dfa(d, &detail)) return reject("original: " + detail);
    if (!valid_dfa(c.quotient, &detail)) return reject("quotient: " + detail);
    if (c.projection.size() != d.table.size()) return reject("projection size mismatch");
    if (c.projection[0] != 0) return reject("initial state is not preserved");
    vector<uint8_t> image(c.quotient.table.size());
    for (int q : c.projection) {
        if (q < 0 || size_t(q) >= c.quotient.table.size())
            return reject("projection outside quotient state set");
        image[q] = 1;
    }
    if (find(image.begin(), image.end(), uint8_t(0)) != image.end())
        return reject("unused quotient state");
    for (size_t i = 0; i < d.table.size(); ++i) {
        int q = c.projection[i];
        if (d.masks[i] != c.quotient.masks[q])
            return reject("terminal mask mismatch at original state " + to_string(i));
        for (int x = 0; x < 19; ++x)
            if (c.projection[d.table[i][x]] != c.quotient.table[q][x])
                return reject("transition mismatch at original state " + to_string(i) +
                              ", symbol " + to_string(x));
    }
    return true;
}

inline Certified build(const DFA& d) {
    string error;
    if (!valid_dfa(d, &error)) throw runtime_error("current-mask input: " + error);
    const int n = int(d.table.size());
    vector<int> u(n), v(n);
    int previous = 1;
    Certified result;
    for (;;) {
        // line::operator== in archived automata.hpp compares all 20 integers.
        // hashline supplies only the bucket; collisions never imply equality.
        unordered_map<line, int, hashline> ids;
        ids.reserve(size_t(n) / 2 + 4);
        for (int i = 0; i < n; ++i) {
            line signature;
            signature.sig[19] = d.masks[i];
            for (int x = 0; x < 19; ++x)
                signature.sig[x] = u[d.table[i][x]];
            v[i] = ids.emplace(signature, int(ids.size())).first->second;
        }
        ++result.refinement_rounds;
        u.swap(v);
        int count = int(ids.size());
        if (count == previous) break;
        previous = count;
    }
    result.quotient.masks.resize(previous);
    result.quotient.table.resize(previous);
    for (int i = 0; i < n; ++i) {
        int q = u[i];
        result.quotient.masks[q] = d.masks[i];
        for (int x = 0; x < 19; ++x)
            result.quotient.table[q][x] = u[d.table[i][x]];
    }
    result.projection = move(u);
    if (!validates(d, result, &error))
        throw runtime_error("current-mask certificate rejected: " + error);
    return result;
}

inline bool word_shape(const W& w) {
    if (w.empty() || w.back() < 'A' || w.back() > 'K') return false;
    for (size_t i = 0; i + 1 < w.size(); ++i)
        if (w[i] < 'a' || w[i] > 's') return false;
    return true;
}

inline void replay(const DFA& original, const Counter& c, int look) {
    if (!word_shape(c.in) || !word_shape(c.out) || !valid(c.in) ||
        !original.accept(c.in) || stepword(c.in) != c.out ||
        original.accept(c.out) || eventually(c.in, look) != c.fails)
        throw runtime_error("quotient closure witness failed original-DFA replay");
}

struct Stats {
    size_t source_states = 0;
    size_t quotient_states = 0;
    size_t refinement_rounds = 0;
    size_t visited = 0;
    size_t witnesses = 0;
    bool exhausted = false;
    double quotient_seconds = 0;
    double search_seconds = 0;
};
inline Stats last_check_stats;
inline Stats last_unsafe_stats;
inline uint64_t check_calls = 0;
inline uint64_t unsafe_calls = 0;

inline double seconds(chrono::steady_clock::time_point a,
                      chrono::steady_clock::time_point b) {
    return chrono::duration<double>(b - a).count();
}

inline void trace(const char* operation, uint64_t call, const Stats& s) {
    const char* flag = getenv("P196_QUOTIENT_TRACE");
    if (!flag || !*flag || string(flag) == "0") return;
    cerr << "CURRENT_MASK operation=" << operation << " call=" << call
         << " source=" << s.source_states << " quotient=" << s.quotient_states
         << " rounds=" << s.refinement_rounds << " visited=" << s.visited
         << " witnesses=" << s.witnesses << " exhausted=" << s.exhausted
         << " quotient_seconds=" << setprecision(9) << s.quotient_seconds
         << " search_seconds=" << s.search_seconds << '\n';
}

} // namespace current_mask

inline Result check(const DFA& original, int batch, int look, int cap = 2000000) {
    if (batch <= 0 || look < 0) throw invalid_argument("invalid closure limits");
    auto begin = chrono::steady_clock::now();
    auto certificate = current_mask::build(original);
    auto ready = chrono::steady_clock::now();
    auto result = compact_check(certificate.quotient, batch, look, cap);
    for (const auto& witness : result.cs) current_mask::replay(original, witness, look);
    auto end = chrono::steady_clock::now();
    current_mask::last_check_stats = {
        original.table.size(), certificate.quotient.table.size(),
        certificate.refinement_rounds, result.visited, result.cs.size(),
        result.exhausted, current_mask::seconds(begin, ready),
        current_mask::seconds(ready, end)};
    current_mask::trace("closure", ++current_mask::check_calls, current_mask::last_check_stats);
    return result;
}

inline vector<W> unsafe(const DFA& original, int limit) {
    if (limit <= 0) throw invalid_argument("invalid unsafe-witness limit");
    auto begin = chrono::steady_clock::now();
    auto certificate = current_mask::build(original);
    auto ready = chrono::steady_clock::now();
    auto result = compact_unsafe(certificate.quotient, limit);
    for (const auto& word : result)
        if (!current_mask::word_shape(word) || !valid(word) || !bad(word) ||
            !original.accept(word))
            throw runtime_error("quotient safety witness failed original-DFA replay");
    auto end = chrono::steady_clock::now();
    current_mask::last_unsafe_stats = {
        original.table.size(), certificate.quotient.table.size(),
        certificate.refinement_rounds, 0, result.size(), false,
        current_mask::seconds(begin, ready), current_mask::seconds(ready, end)};
    current_mask::trace("safety", ++current_mask::unsafe_calls, current_mask::last_unsafe_stats);
    return result;
}
