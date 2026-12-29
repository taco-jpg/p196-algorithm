#include "current_mask.hpp"
#include "terminals.hpp"

namespace {
void require(bool condition, const string& reason) {
    if (!condition) throw runtime_error("differential test: " + reason);
}

struct Totals {
    size_t cases = 0, closed = 0, refuted = 0, witness_words = 0;
    size_t source_states = 0, quotient_states = 0;
    uint64_t archived_visited = 0, quotient_visited = 0;
    uint64_t closed_archived_visited = 0, closed_quotient_visited = 0;
    uint64_t acceptance_comparisons = 0, malformed_rejections = 0;
    double archived_seconds = 0, quotient_seconds = 0;
};

DFA lifted(mt19937& random, int base_count, int copies, bool disconnected) {
    vector<Row> base(base_count);
    for (int b = 0; b < base_count; ++b)
        for (int x = 0; x < 19; ++x)
            base[b][x] = disconnected ?
                (b < base_count / 2 ? int(random() % (base_count / 2)) :
                 base_count / 2 + int(random() % (base_count - base_count / 2))) :
                int(random() % base_count);
    DFA result;
    result.table.resize(base_count * copies);
    result.masks.resize(base_count * copies);
    for (int b = 0; b < base_count; ++b)
        for (int c = 0; c < copies; ++c)
            for (int x = 0; x < 19; ++x)
                result.table[b * copies + c][x] = base[b][x] * copies + random() % copies;
    return result;
}

void compare_case(const DFA& d, mt19937& random, Totals& total, int batch) {
    auto certificate = current_mask::build(d);
    require(current_mask::validates(d, certificate), "fresh certificate invalid");
    auto prior = minimize(d);
    require(prior.table == certificate.quotient.table && prior.masks == certificate.quotient.masks,
            "quotient differs from archived exact minimization");
    for (int sample = 0; sample < 32; ++sample) {
        W prefix;
        for (int k = random() % 9; k > 0; --k) prefix += char('a' + random() % 19);
        for (int z = 0; z < 11; ++z) {
            W word = prefix + char('A' + z);
            require(certificate.projection[d.run(word)] == certificate.quotient.run(word),
                    "finite-word run projection mismatch");
            require(d.accept(word) == certificate.quotient.accept(word),
                    "finite-word acceptance mismatch");
            ++total.acceptance_comparisons;
        }
    }
    const uint64_t full_bound = uint64_t(d.table.size()) * d.table.size() * 160 + 256;
    require(full_bound >= 1000 && full_bound < (1u << 26), "test bound outside compact range");
    auto begin = chrono::steady_clock::now();
    const auto archived = archived_check(d, batch, 9, int(full_bound));
    auto between = chrono::steady_clock::now();
    const auto quotient = check(d, batch, 9, int(full_bound));
    auto end = chrono::steady_clock::now();
    total.archived_seconds += current_mask::seconds(begin, between);
    total.quotient_seconds += current_mask::seconds(between, end);
    require(archived.cs.empty() == quotient.cs.empty(), "closure existence differs");
    if (archived.cs.empty()) {
        require(archived.exhausted && quotient.exhausted, "full bound did not exhaust");
        require(quotient.visited <= archived.visited, "quotient increased complete product");
        ++total.closed;
        total.closed_archived_visited += archived.visited;
        total.closed_quotient_visited += quotient.visited;
    } else {
        ++total.refuted;
        for (const auto& c : quotient.cs) {
            current_mask::replay(d, c, 9);
            ++total.witness_words;
        }
    }
    total.archived_visited += archived.visited;
    total.quotient_visited += quotient.visited;
    total.source_states += d.table.size();
    total.quotient_states += certificate.quotient.table.size();
    ++total.cases;
    for (int limit : {1, 7}) {
        const auto old_unsafe = archived_unsafe(d, limit);
        const auto new_unsafe = unsafe(d, limit);
        require(old_unsafe.empty() == new_unsafe.empty(), "unsafe existence differs");
        for (const auto& word : new_unsafe)
            require(valid(word) && bad(word) && d.accept(word), "unsafe original replay failed");
    }
}

void malformed(Totals& total) {
    DFA d;
    d.table.resize(4);
    d.masks = {1, 2, 1024, 3};
    for (int q = 0; q < 4; ++q)
        for (int x = 0; x < 19; ++x) d.table[q][x] = (q + x + 1) % 4;
    auto good = current_mask::build(d);
    require(good.quotient.table.size() == 4, "terminal slots merged incorrectly");
    require(d.accept("A") && !d.accept("B"), "no-center versus center-zero test invalid");
    auto reject = [&](const DFA& source, const current_mask::Certified& bad_certificate) {
        require(!current_mask::validates(source, bad_certificate), "malformed certificate accepted");
        ++total.malformed_rejections;
    };
    auto c = good;
    c.projection[0] = 1; reject(d, c);
    c = good; c.projection.pop_back(); reject(d, c);
    c = good; c.projection.back() = -1; reject(d, c);
    c = good; c.projection.back() = 4; reject(d, c);
    c = good; c.quotient.table.clear(); c.quotient.masks.clear(); reject(d, c);
    c = good; c.quotient.masks.pop_back(); reject(d, c);
    c = good; c.quotient.masks[0] = 2048; reject(d, c);
    c = good; c.quotient.masks[0] = -1; reject(d, c);
    c = good; c.quotient.table.push_back(c.quotient.table[0]);
    c.quotient.masks.push_back(c.quotient.masks[0]); reject(d, c);
    for (int z = 0; z < 11; ++z) {
        c = good; c.quotient.masks[2] ^= 1 << z; reject(d, c);
    }
    for (int x = 0; x < 19; ++x) {
        c = good; c.quotient.table[2][x] = (c.quotient.table[2][x] + 1) % 4;
        reject(d, c);
    }
    c = good; c.quotient.table[0][0] = 4; reject(d, c);
    auto source = d; source.masks[0] = 2048; reject(source, good);
    source = d; source.masks.pop_back(); reject(source, good);
    source = d; source.table[0][18] = -1; reject(source, good);
    source = d; source.masks[0] ^= 1; reject(source, good);
    // A correct quotient for an earlier mask assignment must be rejected.
    source = d; source.masks[0] = 2; source.masks[1] = 1; reject(source, good);
}
} // namespace

int main(int argc, char** argv) {
    try {
        uint32_t seed = argc > 1 ? stoul(argv[1]) : 196;
        mt19937 random(seed);
        Totals total;
        malformed(total);
        for (int topology = 0; topology < 6; ++topology) {
            int base_count = 4 + random() % 8;
            int copies = 2 + random() % 4;
            auto d = lifted(random, base_count, copies, topology % 2);
            // Same transitions, changing terminal masks. Uniform, copied,
            // split-copy, and all eleven isolated terminal-bit patterns occur.
            for (int round = 0; round < 17; ++round) {
                vector<int> shared(base_count);
                for (int& m : shared) m = random() % 2048;
                for (int b = 0; b < base_count; ++b)
                    for (int k = 0; k < copies; ++k) {
                        int mask;
                        if (round == 0 || round == 16) mask = 0;
                        else if (round == 1) mask = 2047;
                        else if (round == 2) mask = shared[b];
                        else if (round == 3) mask = random() % 2048;
                        else if (round >= 4 && round <= 14)
                            mask = (b % 2 == 0 ? 1 << (round - 4) : 0);
                        else mask = b < base_count / 2 ? 2047 : 0;
                        d.masks[b * copies + k] = mask;
                    }
                compare_case(d, random, total, round % 3 == 0 ? 7 : 1);
            }
        }
        require(total.closed > 0 && total.refuted > 0, "missing closure outcome coverage");
        require(total.closed_quotient_visited < total.closed_archived_visited,
                "no complete-search reduction measured");
        cout << "{\"seed\":" << seed << ",\"cases\":" << total.cases
             << ",\"closed\":" << total.closed << ",\"refuted\":" << total.refuted
             << ",\"witness_words\":" << total.witness_words
             << ",\"acceptance_comparisons\":" << total.acceptance_comparisons
             << ",\"malformed_rejections\":" << total.malformed_rejections
             << ",\"source_states_sum\":" << total.source_states
             << ",\"quotient_states_sum\":" << total.quotient_states
             << ",\"archived_visited\":" << total.archived_visited
             << ",\"quotient_visited\":" << total.quotient_visited
             << ",\"closed_archived_visited\":" << total.closed_archived_visited
             << ",\"closed_quotient_visited\":" << total.closed_quotient_visited
             << ",\"archived_seconds\":" << setprecision(9) << total.archived_seconds
             << ",\"quotient_seconds\":" << total.quotient_seconds << "}\n";
    } catch (const exception& error) {
        cerr << error.what() << '\n';
        return 1;
    }
}
