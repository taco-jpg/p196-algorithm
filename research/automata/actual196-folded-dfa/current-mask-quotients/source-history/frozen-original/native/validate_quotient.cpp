// Standalone verifier: reads an externally supplied quotient and projection.
// It never invokes the partition producer or trusts a hash for equivalence.
#include "current_mask.hpp"
#include "terminals.hpp"

int main(int argc, char** argv) {
    if (argc != 4) {
        cerr << "usage: validate_quotient ORIGINAL.dfa QUOTIENT.dfa PROJECTION.txt\n";
        return 2;
    }
    try {
        ifstream source_file(argv[1]), quotient_file(argv[2]), projection_file(argv[3]);
        if (!source_file || !quotient_file || !projection_file)
            throw runtime_error("cannot open certificate inputs");
        DFA original;
        current_mask::Certified certificate;
        if (!read_table(source_file, original) ||
            !read_table(quotient_file, certificate.quotient))
            throw runtime_error("missing automaton");
        size_t count;
        if (!(projection_file >> count) || count != original.table.size())
            throw runtime_error("projection length mismatch");
        certificate.projection.resize(count);
        for (int& q : certificate.projection)
            if (!(projection_file >> q)) throw runtime_error("short projection");
        string trailing;
        if (source_file >> trailing || quotient_file >> trailing || projection_file >> trailing)
            throw runtime_error("unexpected trailing input");
        string reason;
        if (!current_mask::validates(original, certificate, &reason)) {
            cerr << "REJECTED " << reason << '\n';
            return 1;
        }
        cout << "ACCEPTED source=" << original.table.size()
             << " quotient=" << certificate.quotient.table.size()
             << " transitions=" << 19 * original.table.size()
             << " terminal_slots=" << 11 * original.table.size()
             << " start=0\n";
        return 0;
    } catch (const exception& error) {
        cerr << "REJECTED " << error.what() << '\n';
        return 1;
    }
}
