#include "current_mask.hpp"
#include "terminals.hpp"

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    try {
        std::ifstream input(argv[1]);
        DFA original;
        if (!input || !read_table(input, original))
            throw std::runtime_error("missing input DFA");
        std::string trailing;
        if (input >> trailing) throw std::runtime_error("trailing input");
        const auto certificate = current_mask::build(original);
        std::string reason;
        if (!current_mask::validates(original, certificate, &reason))
            throw std::runtime_error(reason);
        std::ofstream quotient(argv[2]), projection(argv[3]);
        if (!quotient || !projection) throw std::runtime_error("output open failed");
        certificate.quotient.dump(quotient);
        projection << certificate.projection.size() << '\n';
        for (auto state : certificate.projection) projection << state << '\n';
        if (!quotient || !projection) throw std::runtime_error("output failed");
        std::cout << "EXPORTED source=" << original.table.size()
                  << " quotient=" << certificate.quotient.table.size()
                  << " refinement_rounds=" << certificate.refinement_rounds << '\n';
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
