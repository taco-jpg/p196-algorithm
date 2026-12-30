#include "terminals.hpp"

int main(int argc, char** argv) {
    if (argc!=5) return 2;
    ifstream f(argv[1],ios::binary|ios::ate);
    if (!f) return 3;
    auto bytes=f.tellg();
    if (bytes<=0 || bytes%76) return 3;
    size_t n=bytes/76;
    DFA d;
    d.table.resize(n);
    d.masks.resize(n);
    f.seekg(0);
    for (auto& row : d.table) {
        array<unsigned char,76> raw;
        if (!f.read(reinterpret_cast<char*>(raw.data()),raw.size())) return 3;
        for (size_t c=0;c<19;++c) {
            auto x=4*c;
            uint32_t d1=uint32_t(raw[x])|(uint32_t(raw[x+1])<<8)|
                        (uint32_t(raw[x+2])<<16)|(uint32_t(raw[x+3])<<24);
            if (d1>=n) return 3;
            row[c]=int(d1);
        }
    }
    ifstream extra(argv[2]);
    if (!extra) return 3;
    auto negatives=quickneg(2,38);
    for (W word;extra>>word;) {
        int distance=eventually(word,100);
        if (distance>=0) negatives.emplace_back(word,distance);
    }
    int terms=stoi(argv[3]), cap=stoi(argv[4]);
    assert(1<=terms && terms<=126 && cap>=1000);
    auto actual=orbit(terms-1);
    auto proof=solve_terminals(d,actual,negatives,terms,cap);
    if (proof.t>=0) {
        prove(d,proof,actual);
        cout<<"REFUTED ";
        proof.dump(cout);
    } else if (proof.t==-2) cout<<"INCOMPLETE\n";
    else {
        cout<<"EXACT_COMPLETION\n";
        d.dump(cout);
    }
}
