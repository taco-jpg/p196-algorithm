#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using Row=std::array<int,19>;
using Register=std::array<int,4>;
struct Move {int state,event;};
struct ProductState {int base,forward,memory,prefix;};

class PlainStates {
    std::vector<uint64_t> slots=std::vector<uint64_t>(1024);
    size_t count=0;

    size_t find(uint32_t key) const {
        auto mask=slots.size()-1;
        auto i=(uint64_t(key)*0x9e3779b97f4a7c15ULL)>>(64-std::countr_zero(slots.size()));
        while (slots[i] && slots[i]>>32!=key) i=(i+1)&mask;
        return i;
    }

    void grow() {
        auto prior=std::move(slots);
        slots.resize(2*prior.size());
        for (auto item : prior)
            if (item) slots[find(item>>32)]=item;
    }

public:
    int get_or_insert(uint32_t raw,int next) {
        uint32_t key=raw+1;
        size_t i=find(key);
        if (slots[i]) return uint32_t(slots[i])-1;
        if (4*(count+1)>3*slots.size()) {
            grow();
            i=find(key);
        }
        slots[i]=(uint64_t(key)<<32)|uint32_t(next+1);
        ++count;
        return -1;
    }
};

int main(int argc,char** argv) {
    if (argc!=5) return 2;
    std::ifstream base_in(argv[1]), recipe(argv[2]);
    std::ofstream matrix(argv[3],std::ios::binary);
    int cap=std::stoi(argv[4]);
    int count,width,contexts;
    if (!(base_in>>count) || !(recipe>>width>>contexts) || !matrix) return 2;
    assert(count>0 && uint64_t(count)*width<UINT32_MAX && width>0 && contexts>0 && cap>0);
    std::vector<Row> base(count);
    for (auto& row : base) {
        int ignored;
        base_in>>ignored;
        for (int& end : row) base_in>>end;
    }
    std::vector<Register> memory(width);
    for (auto& row : memory)
        for (int& state : row) recipe>>state;
    std::vector<std::unordered_map<int,Move>> automaton(contexts);
    for (auto& row : automaton) {
        int size;
        recipe>>size;
        for (int i=0;i<size;++i) {
            int token,next,event;
            recipe>>token>>next>>event;
            row.emplace(token,Move{next,event});
        }
    }
    int prefixes;
    recipe>>prefixes;
    Row empty;
    empty.fill(-1);
    std::vector<Row> guard{empty};
    for (int i=0;i<prefixes;++i) {
        std::string word;
        recipe>>word;
        int p=0;
        for (auto x : word) {
            int letter=x-'a';
            int next=guard[p][letter];
            if (next<0) {
                next=guard.size();
                guard[p][letter]=next;
                guard.push_back(empty);
            }
            p=next;
        }
    }
    assert(base_in && recipe);
    std::vector<int> exact(guard.size(),-1), trailing(contexts*width,-1);
    PlainStates plain;
    std::vector<ProductState> queue{{0,0,0,0}};
    exact[0]=0;
    for (size_t i=0;i<queue.size();++i) {
        auto current=queue[i];
        const auto& row=automaton[current.forward];
        const auto& prefix=current.prefix<0 ? empty : guard[current.prefix];
        std::array<unsigned char,76> encoded;
        for (int x=0;x<19;++x) {
            auto token=current.base*19+x;
            auto match=row.find(token);
            Move move=match==row.end() ? Move{0,0} : match->second;
            ProductState next{base[current.base][x],move.state,memory[current.memory][move.event],prefix[x]};
            int candidate=queue.size();
            int dst;
            if (next.prefix>=0) {
                auto& slot=exact[next.prefix];
                dst=slot;
                if (slot<0) slot=candidate;
            } else if (next.forward) {
                auto& slot=trailing[next.forward*width+next.memory];
                dst=slot;
                if (slot<0) slot=candidate;
            } else {
                dst=plain.get_or_insert(next.base*width+next.memory,candidate);
            }
            if (dst<0) {
                if (candidate==cap) {
                    std::cout<<"STATE_LIMIT\n";
                    return 0;
                }
                dst=candidate;
                queue.push_back(next);
            }
            for (int byte=0;byte<4;++byte)
                encoded[4*x+byte]=uint32_t(dst)>>(8*byte);
        }
        matrix.write(reinterpret_cast<const char*>(encoded.data()),encoded.size());
    }
    if (!matrix) return 3;
    std::cout<<queue.size()<<'\n';
}
