#include "terminals.hpp"

int main(int argc,char** argv) {
    if(argc!=3) return 2;
    DFA table;
    if(!read_table(cin,table)) return 3;
    auto actual=orbit(125);
    int limit=atoi(argv[1]);
    auto result=solve_terminals(table,actual,{},atoi(argv[2]),limit);
    if(result.t>=0) {
        prove(table,result,actual);
        result.dump(cout);
    } else {
        result.dump(cout);
        if(result.t==-1) {
            assert(table.accept("hK") && unsafe(table,1).empty());
            table.dump(cout);
        }
    }
}
