// Exact operational port of the frozen JS GAC/DFS engine.
// Existing ordinary tables plus the separately verified complete-row filter; original DFS policy retained.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include <utility>
#include "../even_path.hpp"
#include "path_mapping.hpp"

using U128 = unsigned __int128;
using U32 = std::uint32_t;
using U64 = std::uint64_t;

static void require(bool b, const char *s) { if (!b) throw std::runtime_error(s); }
static unsigned count(U32 x) { return static_cast<unsigned>(__builtin_popcount(x)); }
static std::vector<U32> values(U32 d) {
    std::vector<U32> r;
    for (U32 x=0; x<19; ++x) if (d & (U32(1)<<x)) r.push_back(x);
    return r;
}
static std::string decimal(U128 n) {
    if (!n) return "0";
    std::string s;
    while (n) { s.push_back(char('0'+n%10)); n/=10; }
    std::reverse(s.begin(),s.end()); return s;
}
static void quote(std::ostream &o, const std::string &s) {
    o << '"';
    for (unsigned char c : s) {
        if (c=='"' || c=='\\') o << '\\' << c;
        else if (c=='\n') o << "\\n";
        else if (c=='\r') o << "\\r";
        else if (c=='\t') o << "\\t";
        else { require(c>=32,"Unsupported control in frozen text"); o << c; }
    }
    o << '"';
}
static void bigjson(std::ostream &o,U128 n) { o << "{\"$bigint\":\"" << decimal(n) << "\"}"; }
static void vecjson(std::ostream &o,const std::vector<U32>& v) {
    o << '['; for (std::size_t i=0;i<v.size();++i) {if(i)o<<',';o<<v[i];} o << ']';
}

struct Reader {
    std::ifstream f;
    explicit Reader(const char *p):f(p,std::ios::binary) {require(bool(f),"Cannot open binary input");}
    U64 integer(unsigned n) {
        U64 r=0; for(unsigned i=0;i<n;++i) {int c=f.get();require(c!=EOF,"Truncated binary input");r|=U64(static_cast<unsigned char>(c))<<(8*i);}return r;
    }
    U32 u32(){return static_cast<U32>(integer(4));}
    U64 u64(){return integer(8);}
    U128 u128(){U128 lo=u64(),hi=u64();return lo|(hi<<64);}
    std::string str(){U32 n=u32();require(n<1048576,"Oversized string");std::string s(n,'\0');f.read(s.data(),n);require(bool(f),"Truncated string");return s;}
    std::vector<U32> vec(){U32 n=u32();require(n<1000000,"Oversized vector");std::vector<U32> v(n);for(auto &x:v)x=u32();return v;}
    std::string hash(){static const char *h="0123456789abcdef";std::string s;for(int i=0;i<32;++i){int c=f.get();require(c!=EOF,"Truncated hash");s+=h[(c>>4)&15];s+=h[c&15];}return s;}
};
struct Relation {std::string name; U32 arity, rows; U128 full; std::vector<std::array<U128,19>> masks;};
struct Constraint {U32 rid,phase;std::vector<U32> vars;std::string kind;};
struct Trail {bool alive;U32 index;U128 old;};
struct Branch {U32 v,j;std::vector<U32> options;U32 next;U64 mark;};
struct Failure {bool present=false;U32 ci=0,phase=0;std::string kind;std::vector<U32> vars,domains;};
struct Engine {
    std::array<std::string,4> binding;
    U32 width,rotation,seed,nv,nc,nr;
    std::vector<Relation> rels;
    std::vector<Constraint> cons;
    std::vector<std::vector<U32>> adj,q,candidate;
    std::vector<U32> dom;
    std::vector<U128> alive;
    std::vector<Trail> trail;
    std::array<U64,4> stats{}; // visits, reductions, decisions, conflicts
    std::vector<Branch> stack;
    bool descend,hasCandidate=false;
    U32 status;
    U64 elapsed;
    U64 excludedSkips=0;
    Failure failure;
    std::unordered_map<U64,U128> cache;

    explicit Engine(const char *path) {
        Reader r(path);std::string magic(8,'\0');r.f.read(magic.data(),8);
        require(magic=="L13GAC01" && r.u32()==1,"Binary format mismatch");
        for(auto &h:binding)h=r.hash();
        width=r.u32();rotation=r.u32();seed=r.u32();nv=r.u32();nc=r.u32();nr=r.u32();
        require(width==13&&rotation==0&&seed==53,"Wrong owned search lane");
        require(nv<1000000&&nc<1000000&&nr<10000,"Oversized frozen model");
        rels.resize(nr);
        for(auto &rel:rels){rel.name=r.str();rel.arity=r.u32();rel.rows=r.u32();rel.full=r.u128();
            require(rel.arity>0&&rel.arity<=8&&rel.rows>0&&rel.rows<=128,"Relation shape");
            rel.masks.resize(rel.arity);for(auto &row:rel.masks)for(auto &x:row)x=r.u128();}
        cons.resize(nc);
        for(auto &c:cons){c.rid=r.u32();c.vars=r.vec();c.phase=r.u32();c.kind=r.str();
            require(c.rid<nr&&c.vars.size()==rels[c.rid].arity&&c.phase<228,"Constraint shape");
            for(U32 v:c.vars)require(v<nv,"Variable index");}
        adj.resize(nv);for(auto &a:adj){a=r.vec();for(U32 ci:a)require(ci<nc,"Adjacency index");}
        U32 nq=r.u32();require(nq==228,"Physical phase count");q.resize(nq);
        for(auto &row:q){row=r.vec();require(row.size()==width,"Cap width");for(U32 v:row)require(v<nv,"Cap variable index");}
        dom.resize(nv);for(auto &d:dom){d=r.u32();require(d>0&&d<(U32(1)<<19),"Domain mask");}
        alive.resize(nc);for(auto &a:alive)a=r.u128();
        U64 nt=r.u64();require(nt<10000000,"Oversized trail");trail.reserve(static_cast<std::size_t>(nt)+100000);
        for(U64 i=0;i<nt;++i){U32 a=r.u32(),idx=r.u32();U128 old=r.u128();require(a<=1&&idx<(a?nc:nv),"Trail entry");trail.push_back({bool(a),idx,old});}
        for(auto &s:stats)s=r.u64();
        U32 ns=r.u32();require(ns<=width,"Stack depth");stack.reserve(width);
        for(U32 i=0;i<ns;++i){Branch b;b.v=r.u32();b.j=r.u32();b.options=r.vec();b.next=r.u32();b.mark=r.u64();
            require(b.j<width&&b.v==q[seed][b.j]&&b.next<=b.options.size()&&b.mark<=trail.size(),"Branch cursor");stack.push_back(std::move(b));}
        descend=bool(r.u32());status=r.u32();require(status<=2,"Status");
        failure.present=bool(r.u32());if(failure.present){failure.ci=r.u32();failure.phase=r.u32();failure.kind=r.str();failure.vars=r.vec();failure.domains=r.vec();}
        elapsed=r.u64();hasCandidate=bool(r.u32());if(hasCandidate){U32 n=r.u32();require(n==228,"Candidate phases");candidate.resize(n);for(auto &row:candidate)row=r.vec();}
        require(r.f.peek()==EOF,"Trailing binary bytes");cache.reserve(32768);initializePaths();
    }

    U128 supportUnion(U32 rid,U32 k,U32 d) {
        U64 key=(U64(rid)<<32)|(U64(k)<<24)|d;
        auto it=cache.find(key);if(it!=cache.end())return it->second;
        U128 m=0;U32 remaining=d;
        while(remaining){unsigned v=static_cast<unsigned>(__builtin_ctz(remaining));m|=rels[rid].masks[k][v];remaining&=remaining-1;}
        // Cache eviction changes no propagation order or mathematical state.
        if(cache.size()>=524288)cache.clear();
        cache.emplace(key,m);return m;
    }

#include "path_methods.inc"

    void undo(U64 mark){require(mark<=trail.size(),"Undo mark");while(trail.size()>mark){const auto e=trail.back();trail.pop_back();if(e.alive)alive[e.index]=e.old;else dom[e.index]=static_cast<U32>(e.old);}}

    U64 advance(U64 milliseconds,U64 maxDecisions){
        if(status!=0)return 0;
        const auto start=std::chrono::steady_clock::now();const U64 base=stats[2];
        auto ms=[&](){return static_cast<U64>(std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-start).count());};
        while(ms()<milliseconds && stats[2]-base<maxDecisions){
            if(descend){U32 bestv=0,bestj=0,bestsize=0;bool found=false;
                for(U32 j=0;j<width;++j){U32 v=q[seed][j],size=count(dom[v]);
                    if(size>1&&(!found||size<bestsize||(size==bestsize&&j<bestj))){bestv=v;bestj=j;bestsize=size;found=true;}}
                if(!found){candidate.clear();for(const auto &row:q){std::vector<U32> out;for(U32 v:row){require(count(dom[v])==1,"nondeterministic residual");out.push_back(static_cast<U32>(__builtin_ctz(dom[v])));}candidate.push_back(std::move(out));}
                    // The wrapper MUST call the frozen JS actual-edge validator.
                    hasCandidate=true;status=1;break;}
                stack.push_back({bestv,bestj,values(dom[bestv]),0,static_cast<U64>(trail.size())});descend=false;
            }
            if(stack.empty()){status=2;break;}
            Branch &f=stack.back();undo(f.mark);
            if(f.next==f.options.size()){stack.pop_back();continue;}
            U32 x=f.options[f.next++];if((dom[f.v]&(U32(1)<<x))==0){++excludedSkips;descend=false;continue;}trail.push_back({false,f.v,dom[f.v]});dom[f.v]=U32(1)<<x;++stats[2];
            descend=propagate(adj[f.v]);
        }
        U64 spent=ms();elapsed+=spent;return spent;
    }

    void write(const std::string &path){
        const std::string tmp=path+".tmp";std::ofstream o(tmp,std::ios::binary|std::ios::trunc);require(bool(o),"Cannot open native output");
        static const char *bn[]={"source_sha256","input_sha256","state_sha256","static_model_sha256"};
        o<<"{\"binding\":{";for(unsigned i=0;i<4;++i){if(i)o<<',';quote(o,bn[i]);o<<':';quote(o,binding[i]);}o<<"},\"dynamic\":{";
        o<<"\"dom\":";vecjson(o,dom);o<<",\"alive\":[";for(std::size_t i=0;i<alive.size();++i){if(i)o<<',';bigjson(o,alive[i]);}o<<']';
        o<<",\"trail\":[";for(std::size_t i=0;i<trail.size();++i){if(i)o<<',';const auto &t=trail[i];o<<"[\""<<(t.alive?'a':'d')<<"\","<<t.index<<',';if(t.alive)bigjson(o,t.old);else o<<static_cast<U32>(t.old);o<<']';}o<<']';
        static const char *sn[]={"visits","reductions","decisions","conflicts"};o<<",\"stats\":{";for(unsigned i=0;i<4;++i){if(i)o<<',';quote(o,sn[i]);o<<':'<<stats[i];}o<<'}';
        o<<",\"stack\":[";for(std::size_t i=0;i<stack.size();++i){if(i)o<<',';const auto &f=stack[i];o<<"{\"v\":"<<f.v<<",\"j\":"<<f.j<<",\"options\":";vecjson(o,f.options);o<<",\"next\":"<<f.next<<",\"mark\":"<<f.mark<<'}';}o<<']';
        o<<",\"descend\":"<<(descend?"true":"false")<<",\"status\":";quote(o,status==0?"UNKNOWN":status==1?"CANDIDATE":"EXHAUSTED_COMPUTATIONAL_ONLY");
        o<<",\"failure\":";if(!failure.present)o<<"null";else{o<<"{\"constraint\":"<<failure.ci<<",\"phase\":"<<failure.phase<<",\"kind\":";quote(o,failure.kind);o<<",\"variables\":";vecjson(o,failure.vars);o<<",\"domains\":";vecjson(o,failure.domains);o<<'}';}
        o<<",\"elapsedMs\":"<<elapsed;if(hasCandidate){o<<",\"candidate\":[";for(std::size_t i=0;i<candidate.size();++i){if(i)o<<',';vecjson(o,candidate[i]);}o<<']';}o<<"}}\n";
        o.flush();require(bool(o),"Native output write failure");o.close();require(bool(o),"Native output close failure");require(std::rename(tmp.c_str(),path.c_str())==0,"Native output rename failure");
    }
};

int main(int argc,char **argv){try{
    require(argc==5 || argc==6,"Usage: engine INPUT.bin OUTPUT.dynamic.json MAX_DECISIONS MILLISECONDS [propagate_all|propagate_undo]");
    Engine e(argv[1]);const U64 before=e.stats[2];U64 spent=0;bool okay=true;
    if(argc==6){
        const std::string mode=argv[5];require(mode=="propagate_all" || mode=="propagate_undo","Unknown no-search control mode");
        require(std::stoull(argv[3])==0,"Propagation controls cannot request DFS attempts");
        const U64 mark=e.trail.size();std::vector<U32> initial;
        for(U32 ci=0;ci<e.nc;++ci)initial.push_back(ci);
        okay=e.propagate(initial);if(mode=="propagate_undo")e.undo(mark);
    }else spent=e.advance(std::stoull(argv[4]),std::stoull(argv[3]));
    e.write(argv[2]);
    std::cout<<"{\"decision_delta\":"<<e.stats[2]-before<<",\"decisions\":"<<e.stats[2]<<",\"milliseconds\":"<<spent<<",\"status\":";
    quote(std::cout,e.status==0?"UNKNOWN":e.status==1?"CANDIDATE":"EXHAUSTED_COMPUTATIONAL_ONLY");
    std::cout<<",\"propagation_ok\":"<<(okay?"true":"false")<<",\"no_search_control\":"<<(argc==6?"true":"false")<<"}\n";
    return 0;
}catch(const std::exception &e){std::cerr<<e.what()<<'\n';return 1;}}
