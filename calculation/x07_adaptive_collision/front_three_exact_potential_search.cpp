// Exact integer difference constraints for the retained three-cell graph.
// This search is computational evidence; it does not replace a Lean check.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

constexpr int N = 18 * 19 * 19 * 19;
constexpr int M = 4 * N;
struct Edge { int source, target, next; unsigned char g, er, d, u; };
int enc(int a, int p, int f, int t) { return (((a-1)*19+p)*19+f)*19+t; }
void dec(int n, int &a, int &p, int &f, int &t) {
  a=n/6859+1; p=n/361%19; f=n/19%19; t=n%19;
}
void triple(int g,int p,int f,int t,int u,int &pp,int &ff,int &tt) {
  int e=(t+u)/10, c=(f+e)/10, b=(p+c)/10;
  int rf=p/10, rt=(f+rf)/10;
  if(g==0 && b==1) {pp=1; ff=(p+c)%10+p%10; tt=(f+e)%10+(f+rf)%10;}
  else if(g==0) {pp=(p+c)%10+p%10; ff=(f+e)%10+(f+rf)%10; tt=(t+u)%10+(t+rt)%10;}
  else {pp=p%10+b; ff=(p+c)%10+(f+rf)%10; tt=(f+e)%10+(t+rt)%10;}
}

int main(int argc,char **argv) {
  if(argc!=6) { std::cerr<<"weight allowance seconds max_updates table_path\n";return 2; }
  const int64_t w=std::stoll(argv[1]), A=std::stoll(argv[2]);
  const double seconds=std::stod(argv[3]);
  const uint64_t max_updates=std::stoull(argv[4]);
  if(w<=0 || A<=0 || seconds<=0) return 2;
  auto start=std::chrono::steady_clock::now();
  auto elapsed=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
  std::vector<Edge> edges; edges.reserve(M);
  std::vector<int> head(N,-1),pred(N,-1);
  std::vector<int64_t> H(N,0),seed(N,0);
  std::vector<unsigned char> pending(N,1);
  std::deque<int> queue;
  int seed_count=0;
  for(int old=0;old<N;old++) {
    int a,p,f,t;dec(old,a,p,f,t);
    bool consume=false;
    for(int d=0;d<2;d++) for(int u=0;u<2;u++) {
      int g=(a+d)/10, aa=g ? a%10+1 : 2*a+d;
      int e=(t+u)/10, b=(p+(f+e)/10)/10;
      int er=2*(1-g)*b+g,pp,ff,tt;
      triple(g,p,f,t,u,pp,ff,tt);
      if(aa<1||aa>18||pp<0||pp>18||ff<0||ff>18||tt<0||tt>18) return 3;
      int target=enc(aa,pp,ff,tt), idx=edges.size();
      edges.push_back({old,target,head[target],(unsigned char)g,(unsigned char)er,
                       (unsigned char)d,(unsigned char)u});
      head[target]=idx;
      if(g==0 && b==1) consume=true;
    }
    if(consume){seed[old]=H[old]=2*w;seed_count++;}
    queue.push_back(old);
  }
  std::vector<int> cycle;
  int64_t cycle_growth=0,cycle_erosion=0,cycle_cost=0;
  uint64_t updates=0,pops=0,scans=0,cycle_checks=0;
  // Every stored predecessor points along an original forward edge.
  // A witness is accepted only after its exact signed cycle cost is positive.
  auto find_cycle=[&]()->bool {
    cycle_checks++;
    std::vector<unsigned char> color(N,0);
    std::vector<int> path;
    for(int s=0;s<N;s++) {
      if(color[s]) continue;
      int x=s;path.clear();
      while(x>=0 && !color[x]) {
        color[x]=1;path.push_back(x);
        x=pred[x]<0 ? -1 : edges[pred[x]].target;
      }
      if(x>=0 && color[x]==1) {
        std::vector<int> candidate;
        int y=x;int64_t gsum=0,esum=0;
        do {
          int ei=pred[y];
          if(ei<0){std::cerr<<"broken predecessor cycle\n";std::exit(3);}
          candidate.push_back(ei);gsum+=edges[ei].g;esum+=edges[ei].er;
          y=edges[ei].target;
        } while(y!=x);
        int64_t cost=w*esum-A*gsum;
        if(cost>0){cycle=candidate;cycle_growth=gsum;cycle_erosion=esum;cycle_cost=cost;return true;}
      }
      for(int y:path) color[y]=2;
    }
    return false;
  };
  std::string status="FEASIBLE";
  uint64_t next_cycle_check=100000;
  while(!queue.empty()) {
    int v=queue.front();queue.pop_front();pending[v]=0;pops++;
    for(int ei=head[v];ei>=0;ei=edges[ei].next) {
      const auto &e=edges[ei];scans++;
      int64_t bound=H[v]+w*e.er-A*e.g;
      if(H[e.source]<bound) {
        H[e.source]=bound;pred[e.source]=ei;updates++;
        if(!pending[e.source]) {queue.push_back(e.source);pending[e.source]=1;}
      }
    }
    if(updates>=next_cycle_check) {
      if(find_cycle()){status="POSITIVE_CYCLE";break;}
      next_cycle_check=updates+100000;
    }
    if((pops & 16383)==0) {
      if(elapsed()>=seconds){status="INCONCLUSIVE_TIME";break;}
      if(updates>=max_updates){status="INCONCLUSIVE_UPDATES";break;}
    }
  }
  if(status!="FEASIBLE" && status!="POSITIVE_CYCLE" && find_cycle()) status="POSITIVE_CYCLE";
  int64_t max_violation=0;uint64_t violated_edges=0;
  for(const auto &e:edges) {
    int64_t violation=w*e.er+H[e.target]-H[e.source]-A*e.g;
    if(violation>0){violated_edges++;max_violation=std::max(max_violation,violation);}
  }
  bool seed_ok=true;for(int i=0;i<N;i++) if(H[i]<seed[i]||H[i]<0)seed_ok=false;
  if(status=="FEASIBLE" && (violated_edges||!seed_ok)){std::cerr<<"certificate verification failed\n";return 3;}
  // Little-endian unsigned 64-bit entries in enc(a,p,f,t) order.
  std::ofstream file(argv[5],std::ios::binary);
  for(int64_t h:H) for(int j=0;j<8;j++) file.put((char)(((uint64_t)h>>(8*j))&255));
  file.close();if(!file){std::cerr<<"table write failed\n";return 4;}
  std::cout<<"{\"status\":\""<<status<<"\",\"weight\":"<<w<<",\"allowance\":"<<A
    <<",\"states\":"<<N<<",\"edges\":"<<edges.size()<<",\"seed_count\":"<<seed_count
    <<",\"seed_ok\":"<<(seed_ok?"true":"false")<<",\"updates\":"<<updates
    <<",\"pops\":"<<pops<<",\"edge_scans\":"<<scans<<",\"cycle_checks\":"<<cycle_checks
    <<",\"seconds\":"<<elapsed()<<",\"minimum_H\":"<<*std::min_element(H.begin(),H.end())
    <<",\"maximum_H\":"<<*std::max_element(H.begin(),H.end())
    <<",\"violated_edges\":"<<violated_edges<<",\"maximum_violation\":"<<max_violation
    <<",\"cycle_growth\":"<<cycle_growth<<",\"cycle_erosion\":"<<cycle_erosion
    <<",\"cycle_cost\":"<<cycle_cost<<",\"cycle\":[";
  for(size_t k=0;k<cycle.size();k++) {
    const auto &e=edges[cycle[k]];
    int a,p,f,t,aa,pp,ff,tt;dec(e.source,a,p,f,t);dec(e.target,aa,pp,ff,tt);
    if(k)std::cout<<",";
    std::cout<<"{\"source\":["<<a<<","<<p<<","<<f<<","<<t<<"],\"target\":["<<aa<<","<<pp<<","<<ff<<","<<tt
      <<"],\"outer_input\":"<<(int)e.d<<",\"deep_input\":"<<(int)e.u
      <<",\"growth\":"<<(int)e.g<<",\"erosion\":"<<(int)e.er<<"}";
  }
  std::cout<<"]}\n";
}
