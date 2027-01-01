#define main previous_main
#include "../strictgf-recurrent-subsets-20270101/p196_scc.cpp"
#undef main
int main(){
 init();Graph G=build(0);
 auto mod=[](int x,int m){return (x%m+m)%m;};
 auto grade=[&](U s){
  int p=get(s,6),r=get(s,7);
  int l=p/20,h=p/10%2,d=p%10,lf=r/20,hf=r/10%2;
  int a=mod(-2*(l-h+d)-lf-hf,11),b=0;
  for(int i=0;i<8;i++){int p=get(s,i);b+=(1<<(7-i))*(-p/20+p/10%2-g[i]*(p%10));}
  assert(b%3==0);return pair<int,int>{a,mod(-b/3,3)};
 };
 long long tuples=0,edges=0;
 vector<pair<int,int>>grades;
 for(auto &S:G.sets){assert(!S.empty());auto v=grade(S[0]);for(U s:S){assert(grade(s)==v);tuples++;}grades.push_back(v);}
 for(int i=0;i<(int)G.sets.size();i++)for(int x=0;x<19;x++){
  int j=G.next[i][x];if(j<0)continue;
  auto [a,m]=grades[i];auto [b,n]=grades[j];
  assert(b==mod(-a-x,11));assert(n==mod(m+x,3));edges++;
 }
 cout<<"subsets "<<G.sets.size()<<" tuples "<<tuples<<" edges "<<edges<<"\n";
}
