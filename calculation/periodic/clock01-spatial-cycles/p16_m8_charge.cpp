// Conserved cut-state charge of every primitive self-mirror cycle of the decimal g=(01)^8
// 16-step row map on a cyclic ring of M=LAT_M columns (default 8; -DLAT_M=4 is the control).
//
// Stage 1 is the exact functional graph of agent11_p16_m8_alltime.cpp (it prints the same GRAPH line).
// Stage 2 expands each primitive cycle over its full temporal period P=16k, derives the cut state
// (L_t,H_t,Y_i) of every column from the exact upward/downward carries, checks the exact integer
// column equations of the position automaton, and evaluates
//     Q = sum_t 2^-t (L_t - H_t + [t odd] Y_t)       (mod 9 if 6|P, mod 3 always)
// at every column and at all k time-16 phase starts. The canonical root has Q=0 on every ring.
//
// usage: p16_m8_charge OUTPUT.txt [REPS.txt]
#include <array>
#include <vector>
#include <map>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
using namespace std;
#ifndef LAT_M
#define LAT_M 8
#endif
static constexpr int M=LAT_M,B=10,PER=16;
using Row=array<unsigned char,M>;
struct Axis {int nr, reps[M], partner[M];uint64_t total,offset;};
Axis axes[M];
static uint64_t ipow(int x){uint64_t z=1;while(x--)z*=19;return z;}
// Same row map as the published engine; additionally exposes the carry into each column from below (A)
// and from above (D).
static bool phi(const Row&v,int gam,Row&out,int*Aout=nullptr,int*Dout=nullptr){
 int i0=-1;for(int i=0;i<M;i++)if(v[i]!=9){i0=i;break;}
 if(i0<0)return false;
 int A[M]={},D[M]={},e[M],f[M];A[(i0+1)%M]=v[i0]>=B;
 for(int j=1;j<M;j++){int i=(i0+j)%M;A[(i+1)%M]=(v[i]+A[i])/B;}
 D[(i0+M-1)%M]=v[i0]>=B;
 for(int j=1;j<M;j++){int i=(i0+M-j)%M;D[(i+M-1)%M]=(v[i]+D[i])/B;}
 for(int i=0;i<M;i++){e[i]=(v[i]+A[i])%B;f[i]=(v[i]+D[i])%B;}
 for(int i=0;i<M;i++)out[i]=e[i]+(gam?f[(i+M-1)%M]:f[i]);
 if(Aout)for(int i=0;i<M;i++){Aout[i]=A[i];Dout[i]=D[i];}
 return true;
}
static Row decode(int axis,uint64_t idx){Row r{};Axis&a=axes[axis];for(int j=0;j<a.nr;j++){int val=idx%19;idx/=19;r[a.reps[j]]=r[a.partner[a.reps[j]]]=val;}return r;}
static int64_t canonical(const Row&r){
 for(int a=0;a<M;a++){
  auto&ax=axes[a];bool sym=true;
  for(int j=0;j<M;j++)if(r[j]!=r[ax.partner[j]]){sym=false;break;}
  if(!sym)continue;
  uint64_t idx=0,pow=1;
  for(int j=0;j<ax.nr;j++){idx+=(uint64_t)r[ax.reps[j]]*pow;pow*=19;}
  return (int64_t)(ax.offset+idx);
 }
 return -1;
}
static bool primitive(const Row&r){for(int d=1;d<M;d++){if(M%d)continue;bool eq=true;for(int i=0;i<M;i++)if(r[i]!=r[(i+d)%M]){eq=false;break;}if(eq)return false;}return true;}
static bool symmetric(const Row&r){for(int a=0;a<M;a++){bool s=true;for(int j=0;j<M;j++)if(r[j]!=r[axes[a].partner[j]]){s=false;break;}if(s)return true;}return false;}
static int md(long long x,int m){x%=m;if(x<0)x+=m;return (int)x;}
struct Cyc{int32_t node;int k;};
struct Stat{
 long long cycles=0,starts=0,edge=0,edgeBad=0,colMismatch=0,rowBad=0,startDisagree=0,zero9=0,nonzero9=0;
 long long q9[9]={0},q3[3]={0};
};
int main(int argc,char**argv){
 if(argc<2){fprintf(stderr,"usage: p16_m8_charge OUTPUT.txt [REPS.txt]\n");return 2;}
 uint64_t NN=0;
 for(int a=0;a<M;a++){Axis&ax=axes[a];ax.nr=0;ax.offset=NN;
  for(int i=0;i<M;i++)ax.partner[i]=(a+M-i)%M;
  for(int i=0;i<M;i++)if(i<=ax.partner[i])ax.reps[ax.nr++]=i;
  ax.total=ipow(ax.nr);NN+=ax.total;
 }
 fprintf(stderr,"DOMAIN M=%d nodes=%llu\n",M,(unsigned long long)NN);
 vector<int32_t>next(NN,-1);uint64_t good=0,dead=0,not_symmetric=0,dup=0;
 for(int a=0;a<M;a++){
  Axis&ax=axes[a];
  for(uint64_t idx=0;idx<ax.total;idx++){
   uint64_t id=ax.offset+idx;
   Row start=decode(a,idx),cur=start,nxt;bool valid=true;
   for(int t=0;t<PER;t++)if(!phi(cur,t&1,nxt)){valid=false;break;}else cur=nxt;
   if(!valid){dead++;continue;}
   int64_t target=canonical(cur);
   if(target<0){not_symmetric++;continue;}
   next[id]=(int32_t)target;good++;
   int64_t canstart=canonical(start);if(canstart!=(int64_t)id)dup++;
  }
  fprintf(stderr,"AXIS %d complete good=%llu dead=%llu not_symmetric=%llu\n",a,(unsigned long long)good,(unsigned long long)dead,(unsigned long long)not_symmetric);
 }
 if(not_symmetric){fprintf(stderr,"ERROR domain not closed: %llu images leave symmetry\n",(unsigned long long)not_symmetric);return 5;}
 vector<unsigned char>visit(NN,0);vector<int32_t>pos(NN,-1),path;
 uint64_t cyc=0,primitiveCyc=0,cycStates=0,primitiveCycStates=0;
 map<int,uint64_t>lens,prLens;
 vector<Cyc> prims;
 auto decodeNode=[&](int32_t id)->Row{int a=0;while(a<M&&(uint64_t)id>=axes[a].offset+axes[a].total)a++;return decode(a,(uint64_t)id-axes[a].offset);};
 for(uint64_t id=0;id<NN;id++){
  if(visit[id])continue;
  path.clear();int32_t cur=(int32_t)id;
  while(cur>=0 && visit[cur]==0){visit[cur]=1;pos[cur]=path.size();path.push_back(cur);cur=next[cur];}
  if(cur>=0&&visit[cur]==1&&pos[cur]>=0){
   int sz=(int)path.size()-pos[cur];cyc++;cycStates+=sz;lens[sz]++;
   int s=path[pos[cur]];
   Row r=decodeNode(s);
   if(primitive(r)){primitiveCyc++;primitiveCycStates+=sz;prLens[sz]++;prims.push_back({(int32_t)s,sz});}
  }
  for(int k:path){visit[k]=2;pos[k]=-1;}
 }
 FILE*f=fopen(argv[1],"w");if(!f){perror("output");return 3;}
 fprintf(f,"GRAPH M=%d nodes=%llu live=%llu dead=%llu lost_symmetry=%llu duplicate_axes=%llu cycles=%llu cycle_members=%llu primitive_cycles=%llu primitive_cycle_members=%llu\n",M,(unsigned long long)NN,(unsigned long long)good,(unsigned long long)dead,(unsigned long long)not_symmetric,(unsigned long long)dup,(unsigned long long)cyc,(unsigned long long)cycStates,(unsigned long long)primitiveCyc,(unsigned long long)primitiveCycStates);
 for(auto [length,n]:lens)fprintf(f,"CYCLE_LEN %d count=%llu\n",length,(unsigned long long)n);
 for(auto [length,n]:prLens)fprintf(f,"PRIMITIVE_CYCLE_LEN %d count=%llu\n",length,(unsigned long long)n);

 // ---- stage 2: charges of the primitive cycles ----
 FILE*fr=argc>2?fopen(argv[2],"w"):nullptr;
 if(argc>2&&!fr){perror("reps");return 3;}
 map<int,Stat> stats;
 for(auto&cy:prims){
  int k=cy.k,P=PER*k;bool d9=(P%6==0);
  Stat&st=stats[k];st.cycles++;
  vector<int> lam9(P),lam3(P);
  lam9[0]=1;lam3[0]=1;
  for(int t=1;t<P;t++){lam9[t]=lam9[t-1]*5%9;lam3[t]=lam3[t-1]*2%3;}   // 2^-t mod 9, mod 3
  for(int t=0;t<P;t++){
   if(d9&&lam9[(t+P-1)%P]!=(2*lam9[t])%9){fprintf(stderr,"ERROR mod-9 weights not ring-consistent\n");return 9;}
   if(lam3[(t+P-1)%P]!=(2*lam3[t])%3){fprintf(stderr,"ERROR mod-3 weights not ring-consistent\n");return 9;}
  }
  // root cut: L=0, H=g_t=t&1, Y=1 has charge 0
  {long long r9=0,r3=0;for(int t=0;t<P;t++){int z=-(t&1)+(t&1);r9+=(long long)lam9[t]*z;r3+=lam3[t]*z;}
   if(md(r9,9)||md(r3,3)){fprintf(stderr,"ERROR root charge nonzero\n");return 9;}}
  vector<Row> rows(P+1);
  vector<array<int,M>> Ar(P),Dr(P);
  rows[0]=decodeNode(cy.node);
  for(int t=0;t<P;t++){
   int Aa[M],Dd[M];Row nx;
   if(!phi(rows[t],t&1,nx,Aa,Dd)){fprintf(stderr,"ERROR dead row inside a cycle\n");return 6;}
   for(int i=0;i<M;i++){Ar[t][i]=Aa[i];Dr[t][i]=Dd[i];}
   rows[t+1]=nx;
  }
  if(rows[P]!=rows[0]){fprintf(stderr,"ERROR cycle does not close after %d steps\n",P);return 7;}
  for(int j=1;j<k;j++)if(rows[PER*j]==rows[0]){fprintf(stderr,"ERROR cycle shorter than %d laps\n",k);return 8;}
  for(int t=0;t<P;t++)if(!symmetric(rows[t])||!primitive(rows[t]))st.rowBad++;
  // cut state of column c at time t: L=carry up into c, H=carry down out of c, Y(odd t)=high digit of column c-1
  vector<vector<int>> L(M,vector<int>(P)),H(M,vector<int>(P)),Y(M,vector<int>(P,0));
  for(int c=0;c<M;c++)for(int t=0;t<P;t++){
   int cm=(c+M-1)%M;
   L[c][t]=Ar[t][c];
   H[c][t]=(rows[t][c]+Dr[t][c])/B;
   if(t&1)Y[c][t]=(rows[t][cm]+Dr[t][cm])%B;
  }
  // exact integer column equations between column c and c+1
  for(int c=0;c<M;c++){
   int c2=(c+1)%M;
   for(int t=0;t<P;t++){
    long long x=rows[t][c],xn=rows[t+1][c];
    st.edge++;
    if(!(t&1)){
     long long E=xn-2*x-L[c][t]-H[c2][t]+10*(L[c2][t]+H[c][t]);
     if(E!=0)st.edgeBad++;
    }else{
     long long E1=xn-x-L[c][t]-Y[c][t]+10*L[c2][t];
     long long E2=Y[c2][t]-x-H[c2][t]+10*H[c][t];
     if(E1!=0||E2!=0)st.edgeBad++;
    }
   }
  }
  auto Z=[&](int c,int t){return L[c][t]-H[c][t]+((t&1)?Y[c][t]:0);};
  int q9first=-1,q3first=-1;
  for(int j=0;j<k;j++){
   int s=PER*j;
   int qc9[M],qc3[M];
   for(int c=0;c<M;c++){
    long long a9=0,a3=0;
    for(int t=0;t<P;t++){
     int tp=((t-s)%P+P)%P;long long z=Z(c,t);
     if(d9)a9+=(long long)lam9[tp]*z;
     a3+=(long long)lam3[tp]*z;
    }
    qc9[c]=d9?md(a9,9):-1;qc3[c]=md(a3,3);
   }
   bool same=true;for(int c=1;c<M;c++)if(qc9[c]!=qc9[0]||qc3[c]!=qc3[0])same=false;
   if(!same)st.colMismatch++;
   st.starts++;
   if(d9)st.q9[qc9[0]]++;
   st.q3[qc3[0]]++;
   if(j==0){q9first=qc9[0];q3first=qc3[0];}
   else{
    if(d9&&((qc9[0]==0)!=(q9first==0)))st.startDisagree++;
    if((qc3[0]==0)!=(q3first==0))st.startDisagree++;
   }
  }
  if(d9){if(q9first==0)st.zero9++;else st.nonzero9++;}
  if(fr){
   fprintf(fr,"k=%d row=",k);
   for(int i=0;i<M;i++)fprintf(fr,"%s%d",i?",":"",(int)rows[0][i]);
   if(d9)fprintf(fr," q9=%d",q9first);else fprintf(fr," q9=-");
   fprintf(fr," q3=%d\n",q3first);
  }
 }
 if(fr)fclose(fr);
 long long totNon9=0,tot9=0,undef9=0,nonz3=0,eb=0,cm=0,rb=0,sd=0;
 for(auto&kv:stats){
  int k=kv.first;Stat&st=kv.second;int P=PER*k;bool d9=(P%6==0);
  fprintf(f,"CHARGE M=%d k=%d P=%d cycles=%lld starts=%lld edge_checks=%lld edge_bad=%lld col_mismatch=%lld row_bad=%lld start_disagree=%lld ",
          M,k,P,st.cycles,st.starts,st.edge,st.edgeBad,st.colMismatch,st.rowBad,st.startDisagree);
  if(d9){
   fprintf(f,"q9=[");for(int i=0;i<9;i++)fprintf(f,"%s%lld",i?",":"",st.q9[i]);
   fprintf(f,"] q3=[%lld,%lld,%lld] cycles_q9_zero=%lld cycles_q9_nonzero=%lld\n",st.q3[0],st.q3[1],st.q3[2],st.zero9,st.nonzero9);
   tot9+=st.zero9;totNon9+=st.nonzero9;
  }else{
   fprintf(f,"q9=undefined q3=[%lld,%lld,%lld] cycles_q9_zero=0 cycles_q9_nonzero=0\n",st.q3[0],st.q3[1],st.q3[2]);
   undef9+=st.cycles;
  }
  nonz3+=st.q3[1]+st.q3[2];eb+=st.edgeBad;cm+=st.colMismatch;rb+=st.rowBad;sd+=st.startDisagree;
 }
 fprintf(f,"SUMMARY M=%d primitive_cycles=%llu mod9_nonzero=%lld mod9_zero=%lld mod9_undefined=%lld mod3_nonzero_starts=%lld edge_bad=%lld col_mismatch=%lld row_bad=%lld start_disagree=%lld\n",
         M,(unsigned long long)primitiveCyc,totNon9,tot9,undef9,nonz3,eb,cm,rb,sd);
 fclose(f);
 printf("COMPLETED M=%d nodes=%llu cycles=%llu primitive=%llu mod9_nonzero=%lld\n",M,(unsigned long long)NN,(unsigned long long)cyc,(unsigned long long)primitiveCyc,totNon9);
}
