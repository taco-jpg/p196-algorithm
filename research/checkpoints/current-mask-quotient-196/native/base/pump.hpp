// Every retained node is reached for arbitrarily long inputs. A prefix with
// a repeated letter in the carry product provides a cycle. Taking any legal
// next step preserves cofinality. Discarding nodes can only reduce exclusions.
struct Pump{
 const DFA&d; int n;
 struct K{int i,j,s;};
 vector<K> bases;
 explicit Pump(const DFA&d):d(d),n(d.table.size()){
   for(int x=1;x<=18;x++){
     int g=x>=10;
     // For 9 use the no-carry path. For 10..18 overflow is forced.
     int i=d.table[0][x];int j=d.table[0][g?x-9:2*x];
     int h=g?(x+1)%10:0;
     int s=g?70+h:0;
     int y=g?2*((x+1)%10):2*x;
     // The first low digit includes zero carry. Check the initial edge.
     bool ok=false;
     for(auto e:trans[g?131:80].moves)if(e.x==x&&e.r==s&&e.y==(g?x-9:2*x))ok=true;
     assert(ok);
     ok=false;for(auto e:trans[s].moves)if(e.x==x&&e.r==s&&e.y==y)ok=true;
     assert(ok);
     unordered_set<uint64_t> t;
     while(t.insert(uint64_t(i)*n+j).second){i=d.table[i][x];j=d.table[j][y];}
     bases.push_back({i,j,s});
   }
 }
 void sample(Tail& t,int quota,int cap,int seed){
    vector<K> q;
    vector<int> slots(size_t(n)*80*quota,-1);
    auto put=[&](int i,int j,int s){
      if((int)q.size()>=cap)return;
      size_t base=(size_t(i)*80+s)*quota;
      for(int l=0;l<quota;l++){
          int &p=slots[base+l];
          if(p==j)return;
          if(p==-1){q.push_back({i,j,s});p=j;break;}
      }
    };
    mt19937 rng(seed);
    auto tr=trans;shuffle(bases.begin(),bases.end(),rng);
    for(auto &a:tr)shuffle(a.moves.begin(),a.moves.end(),rng);
    for(auto b:bases)put(b.i,b.j,b.s);
    for(size_t a=0;a<q.size()&&(int)q.size()<cap;a++){
       auto k=q[a];
       for(auto [x,r,y]:tr[k.s].moves)put(d.table[k.i][x],d.table[k.j][y],r);
    }
    bool change=true;t.considered+=q.size();
    while(change){
       ++t.rounds;change=false;
       for(auto [i,j,s]:q){
          if(t.blocked[i]==2047)continue;
          int before=t.blocked[i];
          for(auto [z,x,y]:tr[s].ends){
             int dst=x<0?j:d.table[j][x];
             if(t.blocked[dst]>>y&1)t.blocked[i]|=1<<z;
          }
          if(t.blocked[i]!=before)change=true;
       }
    }
 }
};
