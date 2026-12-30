struct Node {int i,j,s;};
int partial(Tail&t,const DFA&d,int q,int seed,int cap){
 int n=t.n;
 mt19937 rng(seed);
 auto tr=trans;for(auto&r:tr)shuffle(r.moves.begin(),r.moves.end(),rng);
 vector<Node> v{{0,0,80},{0,0,131}};
 vector<int> slots(size_t(n)*80*q,-1);
 auto find=[&](int i,int j,int s,bool add)->int{
     size_t base=(size_t(i)*80+s)*q;
     for(int a=0;a<q;a++){
        int&u=slots[base+a];
        if(u<0){
           if(!add||(int)v.size()>=cap)return -1;
           u=v.size();v.push_back({i,j,s});return u;
        }
        if(v[u].j==j)return u;
     }
     return -1;
 };
 for(size_t a=0;a<v.size()&&(int)v.size()<cap;a++){
    auto [i,j,s]=v[a];
    for(auto [x,r,y]:tr[s].moves)find(d.table[i][x],d.table[j][y],r,true);
 }
 Peel sub(v.size(),{0,1},[&](int a,auto emit){
    auto [i,j,s]=v[a];
    for(auto [x,r,y]:tr[s].moves){
        int u=find(d.table[i][x],d.table[j][y],r,false);
        if(u!=-1)emit(u);
    }
 });
 bool change=true;t.considered+=sub.live.size();
 while(change){
    t.rounds++;change=false;
    for(int id:sub.live){
       auto [i,j,s]=v[id];
       if(t.blocked[i]==2047)continue;
       int before=t.blocked[i];
       for(auto [z,x,y]:tr[s].ends){
          int dst=x<0?j:d.table[j][x];
          if(t.blocked[dst]>>y&1)t.blocked[i]|=1<<z;
       }
       if(t.blocked[i]!=before)change=true;
    }
 }
 return t.count();
}
