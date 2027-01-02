// Exact finite catalog language intersections; negative only for listed grammar graph.\n
const seq=(...ls)=>({k:'s',ls}), lit=(xs)=>({k:'l',xs}), star=x=>({k:'r',x}), alt=(...ls)=>({k:'a',ls});
const nine=(min=0,step=1)=>seq(lit(Array(min).fill(9)),star(lit(Array(step).fill(9))));
const block=(x,min=0,step=1)=>seq(lit(Array(min).fill(x)),star(lit(Array(step).fill(x))));
const term=c=>lit([c==null?19:20+c/2]);
const families=[],arcs=[];
function add(name,c,...parts){families.push({name,ast:seq(...parts,term(c))});return name;}
function link(a,b,t=1){arcs.push([a,b,t]);}
function spp(name,c,p,n,s,min=0,step=1){return add(name,c,lit(p),block(n,min,step),lit(s));}
const sing=star(seq(lit([4,9]),nine(),lit([14,9]),nine()));
const doub=star(seq(lit([14,14]),nine(),lit([4,4]),nine()));
add("a14",null,lit([14,9]),nine(),sing,lit([4]));
add("a5",8,lit([5,4]),nine(),doub,lit([14]));
spp("a10odd",18,[10],9,[8],1);
link("a14","a5");link("a5","a10odd");
add("a17",18,lit([17,9]),nine(1),sing,lit([1]));
add("a87even",null,lit([8,7]),nine(1),doub,lit([11,10]));
spp("a1615even",null,[16,15],9,[3,2],1);
spp("a7odd",4,[7,13,5],9,[13,5],0);
link("a17","a87even");link("a87even","a1615even");link("a1615even","a7odd");
// High-tail broad extension: exact local prefix/terminal adaptation; independent stock lengths
// overapproximate original specialized k>=d.
for(let odd of [false,true]){
 let a=odd?'O':'E',b=odd?'E':'O';
 add("a14HT"+a,odd?18:null,lit([14,9]),nine(),sing,lit([4]),block(18,odd?0:1));
 add("a5HT"+b,!odd?18:null,lit([5,4]),nine(),doub,lit([14,13]),block(18,0));
 add("a10HT"+b,!odd?18:null,lit([10]),nine(1),lit([8]),block(18,0));
 link("a14HT"+a,"a5HT"+b);link("a5HT"+b,"a10HT"+b);
}
// Homothety source classes and exact two-clock phases, both parities.
for(let odd of [false,true]){
 let a=odd?'O':'E',b=odd?'E':'O';
 add("Hom"+a,odd?18:null,lit([5,6,12,9,6,12,13]),block(18,1));
 add("HomF"+a,odd?18:null,lit([10,13,4,9,14,5,8]),block(18,1));
 add("HomFG"+b,!odd?18:null,lit([1,5,8,14,4,10,13,17]),block(18,odd?1:0));
 link("Hom"+a,"HomF"+a);link("HomF"+a,"HomFG"+b);
}
// Elementary a10 even -> V -> shifted a7 even -> giant high.
spp("a10even",null,[10],9,[8],2);
spp("T4G",16,[1,0],9,[18],1);
spp("T0",14,[2,1],9,[17],0);
spp("V",10,[4,3],9,[15],0);
spp("T3",2,[8,7],9,[11],0);
spp("T3F",6,[16,15],9,[2],0);
spp("a7even",null,[7,13,5],9,[12,8],0);
spp("a7eF",null,[15,6,12],9,[4,17],0);
spp("a7eFG",16,[6,12,9,2],9,[14,12],0);
spp("a7eFGF",14,[13,4,9,6],9,[6],0);
spp("a7ePolar",null,[4,8,13,15,15],18,[15,11],0);
for(let [a,b] of [["a10even","T4G"],["T4G","T0"],["T0","V"],["V","T3"],["T3","T3F"],["T3F","a7even"],["a7even","a7eF"],["a7eF","a7eFG"],["a7eFG","a7eFGF"],["a7eFGF","a7ePolar"]])link(a,b);
// Anti overlap two explicit families (m>=2); parameters projected.
add("AntiA0",2,lit([8,11,7,11,7]),star(lit([11,7])));
add("AntiA1",4,lit([17,2,16,2]),star(lit([16,2])),lit([15]));
spp("AntiA2",null,[8,10],9,[8,10],2,2);
spp("AntiA3",null,[17,0],9,[18,1],2,2);
spp("AntiA4",2,[8,8,10],9,[8,10],1,2);
add("AntiB0",2,lit([8,18,7,11]),star(lit([7,11])),lit([0]));
add("AntiB1",4,lit([17,16,16,2]),star(lit([16,2])),lit([1]));
spp("AntiB2",null,[8,15,14],9,[3,5],1,2);
spp("AntiB3",null,[17,11],9,[7,10],2,2);
spp("AntiB4",2,[8,10,1],9,[17,8],1,2);
for(let n of ['A','B'])for(let t=0;t<4;t++)link('Anti'+n+t,'Anti'+n+(t+1));

// Exact sparse guard bridge for long stock (source min enlarged only at actual edge).
link("a10odd","a7odd",6);
for(let odd of [false,true]){let a=odd?'O':'E',b=odd?'E':'O';add("HTG"+b,!odd?18:null,lit([1,0]),nine(),lit([18,17]),block(18,0));link("a10HT"+a,"HTG"+b);}
add("HTGzero",16,lit([1,0]),nine(),lit([18]));link("a10HTE","HTGzero");
// Alias parity repair: all explicit source variants and exact four rows.
for(let v=0;v<2;v++){
 add("AliasOdd0_"+v,v?12:2,lit([8,18,7]),star(lit([11,7])),lit([11,v?4:0]));
 add("AliasOdd1_"+v,4,lit([17,16,16]),star(lit([2,16])),lit([2,v?10:1]));
 add("AliasEven0_"+v,v?14:4,lit([8,18,7,11,0,11]),star(lit([7,11])),lit([3,v?7:3]));
 add("AliasEven1_"+v,8,lit([17,16,16,2,2,2]),star(lit([16,2])),lit([7,v?15:6]));
 link("AliasOdd0_"+v,"AliasOdd1_"+v);link("AliasOdd1_"+v,"AliasOdd2");
 link("AliasEven0_"+v,"AliasEven1_"+v);link("AliasEven1_"+v,"AliasEven2");
}
spp("AliasOdd2",null,[8,15,14],9,[3,5],1,2);
spp("AliasOdd3",null,[17,11],9,[7,10],2,2);
spp("AliasOdd4",2,[8,10,1],9,[17,8],1,2);
spp("AliasEven2",null,[8,15,14,9,4,4],9,[13,14],1,2);
spp("AliasEven3",null,[17,11],9,[7,10],5,2);
spp("AliasEven4",2,[8,10,1],9,[17,8],4,2);
for(let p of ["Odd","Even"]){link("Alias"+p+"2","Alias"+p+"3");link("Alias"+p+"3","Alias"+p+"4");}
// A contact exact arbitrary-gap grammar; edge symbols are finite gap classes.
const fsm=(edges)=>({k:'fsm',edges});
const Atail=[[[4,4],0,0],[[4,8,4],null,-1],[[8,16,8],null,-1],[[8,15,15],16,-2],[[17,11,12],14,-2],[[8,10,5,8],null,-3],[[17,0,11,16],null,-3],[[1,14,2,3,14],null,-4]];
for(let t=0;t<8;t++){
 let body;
 if(t<=2){let A=[[16,16],[7,14,7],[15,8,15]][t];body=seq(lit(A),star(seq(block(0,t?0:1),lit(A))))}
 else if(t===3){body=seq(lit([6,14,14]),star(seq(alt(lit([12]),seq(lit([6]),block(0),lit([6]))),lit([14,14]))),lit([6]));}
 else if(t===4){let E=[];for(let e=0;e<2;e++){E.push([e,1,lit([9+e,10,6])],[e,0,seq(lit([9+e,9,13]),block(0),lit([13]))],[e,2,lit([9+e,9])]);}body=seq(lit([13]),fsm(E),lit([13]));}
 else{let v=[4,8,16][t-5],m=[1,2,5][t-5],E=[];for(let e=0;e<2;e++){E.push([e,1,lit([m*(e+1),...[[7,7],[14,14],[9,9]][t-5]])],[e,0,lit([m*e,...[[4,8,4],[8,16,8],[17,12,17]][t-5]])],[e,0,seq(lit([m*e,v,v]),block(0),lit([v,v]))],[e,2,lit([m*e])]);}body=seq(lit([v,v]),fsm(E),lit([v,v]));}
 let [tail,c,off]=Atail[t];add("Acontact"+t,c,body,block(0,6+off),lit(tail));if(t)link("Acontact"+(t-1),"Acontact"+t);
}
// Actual latent source and t9..12 symbolic packets, independent arbitrary repeat counts and gaps.
const P=[1,1,0,7,18,18],p8=Array.from({length:8},()=>P).flat();
const pp=seq(lit(p8),star(lit(P)));
add("Lat0",0,lit([16,16]),block(0,40),pp,star(seq(block(0,40),pp)),block(0,40),lit([4,4]));
const LAT=[
 [[15,8,15,15,8,15], [16,15,15,8,12,18,18,8],9,-9,[16,9,2,4,13,8],5,[2,12,14,10,17],0,-6],
 [[6,14,14,12,14,14,6],[7,13,12,14,11,12,18,17,18],9,-10,[6,6,12,6,8,12,8],6,[2,5,8,6,9,8],null,-7],
 [[13,9,10,6,10,9,13],[15,7,6,10,4,6,18,16,17],9,-10,[13,13,4,13,17,4,17],6,[4,10,16,12,18,16],null,-7],
 [[4,4,1,7,7,1,4,4],[6,13,13,7,5,10,15,16,15,8],0,-11,[4,8,8,8,12,12,12,8],7,[4,5,8,10,12,16],14,-8]
];
for(let i=0;i<4;i++){let [H,L,x,d,R,D,T,c,off]=LAT[i], B=seq(lit(L),block(x,48+d,6),lit(R));add("Lat"+(9+i),c,lit(H),block(0,42-H.length),B,star(seq(block(0,40-D),B)),block(0,40+off),lit(T));if(i)link("Lat"+(8+i),"Lat"+(9+i));else link("Lat0","Lat9",9);}
// Exact list-wide homothety FG, no inserted symmetric gaps here; r>=9 to simplify center.
for(let phase=0;phase<2;phase++){
 const cap=phase?[10,13,4,9,14,5,8]:[5,6,12,9,6,12,13];
 const Q=seq(lit(cap),block(18,2),lit(cap.slice().reverse()));
 add("HL"+phase+"e",null,Q,star(Q));
 add("HL"+phase+"mE",null,star(Q),lit(cap),block(18,1));
 add("HL"+phase+"mO",18,star(Q),lit(cap),block(18,1));
}
for(let p of ["e","mE","mO"])link("HL0"+p,"HL1"+p);
const kcap=[5,8,14,4,10,13,17],K=seq(lit([2,...kcap]),block(18,0),lit(kcap.slice().reverse()));
const K0=seq(lit([1,...kcap]),block(18,0),lit(kcap.slice().reverse()));
add("HL2e",2,K0,star(K));link("HL1e","HL2e");
for(let odd of [false,true]){
 let c=odd?18:null,p=odd?"mE":"mO";
 add("HL2"+p,c,alt(seq(K0,star(K),lit([2,...kcap]),block(18,0)),seq(lit([1,...kcap]),block(18,0))));
 link("HL1"+p,"HL2"+p);
}

// D7 and a13 exact packets passed externally.
function buildPackets(D7,A13){
 for(let t=0;t<D7.p.length;t++){
   add('D7_'+t,D7.c[t],lit(D7.p[t]),nine(),star(seq(lit(D7.tile[t]),nine())),lit(D7.tail[t]));
   if(t>0)link('D7_'+(t-1),'D7_'+t);
 }
 for(let t=0;t<A13.rows.length;t++){
  const r=A13.rows[t];add('A13_'+t,r.c,lit(r.q.slice(0,14)),nine(),lit(r.q.slice(14)));
  if(t>0)link('A13_'+(t-1),'A13_'+t);
 }
}
function compile(ast){
 const edges=[],eps=[];function newS(){edges.push([]);eps.push([]);return edges.length-1}
 function go(x){let a=newS(),b=newS();
   if(x.k==='l'){let z=a;for(let i=0;i<x.xs.length;i++){let w=i+1===x.xs.length?b:newS();edges[z].push([x.xs[i],w]);z=w;}if(!x.xs.length)eps[a].push(b);}
   else if(x.k==='s'){let z=a;for(let t of x.ls){let [u,v]=go(t);eps[z].push(u);z=v;}eps[z].push(b);}
   else if(x.k==='a'){for(let t of x.ls){let [u,v]=go(t);eps[a].push(u);eps[v].push(b);}}
   else if(x.k==='r'){let [u,v]=go(x.x);eps[a].push(b,u);eps[v].push(b,u);} else if(x.k==='fsm'){let S=[a,newS(),b];for(let [i,j,p] of x.edges){let [u,v]=go(p);eps[S[i]].push(u);eps[v].push(S[j]);}}
   else throw Error(x.k);return[a,b]}
 let [a,b]=go(ast),sets=[],ix=new Map(),memo=[];
 function closure(arr){let s=new Set(arr),q=Array.from(s);for(let i=0;i<q.length;i++)for(let y of eps[q[i]])if(!s.has(y)){s.add(y);q.push(y)}return [...s].sort((a,b)=>a-b)}
 function state(arr){let q=closure(arr),k=q.join();if(!ix.has(k)){ix.set(k,sets.length);sets.push(q)}return ix.get(k)}
 let root=state([a]);
 function trans(i){if(memo[i])return memo[i];let M=new Map();for(let u of sets[i])for(let [sym,v] of edges[u]){if(!M.has(sym))M.set(sym,[]);M.get(sym).push(v)}return memo[i]=[...M.entries()].map(([sym,a])=>[sym,state(a)])}
 return {root,acc:i=>sets[i].includes(b),trans,sets}
}
function direct(a,b){let q=[[a.root,b.root,-1,null]],seen=new Set([a.root+','+b.root]);for(let i=0;i<q.length;i++){let [x,y]=q[i];if(a.acc(x)&&b.acc(y)){let w=[];for(let k=i;q[k][2]>=0;k=q[k][2])w.push(q[k][3]);return{word:w.reverse(),states:q.length}}let B=new Map(b.trans(y));for(let [s,u] of a.trans(x))if(B.has(s)){let v=B.get(s),k=u+','+v;if(!seen.has(k)){seen.add(k);q.push([u,v,i,s])}}}return null}
function outFA(d,g){
 const cache=new Map(),ix=new Map(),states=[];
 function st(p){let k=p.join();if(!ix.has(k)){ix.set(k,states.length);states.push(p)}return ix.get(k)}
 // state [dfa,l,h,pending,mode], mode0 ordinary; mode1 pending even tag; mode2 done
 let root=st([d.root,0,g,g?1:0,0]);
 function trans(v){if(cache.has(v))return cache.get(v);let [i,l,h,p,mode]=states[v],res=[];
 if(mode===1){res.push([19,st([i,0,0,0,2]),null]);}
 else if(mode===0)for(let [x,j] of d.trans(i)){
   if(x<19){for(let h2=0;h2<=1;h2++){if(Math.floor((x+h2)/10)!==h)continue;let b=Math.floor((x+l)/10),u=(x+l)%10,v=(x+h2)%10;res.push([u+(g?p:v),st([j,b,h2,g?v:0,0]),x])}}
   else if(d.acc(j)){
     if(x===19){if(l===h)res.push([g?20+p:19,st([j,0,0,0,2]),x])}
     else {let c=2*(x-20);if(Math.floor((c+l)/10)!==h)continue;let u=(c+l)%10;
       res.push([g?p+u:20+u,st([j,0,0,0,g?1:2]),x]);}
   }
 }
 cache.set(v,res);return res}
 return{root,acc:i=>states[i][4]===2,trans,states}
}
function alias(a,b,G,H){
 let A=outFA(a,G),B=outFA(b,H),q=[[A.root,B.root,-1,null,null,null]],seen=new Set([A.root+','+B.root]);
 for(let i=0;i<q.length;i++){let [x,y]=q[i];if(A.acc(x)&&B.acc(y)){
   let wa=[],wb=[],o=[];for(let k=i;q[k][2]>=0;k=q[k][2]){let [,, ,s,u,v]=q[k];if(u!==null)wa.push(u);if(v!==null)wb.push(v);o.push(s)}
   return {g:[G,H],wa:wa.reverse(),wb:wb.reverse(),out:o.reverse(),states:q.length};
 }let bmap=new Map();for(let [s,v,w] of B.trans(y)){if(!bmap.has(s))bmap.set(s,[]);bmap.get(s).push([v,w])}
 for(let [s,u,z] of A.trans(x))for(let [v,w] of (bmap.get(s)||[])){let k=u+','+v;if(!seen.has(k)){seen.add(k);q.push([u,v,i,s,z,w])}}
 }return null
}
function run(D7,A13){
 buildPackets(D7,A13);let FS=families.map(f=>({...f,dfa:compile(f.ast)})),joins=[];
 for(let i=0;i<FS.length;i++)for(let j=i+1;j<FS.length;j++){
   let a=FS[i],b=FS[j],d=direct(a.dfa,b.dfa);if(d)joins.push({a:a.name,b:b.name,kind:'raw',...d});
   // If exact equality exists, alias relation adds no new reachability for catalog graph.
   if(!d)for(let g=0;g<2;g++)for(let h=0;h<2;h++){let z=alias(a.dfa,b.dfa,g,h);if(z)joins.push({a:a.name,b:b.name,kind:'shadow',...z})}
 }
 return {families:families.map(f=>f.name),arcs,joins}
}

const assert=require('node:assert/strict');
const D7={"p":[[10,14,9,2,1,2,8,9,2,8,3,7,4,6,6,4,10,9,8,4,9],[1,6,4,12,3,3,10,17,11,10,11,10,11,10,12,10,5,0,18,12,14],[2,12,9,4,7,7,1,16,4,2,4,2,4,2,6,1,11,1,17,6,9],[5,4,9,9,14,14,3,12,9,4,8,4,8,4,12,3,2,4,14,14,9],[10,9,9,9,9,9,8,4,9,9,16,8,16,9,4,7,4,9,9,9,9],[1,0,9,9,9,9,18,12,14,9,6,15,15,6,14,11,11,14,9,9,9],[2,1,9,9,9,9,17,6,9,9,14,11,11,14,9,4,4,9,9,9,9],[4,3,9,9,9,9,14,14,9,9,9,4,4,9,9,9,9,9,9,9,9],[8,7,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9],[16,15,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9],[7,13,5,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]],"tile":[[16,16,2,2,9,9,9,9],[6,14,9,4,12,9,9,9],[14,8,9,10,4,9,9,9],[8,18,9,0,10,9,9,9],[18,16,9,2,0,9,9,9],[8,16,6,12,2,10,9,9],[18,12,14,4,6,0,9,9],[17,6,9,9,12,1,9,9],[14,14,9,9,4,4,9,9],[9,9,9,9,9,9,9,9],[9,9,9,9,9,9,9,9]],"tail":[[14,10,9,8,5,3,3,5,2,6,1,7,0,1,7,8,16,9,3],[4,6,0,18,13,8,6,8,7,8,7,8,7,1,8,15,15,6,13],[9,12,1,17,7,17,12,16,14,16,14,16,14,2,17,11,11,14,6],[9,4,4,14,16,15,6,14,10,14,10,14,9,6,15,4,4,9,14],[9,9,9,9,14,11,14,9,2,10,2,9,9,14,10,9,9,9,8],[9,9,9,9,4,7,7,4,12,3,3,12,9,4,6,0,9,9,18,17],[9,9,9,9,9,14,14,9,4,7,7,4,9,9,12,1,9,9,17,16],[9,9,9,9,9,9,9,9,9,14,14,9,9,9,4,4,9,9,15,14],[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,11,10],[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,3,2],[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,13,5]],"c":[null,6,14,8,18,null,null,null,null,null,4]};
const A13={"rows":[{"q":[13,1,5,9,11,15,9,12,9,6,8,8,4,9,9,9,9,14,10,10,12,9,6,9,3,7,9,13,16],"c":12},{"q":[4,5,6,15,1,8,6,3,2,16,14,16,12,14,9,9,9,4,6,2,4,2,16,15,12,10,17,3,11,10],"c":null},{"q":[8,10,13,10,3,16,12,6,5,13,10,14,6,9,9,9,9,9,12,4,8,5,13,12,6,2,15,8,3,2],"c":null},{"q":[17,1,8,1,8,13,5,13,11,7,2,9,14,9,9,9,9,9,4,9,16,11,7,5,13,5,10,17,6,4],"c":null},{"q":[8,9,9,9,9,12,9,9,6,9,9,12,4,4,9,9,9,9,14,14,6,9,9,12,9,9,6,9,14,10],"c":8},{"q":[17,9,9,9,9,4,9,9,14,9,9,4,9,9,9,9,9,9,9,9,14,9,9,4,9,9,14,9,9,1],"c":18},{"q":[8,7,9,9,9,14,14,9,4,4,9,14,14,9,9,9,9,9,9,9,4,4,9,14,14,9,4,4,9,11,10],"c":null},{"q":[16,15,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,3,2],"c":null},{"q":[7,13,5,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,13,5],"c":4}]};
const r=run(D7,A13);
function fold(n){const s=n.toString(),q=[];for(let i=0;i<Math.floor(s.length/2);i++)q.push(+s[i]+ +s[s.length-1-i]);q.push(s.length%2?20+ +s[s.length>>1]:19);return q}
function real(w){let q=w.slice(0,-1),t=w.at(-1);return BigInt(q.map(x=>Math.min(9,x)).join('')+(t===19?'':String(t-20))+q.map(x=>Math.max(0,x-9)).reverse().join(''))}
const reverse=n=>BigInt(n.toString().split('').reverse().join(''));
let shadowChecks=0;
for(let e of r.joins)if(e.kind==='shadow'){
 for(let i=0;i<2;i++){let w=i?e.wb:e.wa,n=real(w),f=n+reverse(n);
 assert.deepEqual(fold(n),w);assert.equal(f.toString().length-n.toString().length,e.g[i]);assert.deepEqual(fold(f),e.out);shadowChecks++}
}
let out=Array.from({length:r.families.length},()=>[]),back=Array.from({length:r.families.length},()=>[]),ix=new Map(r.families.map((n,i)=>[n,i]));
function edge(a,b,t){a=ix.get(a);b=ix.get(b);out[a].push([b,t]);back[b].push([a,t]);}
for(let [a,b,t] of r.arcs)edge(a,b,t);for(let j of r.joins){edge(j.a,j.b,0);edge(j.b,j.a,0)}
let seen=new Set(),ord=[];function dfs(i){if(seen.has(i))return;seen.add(i);for(let [j] of out[i])dfs(j);ord.push(i)}
for(let i=0;i<out.length;i++)dfs(i);
let comp=Array(out.length).fill(-1),cs=[];function dfs2(i,id){if(comp[i]>=0)return;comp[i]=id;cs[id].push(i);for(let [j] of back[i])dfs2(j,id)}
for(let i of ord.reverse())if(comp[i]<0){cs.push([]);dfs2(i,cs.length-1)}
let pos=0;for(let i=0;i<cs.length;i++)for(let u of cs[i])for(let [v,t] of out[u])if(comp[v]===i&&t>0)pos++;
assert.deepEqual([out.length,r.arcs.length,r.joins.filter(x=>x.kind==='raw').length,r.joins.filter(x=>x.kind==='shadow').length,cs.length,pos,shadowChecks],[99,82,23,6,74,0,12]);
const cases=[];
function rd(a,x){return D7.p[0].concat(Array(a).fill(9),x.flatMap(u=>D7.tile[0].concat(Array(u).fill(9))),D7.tail[0],[19])}
function ra(a,x){return [17,9].concat(Array(19+a).fill(9),x.flatMap(u=>[4,9,9,9,14,9,...Array(2+u).fill(9)]),Array(18).fill(9),[1,29])}
for(let [a,x] of [[0,[]],[0,[0]],[4,[0,3,2]],[7,[9]],[32,[3,10,1,7]],[100,[20,5,17]]]){
 let d=real(rd(a,x)),z=real(ra(a,x)),Ld=d.toString().length,Lz=z.toString().length,nd=d,na=z;
 for(let t=0;t<11;t++){assert(nd!==reverse(nd));nd+=reverse(nd)}
 for(let t=0;t<4;t++){assert(na!==reverse(na));na+=reverse(na)}
 assert.equal(nd,na);assert(nd!==reverse(nd));assert.equal(Lz,Ld+1);cases.push([a,x,Ld,Lz,nd.toString().length]);
}
console.log(JSON.stringify({families:out.length,relayEdges:r.arcs.length,rawJoins:r.joins.filter(x=>x.kind==='raw').map(x=>[x.a,x.b]),shadowJoins:r.joins.filter(x=>x.kind==='shadow').map(x=>[x.a,x.b,x.g]),scc:cs.length,positiveEdgesInSCC:pos,shadowChecks,cases}));
