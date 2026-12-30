function compactReturnChoiceCNF(n,u,ports,laps=6,selectMassThreeCycle=false) {
if(n!==64||u!==0||laps!==6||selectMassThreeCycle!==false)throw Error("This source selects only n64/u0/six laps/all mass classes");
if(!Number.isSafeInteger(n)||n<2||!Number.isSafeInteger(laps)||laps<1)throw Error("Invalid positive width/laps");
if(!Array.isArray(ports)||ports.length!==80||ports.some(p=>p.length!==3||![0,1].includes(p[0])||![0,1].includes(p[1])||!Number.isInteger(p[2])||p[2]<0||p[2]>9))throw Error("Invalid exact port row");
let variables=1;const clauses=[[1]],memo=new Map(),nodes=[];const fresh=()=>++variables;
const add=c=>{const xs=[...new Set(c)];if(xs.includes(1)||xs.some(x=>xs.includes(-x)))return;clauses.push(xs.filter(x=>x!==-1));};
const and=(a,b)=>{if(a===-1||b===-1||a===-b)return -1;if(a===1)return b;if(b===1||a===b)return a;if(a>b)[a,b]=[b,a];const k="a:"+a+":"+b;if(memo.has(k))return memo.get(k);const z=fresh();memo.set(k,z);add([-z,a]);add([-z,b]);add([z,-a,-b]);nodes.push({z,op:"and",a,b});return z;};
const or=(a,b)=>-and(-a,-b);
const xor=(a,b)=>{if(a===-1)return b;if(b===-1)return a;if(a===1)return -b;if(b===1)return -a;if(a===b)return -1;if(a===-b)return 1;if(a>b)[a,b]=[b,a];const k="x:"+a+":"+b;if(memo.has(k))return memo.get(k);const z=fresh();memo.set(k,z);add([-a,-b,-z]);add([a,b,-z]);add([a,-b,z]);add([-a,b,z]);nodes.push({z,op:"xor",a,b});return z;};
const bits=(x,k)=>Array.from({length:k},(_,i)=>(x&(1<<i))?1:-1);const equal=(a,b)=>{add([-a,b]);add([a,-b]);};const pin=(a,b)=>add([b?a:-a]);
const normDigit=(q,cin)=>{let c=cin;const z=q.map(v=>{const x=xor(v,c);c=and(v,c);return x;});const cout=or(z[4],and(z[3],or(z[2],z[1])));return {d:[z[0],xor(z[1],cout),xor(z[2],and(cout,-z[1])),xor(z[3],and(cout,or(z[1],z[2])))],c:cout};};
const sumDigits=(a,b)=>{if(a.every((v,i)=>v===b[i]))return [-1,...a];let c=-1;const q=[];for(let i=0;i<4;i++){const x=xor(a[i],b[i]);q.push(xor(x,c));c=or(and(a[i],b[i]),and(x,c));}q.push(c);return q;};
const half=Array.from({length:Math.ceil(n/2)},()=>Array.from({length:5},fresh));for(const q of half){add([-q[4],-q[3]]);add([-q[4],-q[2]]);add([-q[4],-q[1],-q[0]]);}
const mirror=(h,L)=>h.concat(h.slice(0,Math.floor(L/2)).reverse());let q=mirror(half,n);const stageMeta=[],lapHalves=[half],headObservations=[];
for(let t=0;t<80*laps;t++){headObservations.push({t,bits:q[0].slice()});const [lo,hi,delay]=ports[t%80];let c=lo?1:-1;const ds=[];for(const v of q){const z=normDigit(v,c);ds.push(z.d);c=z.c;}pin(c,hi);
if(t%4===0){for(let j=0;j<4;j++)pin(ds[0][j],!!(delay&(1<<j)));ds.shift();}else if(t%2===0)ds.push(bits(delay,4));
const h=[];for(let i=0;i<Math.ceil(ds.length/2);i++)h.push(sumDigits(ds[i],ds[ds.length-1-i]));q=mirror(h,ds.length);stageMeta.push({t,width:q.length,variables,clauses:clauses.length});if(t%80===79)lapHalves.push(h);}
if(q.length!==n)throw Error("Core width changed after selected laps");
const returnSelectors=[];
for(let k=1;k<=laps;k++){
 const target=lapHalves[k];
 if(target.length!==half.length)throw Error("Lap boundary width mismatch");
 const selector=fresh();
 for(let i=0;i<half.length;i++)for(let j=0;j<5;j++){
  add([-selector,-half[i][j],target[i][j]]);
  add([-selector,half[i][j],-target[i][j]]);
 }
 returnSelectors.push({k,selector});
}
add(returnSelectors.map(choice=>choice.selector));
const canonicalHeads=[17,11,3,9,0,7,15,10,1,5,11,1,3,8,17,8,17,10,1,6,12,9,18,16,14,8,17,14,9,17,15,8,18,10,1,6,13,12,6,10,2,2,4,11,3,4,9,13,7,10,0,6,13,12,5,7,14,8,16,15,11,7,15,7,15,5,11,11,3,12,5,13,7,11,4,10,1,3,7,8];
const allowedHeads=canonicalHeads.map((h,t)=>t===25?[h,6]:t===26?[h,12]:t===27?[h,9]:t===45?[h,9]:[h]);
const headConstraintStart={variables,clauses:clauses.length};
for(const {t,bits:observed} of headObservations){
 const allowed=allowedHeads[t%80];
 if(allowed.length===1){
  for(let j=0;j<5;j++)pin(observed[j],!!(allowed[0]&(1<<j)));
 }else{
  for(let value=0;value<32;value++){
   if(allowed.includes(value))continue;
   add(observed.map((lit,j)=>(value&(1<<j))?-lit:lit));
  }
 }
}
const headConstraintEnd={variables,clauses:clauses.length};
const selectedFilters=[];
if(selectMassThreeCycle){
 if(laps!==3||u!==0||n%2!==0)throw Error("Selected mass cycle requires three laps, u0, even width");
 const states=[];
 for(let k=0;k<3;k++){
  const h=lapHalves[k];
  const choices=h.map(q=>Array.from({length:19},(_,v)=>{
   const raw=v;let eq=1;
   for(let j=0;j<5;j++)eq=and(eq,(raw&(1<<j))?q[j]:-q[j]);
   return {v,eq};
  }));
  const residueFold=(m,alternating)=>{
   let state=Array.from({length:m},(_,r)=>r===0?1:-1);
   for(let i=0;i<h.length;i++){
    const next=Array.from({length:m},fresh);add(next);
    for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)add([-next[a],-next[b]]);
    for(let r=0;r<m;r++)for(const {v,eq} of choices[i]){
     const target=((r+(alternating&&i%2?-v:v))%m+m)%m;
     add([-state[r],-eq,next[target]]);
    }
    state=next;
   }
   return state;
  };
  states.push(residueFold(9,false));
 }
 add([states[0][0],states[0][2]]);
 for(let k=0;k<3;k++)for(let r=0;r<9;r++)add([-states[k][r],states[(k+1)%3][(4*r+6)%9]]);
 selectedFilters.push("full half mass0,6,3 or2,5,8 modulo9");
}
return {n,u,laps,variables,clauses,initialHalf:half,lapHalves,nodes,stageMeta,selectedFilters,
 closureKind:"selected_return_to_initial_lap_boundary",hardFinalEqualityRequired:false,returnSelectors,
 headConstraints:{canonicalHeads,allowedHeads,observations:headObservations,start:headConstraintStart,end:headConstraintEnd,
 encoding:"five unit literals for a singleton; block each disallowed five-bit value for a two-value set; no new variables"}};
}
