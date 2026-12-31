function compactCycleCNF(n,u,ports,laps=3,selectMassThreeCycle=true) {
if(n!==48||u!==0||laps!==2||selectMassThreeCycle!==false)throw Error("This application requires n48/u0/two laps/all mass");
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
const mirror=(h,L)=>h.concat(h.slice(0,Math.floor(L/2)).reverse());let q=mirror(half,n);const stageMeta=[],lapHalves=[half];
for(let t=0;t<80*laps;t++){const [lo,hi,delay]=ports[t%80];let c=lo?1:-1;const ds=[];for(const v of q){const z=normDigit(v,c);ds.push(z.d);c=z.c;}pin(c,hi);
if(t%4===0){for(let j=0;j<4;j++)pin(ds[0][j],!!(delay&(1<<j)));ds.shift();}else if(t%2===0)ds.push(bits(delay,4));
const h=[];for(let i=0;i<Math.ceil(ds.length/2);i++)h.push(sumDigits(ds[i],ds[ds.length-1-i]));q=mirror(h,ds.length);stageMeta.push({t,width:q.length,variables,clauses:clauses.length});if(t%80===79)lapHalves.push(h);}
if(q.length!==n)throw Error("Core width changed after selected laps");for(let i=0;i<half.length;i++)for(let j=0;j<5;j++)equal(half[i][j],q[i][j]);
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
const originalPrefix={variables,clauses:clauses.length,nodes:nodes.length};
const differenceTerms=[];
for(let i=0;i<half.length;i++)for(let j=0;j<5;j++)differenceTerms.push(xor(half[i][j],lapHalves[1][i][j]));
add(differenceTerms);
selectedFilters.push("C80 differs from C0; actual center otherwise unconstrained");
const twoLapApplication={schema:"p196.compact-two-lap48.original01",n:48,u:0,laps:2,all_mass:true,center_filter:null,hard_final_return:true,intermediate_return:false,require_intermediate_distinct:true,originalPrefix,differenceTerms};
return {n,u,laps,variables,clauses,initialHalf:half,lapHalves,nodes,stageMeta,selectedFilters,twoLapApplication};
}
