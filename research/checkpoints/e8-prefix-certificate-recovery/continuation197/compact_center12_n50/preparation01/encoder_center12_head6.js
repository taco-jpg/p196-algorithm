function compactCycleCNF(n,u,ports,laps=3,selectMassThreeCycle=true) {
if(u!==0||laps!==3||selectMassThreeCycle!==false||n%2!==0)throw Error("This application requires even width/u0/three laps/all mass with the exact12-phase middle");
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
const mirror=(h,L)=>h.concat(h.slice(0,Math.floor(L/2)).reverse());let q=mirror(half,n);const stageMeta=[],lapHalves=[half],stateRows=[q];
for(let t=0;t<80*laps;t++){const [lo,hi,delay]=ports[t%80];let c=lo?1:-1;const ds=[];for(const v of q){const z=normDigit(v,c);ds.push(z.d);c=z.c;}pin(c,hi);
if(t%4===0){for(let j=0;j<4;j++)pin(ds[0][j],!!(delay&(1<<j)));ds.shift();}else if(t%2===0)ds.push(bits(delay,4));
const h=[];for(let i=0;i<Math.ceil(ds.length/2);i++)h.push(sumDigits(ds[i],ds[ds.length-1-i]));q=mirror(h,ds.length);stateRows.push(q);stageMeta.push({t,width:q.length,variables,clauses:clauses.length});if(t%80===79)lapHalves.push(h);}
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
const centerPeriod=[[4,4],[8],[16],[12,12],[5,5],[10],[2],[10,10],[2,2],[4],[10],[2,2]],sourceWidthsPeriod4=[n,n-1,n-1,n],middleStart=(n-2)/2;
if(stateRows.length!==241)throw Error("Expected every original state C0 through C240");
for(let t=0;t<stateRows.length;t++){
 const row=stateRows[t],target=centerPeriod[t%12];
 if(row.length!==sourceWidthsPeriod4[t%4]||row.length-target.length!==2*middleStart)throw Error("Original middle width/offset mismatch");
 for(let i=0;i<target.length;i++)for(let j=0;j<5;j++)pin(row[middleStart+i][j],!!(target[i]&(1<<j)));
}
const headFilter={state_time:25,coefficient_index:0,value:6},headBits=stateRows[headFilter.state_time][headFilter.coefficient_index];
if(headBits.length!==5)throw Error("Expected five existing actual C25[0] bits");
for(let j=0;j<5;j++)pin(headBits[j],!!(headFilter.value&(1<<j)));
selectedFilters.push("actual middle rows at every time0..240 follow exact12-phase center; all mass classes");
selectedFilters.push("actual C25[0]=6");
const centerApplication={schema:"p196.compact-center12-head6-cap-parametric.original01",n,u,laps,all_mass:true,middle_start:middleStart,time_start:0,time_end:240,source_widths_period4:sourceWidthsPeriod4,center_period:centerPeriod,head_filter:{...headFilter,signed_bits:headBits},hard_final_return:true,originalPrefix};
return {n,u,laps,variables,clauses,initialHalf:half,lapHalves,nodes,stageMeta,selectedFilters,stateRows,centerApplication};
}
