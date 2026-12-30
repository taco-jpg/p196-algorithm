function compactEven24CNF(n,u,ports) {
if(n!==24||u!==0)throw Error("This prepared positive search is exactly n24/u0");
if(ports.length!==80||ports.some(p=>p.length!==3||![0,1].includes(p[0])||![0,1].includes(p[1])||!Number.isInteger(p[2])||p[2]<0||p[2]>9))throw Error("Invalid exact donor row");
let variables=1;const clauses=[[1]],memo=new Map(),nodes=[];const fresh=()=>++variables;
const add=c=>{const xs=[...new Set(c)];if(xs.includes(1)||xs.some(x=>xs.includes(-x)))return;clauses.push(xs.filter(x=>x!==-1));};
const and=(a,b)=>{if(a===-1||b===-1||a===-b)return -1;if(a===1)return b;if(b===1||a===b)return a;if(a>b)[a,b]=[b,a];const k="a:"+a+":"+b;if(memo.has(k))return memo.get(k);const z=fresh();memo.set(k,z);add([-z,a]);add([-z,b]);add([z,-a,-b]);nodes.push({z,op:"and",a,b});return z;};
const or=(a,b)=>-and(-a,-b);
const xor=(a,b)=>{if(a===-1)return b;if(b===-1)return a;if(a===1)return -b;if(b===1)return -a;if(a===b)return -1;if(a===-b)return 1;if(a>b)[a,b]=[b,a];const k="x:"+a+":"+b;if(memo.has(k))return memo.get(k);const z=fresh();memo.set(k,z);add([-a,-b,-z]);add([a,b,-z]);add([a,-b,z]);add([-a,b,z]);nodes.push({z,op:"xor",a,b});return z;};
const bits=(x,k)=>Array.from({length:k},(_,i)=>(x&(1<<i))?1:-1);const equal=(a,b)=>{add([-a,b]);add([a,-b]);};const pin=(a,b)=>add([b?a:-a]);
const normDigit=(q,cin)=>{let c=cin;const z=q.map(v=>{const x=xor(v,c);c=and(v,c);return x;});const cout=or(z[4],and(z[3],or(z[2],z[1])));return {d:[z[0],xor(z[1],cout),xor(z[2],and(cout,-z[1])),xor(z[3],and(cout,or(z[1],z[2])))],c:cout};};
const sumDigits=(a,b)=>{if(a.every((v,i)=>v===b[i]))return [-1,...a];let c=-1;const q=[];for(let i=0;i<4;i++){const x=xor(a[i],b[i]);q.push(xor(x,c));c=or(and(a[i],b[i]),and(x,c));}q.push(c);return q;};
const half=Array.from({length:Math.ceil(n/2)},()=>Array.from({length:5},fresh));for(const q of half){add([-q[4],-q[3]]);add([-q[4],-q[2]]);add([-q[4],-q[1],-q[0]]);}
const mirror=(h,L)=>h.concat(h.slice(0,Math.floor(L/2)).reverse());let q=mirror(half,n);const stageMeta=[];
for(let t=0;t<80;t++){const [lo,hi,delay]=ports[t];let c=lo?1:-1;const ds=[];for(const v of q){const z=normDigit(v,c);ds.push(z.d);c=z.c;}pin(c,hi);
if(t%4===0){for(let j=0;j<4;j++)pin(ds[0][j],!!(delay&(1<<j)));ds.shift();}else if(t%2===0)ds.push(bits(delay,4));
const h=[];for(let i=0;i<Math.ceil(ds.length/2);i++)h.push(sumDigits(ds[i],ds[ds.length-1-i]));q=mirror(h,ds.length);stageMeta.push({t,width:q.length,variables,clauses:clauses.length});}
if(q.length!==n)throw Error("Core width changed after80steps");for(let i=0;i<half.length;i++)for(let j=0;j<5;j++)equal(half[i][j],q[i][j]);
const choices=half.map(q=>Array.from({length:19},(_,v)=>{
 let eq=1;for(let j=0;j<5;j++)eq=and(eq,(v&(1<<j))?q[j]:-q[j]);return {v,eq};
}));
let state=[1,-1,-1];
for(let i=0;i<half.length;i++){
 const next=Array.from({length:3},fresh);add(next);
 for(let a=0;a<3;a++)for(let b=a+1;b<3;b++)add([-next[a],-next[b]]);
 for(let r=0;r<3;r++)for(const {v,eq} of choices[i])add([-state[r],-eq,next[(r+v)%3]]);
 state=next;
}
pin(state[1],true);
return {n,u,variables,clauses,initialHalf:half,nodes,stageMeta,selectedFilters:["even-width half coefficient sum mod3=1"]};
}
