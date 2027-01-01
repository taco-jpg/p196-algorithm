// Exact independent-run contact transducer. Node.js; no Lean claim.
function engine(){
 const assert=(x,m="assertion")=>{if(!x)throw Error(m)};
 // [coefficient, minimum positive length, independent free-length flag]
 function add(r,q,n,v=false){
   assert(Number.isSafeInteger(n)&&n>=0&&Number.isInteger(q)&&q>=0&&q<=18);
   assert(n>0||!v,"zero-minimum free run must be split");
   if(n===0)return;
   if(r.length&&r.at(-1)[0]===q){const a=r.at(-1);a[1]+=n;a[2]=a[2]||v;}
   else r.push([q,n,!!v]);
 }
 function key(row){return JSON.stringify(row)}
 function shape(row){return `${row.center===null?"E":row.center}:${row.runs.map(r=>String.fromCharCode(65+r[0])).join("")}`}
 function subsets(a,b){
   if(shape(a)!==shape(b))return false;
   return a.runs.every(([q,n,v],i)=>{const [,m,w]=b.runs[i];return w?n>=m:!v&&n===m});
 }
 function split(row){
   let a=[[]];
   for(const r of row.runs){
     const [q,n,v]=r;
     const choices=v&&n<3?[...Array.from({length:3-n},(_,i)=>[q,n+i,false]),[q,3,true]]:[r];
     if(choices.length===1){for(const s of a)s.push(r);}
     else a=a.flatMap(s=>choices.map(c=>[...s,c]));
   }
   return a.map(runs=>({runs,center:row.center}));
 }
 function step(row){
   const n=row.runs.length;assert(n>0&&row.runs[0][0]>0);assert(row.center===null||(Number.isInteger(row.center)&&row.center>=0&&row.center<=9));
   let l=0;const low=[];
   for(const [q,k,v] of row.runs){
     assert(k>0&&(!v||k>=3));
     const first=(q+l)%10;l=Math.floor((q+l)/10);
     low.push([first,(q+l)%10]);
   }
   let c=row.center===null?null:(2*row.center+l)%10;
   let h=row.center===null?l:Math.floor((2*row.center+l)/10);
   const high=Array(n);
   for(let i=n-1;i>=0;i--){
     const q=row.runs[i][0],last=(q+h)%10;h=Math.floor((q+h)/10);
     high[i]=[(q+h)%10,last];
   }
   const grow=h===1;let delay=1,mismatch=false;const out=[];
   function emit(a,b,k,v=false){if(k>0){if(a!==b)mismatch=true;add(out,a+b,k,v);}}
   for(let i=0;i<n;i++){
     const [q,k,v]=row.runs[i],[a,b]=low[i],[d,e]=high[i];
     if(grow){
       emit(a,delay,1);emit(b,d,k-1,v);delay=e;
     }else if(k===1){
       emit(a,e,1);
     }else{
       emit(a,d,1);emit(b,d,k-2,v);emit(b,e,1);
     }
   }
   let center=c;
   if(grow){
     if(c===null)center=delay;
     else{emit(c,delay,1);center=null;}
   }
   assert(out.length>0&&out[0][0]>0);
   return {row:{runs:out,center},safe:mismatch,grow};
 }
 function realize(row,params=[]){
   let j=0;const w=[];
   for(const [q,n,v] of row.runs)for(let k=0,L=n+(v?(params[j++]??0):0);k<L;k++)w.push(q);
   return BigInt(w.map(q=>Math.min(q,9)).join("")+(row.center===null?"":row.center)+w.map(q=>q-Math.min(q,9)).reverse().join(""));
 }
 function fold(n){const s=String(n),runs=[];let safe=false;for(let i=0;i<Math.floor(s.length/2);i++){const a=+s[i],b=+s[s.length-1-i];add(runs,a+b,1);safe ||= a!==b;}return {row:{runs,center:s.length%2?+s[Math.floor(s.length/2)]:null},safe};}
 function evaluate(row,params=[]){return fold(realize(row,params)).row;}
 function exactStep(row){const n=realize(row),m=n+BigInt(String(n).split("").reverse().join(""));return fold(m);}
 // Every input branch is included. Each edge is the full exact image of its subcell.
 function advance(row){return split(row).map(step)}
 function varCount(row){return row.runs.filter(x=>x[2]).length}
 function width(row){return 2*row.runs.reduce((a,r)=>a+r[1],0)+(row.center!==null?1:0)}
 return {add,key,shape,subsets,split,step,realize,fold,evaluate,exactStep,advance,varCount,width,assert};
}
function tests(E){
 let fixed=0,parameter=0,partitions=0,mergers=0;
 for(let a=1;a<=18;a++)for(let b=0;b<=18;b++)for(let c=-1;c<10;c++){
   const runs=[];E.add(runs,a,1);E.add(runs,b,1);
   const row={runs,center:c<0?null:c};
   const out=E.step(row),ref=E.exactStep(row);
   E.assert(E.key(out.row)===E.key(ref.row)&&out.safe===ref.safe);fixed++;
 }
 for(let a=1;a<=18;a++)for(let b=0;b<=18;b++)if(a!==b)for(let c=-1;c<10;c++){
   const row={runs:[[a,1,true],[b,1,true]],center:c<0?null:c},branches=E.advance(row);partitions+=branches.length;
   for(let x=0;x<=4;x++)for(let y=0;y<=4;y++){
     const n=E.realize(row,[x,y]),ref=E.fold(n+BigInt(String(n).split("").reverse().join("")));
     // unique input chart
     const k=(Math.min(x,2)*3+Math.min(y,2));
     E.assert(E.subsets(ref.row,branches[k].row)&&ref.safe===branches[k].safe);
     parameter++;
   }
   for(const s of branches)if(E.varCount(s.row)<2)mergers++;
 }
 return {fixed,parameter,partitions,mergers};
}
function scout(E,seedRows,limit=3600){
 let nodes=[],index=new Map(),edges=0,unsafe=0,covered=0,expanded=0,peakVars=0,merged=0,roots=[];
 function insert(row){
   const k=E.shape(row),ids=index.get(k)||[];
   for(const i of ids)if(E.subsets(row,nodes[i].row)){covered++;return i}
   if(nodes.length>=limit)return -1;
   const id=nodes.length;nodes.push({row,out:null});ids.push(id);index.set(k,ids);
   peakVars=Math.max(peakVars,E.varCount(row));return id;
 }
 for(const row of seedRows)roots.push(insert(row));
 // prioritize broad families rather than point trajectories; preserve all edges.
 const queues=Array.from({length:4},()=>[]);for(const i of roots)queues[E.varCount(nodes[i].row)].push(i);
 const scheduled=new Set(roots);
 let stop="";
 while(1){
   let id=-1;for(let v=3;v>=0;v--)if(queues[v].length){id=queues[v].shift();break;}
   if(id<0)break;
   const a=nodes[id];if(a.out!==null)continue;
   if(expanded>=limit){stop="expansion budget";break;}
   const outs=E.advance(a.row);a.out=[];expanded++;
   for(const z of outs){
     edges++;
     if(!z.safe){unsafe++;a.out.push(-2);continue;}
     if(E.varCount(z.row)<E.varCount(a.row))merged++;
     const j=insert(z.row);a.out.push(j);
     if(j>=0&&!scheduled.has(j)){scheduled.add(j);queues[E.varCount(z.row)].push(j);}
   }
 }
 // Universal closure: all outgoing branches must be safe and lead to kept nodes.
 const rev=Array.from({length:nodes.length},()=>[]),dead=new Uint8Array(nodes.length),queue=[];
 for(let i=0;i<nodes.length;i++){
   const o=nodes[i].out;
   if(!o||o.some(j=>j<0)){dead[i]=1;queue.push(i)}
   if(o)for(const j of o)if(j>=0)rev[j].push(i);
 }
 for(let k=0;k<queue.length;k++)for(const i of rev[queue[k]])if(!dead[i]){dead[i]=1;queue.push(i)}
 const survivors=[];for(let i=0;i<nodes.length;i++)if(!dead[i])survivors.push(i);
 const unknownEdges=nodes.reduce((s,n)=>s+(n.out||[]).filter(x=>x===-1).length,0);
 return {summary:{nodes:nodes.length,expanded,edges,unsafe,covered,merged,peakVars,unknownEdges,survivors:survivors.length,roots,stop},certificate:survivors.length?survivors.map(i=>({id:i,...nodes[i]})):null};
}
function seedFamilies(data,E){
 return data.map(x=>{
   const runs=[];for(const [q,a] of x.endpoint.runs){
     const l=a.map(Number);E.assert(l.slice(1).every(z=>z===0||z===1)&&l.slice(1).reduce((s,z)=>s+z,0)<=1);
     E.add(runs,q,l[0],l.slice(1).some(z=>z===1));
   }
   return {runs,center:x.endpoint.center};
 });
}
if(require.main===module){const E=engine(),d=require('../affine-contact-20261231/asynchronous_birth_endpoints.json');console.log(JSON.stringify({tests:tests(E),...scout(E,seedFamilies(d,E),Number(process.argv[2]||3600))},null,2));}
module.exports={engine,tests,scout,seedFamilies};
