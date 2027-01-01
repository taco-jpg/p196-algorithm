// Exact independent-run contact renewal with sound generalization and graph verifier.
const {engine,seedFamilies}=require('./contact_transducer.js');
function verify(E,nodes){
 const m=new Map(nodes.map(n=>[n.id,n]));E.assert(nodes.length>0&&m.size===nodes.length,"invalid node set");
 let checked=0;
 for(const n of nodes){
   E.assert(n.row.runs.length>0&&n.row.runs[0][0]>0);
   for(let i=0;i<n.row.runs.length;i++){const [q,k,v]=n.row.runs[i];E.assert(Number.isSafeInteger(k)&&k>0&&Number.isInteger(q)&&q>=0&&q<=18&&typeof v==="boolean");if(i)E.assert(n.row.runs[i-1][0]!==q);}
   const images=E.advance(n.row);E.assert(n.out.length===images.length,"incomplete contact partition");
   for(let i=0;i<images.length;i++){
     const z=images[i],target=m.get(n.out[i]);E.assert(z.safe&&target&&E.subsets(z.row,target.row),"unsafe, missing, or incorrect edge");checked++;
   }
 }
 return checked;
}
function rechargeScout(E,seeds,c){
 let nodes=[],index=new Map(),queues=Array.from({length:c.maxVars+1},()=>[]),roots=[];
 let edges=0,unsafe=0,covered=0,promotions=0,broadened=0,rankGainEdges=0,rankDropEdges=0,realMergers=0,unknown=0,peakVars=0;
 function include(row){for(const i of index.get(E.shape(row))||[])if(E.subsets(row,nodes[i].row)){covered++;return i;}return -1;}
 function insert(row){
   let j=include(row);if(j>=0)return j;if(nodes.length>=c.limit)return -1;
   const r={center:row.center,runs:row.runs.map(a=>[...a])};
   const isStock=q=>q===0||q===9||q===18;
   const cs=r.runs.map(([q,n,v],i)=>({q,n,v,i})).filter(a=>isStock(a.q)&&!a.v&&a.n>=c.threshold).sort((a,b)=>b.n-a.n||a.i-b.i);
   for(const a of cs.slice(0,Math.max(0,c.maxVars-E.varCount(r)))){r.runs[a.i][2]=true;promotions++;}
   for(const a of r.runs)if(a[2]&&isStock(a[0])&&a[1]>c.floor){a[1]=c.floor;broadened++;}
   E.assert(E.subsets(row,r));j=include(r);if(j>=0)return j;
   j=nodes.length;nodes.push({id:j,row:r,out:null});const k=E.shape(r);if(!index.has(k))index.set(k,[]);index.get(k).push(j);
   const v=E.varCount(r);peakVars=Math.max(peakVars,v);queues[v].push(j);return j;
 }
 for(const row of seeds)roots.push(insert(row));
 while(1){
   let id=-1;
   if(c.order==="fifo"){for(const q of queues)if(q.length&&(id<0||q[0]<id))id=q[0];if(id>=0)queues[E.varCount(nodes[id].row)].shift();}
   else if(c.order==="contact"){for(let v=1;v<=c.maxVars;v++)if(queues[v].length){id=queues[v].shift();break;}if(id<0&&queues[0].length)id=queues[0].shift();}
   else for(let v=c.maxVars;v>=0;v--)if(queues[v].length){id=queues[v].shift();break;}
   if(id<0)break;
   const a=nodes[id];a.out=[];
   for(const sub of E.split(a.row)){
     const z=E.step(sub);edges++;if(E.varCount(sub)>E.varCount(z.row))realMergers++;
     if(!z.safe){unsafe++;a.out.push(-2);continue;}
     if(E.varCount(z.row)<E.varCount(a.row))rankDropEdges++;
     const j=insert(z.row);if(j<0)unknown++;else if(E.varCount(nodes[j].row)>E.varCount(z.row))rankGainEdges++;
     a.out.push(j);
   }
 }
 const rev=Array.from({length:nodes.length},()=>[]),dead=new Uint8Array(nodes.length),q=[];
 for(const n of nodes){if(!n.out||n.out.some(j=>j<0)){dead[n.id]=1;q.push(n.id);}if(n.out)for(const j of n.out)if(j>=0)rev[j].push(n.id);}
 for(let k=0;k<q.length;k++)for(const i of rev[q[k]])if(!dead[i]){dead[i]=1;q.push(i);}
 const cert=nodes.filter(n=>!dead[n.id]);return {config:c,nodes:nodes.length,edges,unsafe,covered,promotions,broadened,rankGainEdges,rankDropEdges,realMergers,unknown,peakVars,survivors:cert.length,checked:cert.length?verify(E,cert):0,roots,certificate:cert};
}
const configs=[{"threshold":16,"floor":16,"maxVars":4,"limit":4200,"order":"rank"},{"threshold":32,"floor":24,"maxVars":4,"limit":4200,"order":"rank"},{"threshold":12,"floor":12,"maxVars":5,"limit":4200,"order":"rank"},{"threshold":12,"floor":12,"maxVars":5,"limit":4200,"order":"contact"}];
if(require.main===module){const E=engine(),data=require('../affine-contact-20261231/asynchronous_birth_endpoints.json');for(const x of data){const c=Array(x.endpoint.runs[0][1].length-1).fill(0);for(const [,a] of x.endpoint.runs)for(let j=0;j<c.length;j++)c[j]+=Number(a[j+1]);E.assert(c.every(v=>v===1));}for(const c of configs)console.log(JSON.stringify(rechargeScout(E,seedFamilies(data,E),c)));}
module.exports={verify,rechargeScout};
