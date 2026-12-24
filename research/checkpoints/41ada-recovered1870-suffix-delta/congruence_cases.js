
function congruenceCases(data,base,newHeads){
 const key=p=>JSON.stringify(p), words=[];
 const newSet=new Set(newHeads.map(r=>JSON.stringify(r.fold)));
 data.positives.forEach((w,i)=>words.push({prefix:w[0],center:w[1],sign:1,index:i,isNew:false}));
 data.negatives.forEach((w,i)=>words.push({prefix:w[0],center:w[1],sign:0,index:i,isNew:newSet.has(JSON.stringify(w))}));
 const vs=[],index=new Map(),edges=[];
 function add(p){const k=key(p);if(index.has(k))return index.get(k);const i=vs.length;vs.push(p.slice());index.set(k,i);if(p.length){const u=add(p.slice(0,-1));edges.push([u,p[p.length-1],i]);}return i;}
 words.forEach(w=>w.vertex=add(w.prefix));base.forEach(add);
 const queries=[[6,13],[4,11],[13],[6,10,4,4,6]];queries.forEach(add);
 const tuples=[[19,16,17,20],[20,16,17,19],[19,20,17,16],[19,16,20,10]],results=[];
 for(let ci=0;ci<tuples.length;ci++){
  const par=vs.map((_,i)=>i),trace=[],fixed=new Map();
  function find(a){while(par[a]!==a){par[a]=par[par[a]];a=par[a];}return a;}
  function merge(a,b,reason){a=find(a);b=find(b);if(a===b)return false;par[b]=a;trace.push({left:a,right:b,reason});return true;}
  base.forEach((p,i)=>fixed.set(i===7?0:i<7?i+1:i,index.get(key(p))));
  queries.forEach((p,qi)=>{const a=index.get(key(p)),label=tuples[ci][qi];if(fixed.has(label))merge(a,fixed.get(label),{kind:"case_assignment",query:qi,label});else fixed.set(label,a);});
  let changed=true,conflict=null,round=0;
  while(changed&&!conflict){
   changed=false;round++;
   const table=new Map();
   for(let ei=0;ei<edges.length;ei++){const [u,c,v]=edges[ei],k=find(u)+":"+c;if(table.has(k)){const prev=table.get(k);if(merge(v,edges[prev][2],{kind:"determinism",left_edge:ei,right_edge:prev})){changed=true;break;}}else table.set(k,ei);}
   const labels=new Map();
   for(const [label,v] of fixed){const r=find(v);if(labels.has(r)&&labels.get(r)!==label){conflict={kind:"different_fixed_labels",left:labels.get(r),right:label};break;}labels.set(r,label);}
   const terminals=new Map();
   for(let wi=0;wi<words.length&&!conflict;wi++){const w=words[wi],k=find(w.vertex)+":"+String(w.center);if(terminals.has(k)){const j=terminals.get(k);if(words[j].sign!==w.sign){conflict={kind:"opposite_terminals",left_word:j,right_word:wi,left:words[j],right:w};break;}}else terminals.set(k,wi);}
  }
  results.push({case:ci,assignment:tuples[ci],conflict,rounds:round,merges:trace.length,trace});
 }
 return {vertices:vs,edges,words,results};
}
