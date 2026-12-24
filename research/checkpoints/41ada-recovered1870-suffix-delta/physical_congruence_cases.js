
function physicalCongruenceCases(data,base,newHeads){
 const wk=w=>JSON.stringify(w),pk=p=>JSON.stringify(p),newSet=new Set(newHeads.map(r=>wk(r.fold)));
 const vs=[],vi=new Map(),trie=[],words=[],wi=new Map(),imp=[];
 function vertex(p){const k=pk(p);if(vi.has(k))return vi.get(k);const i=vs.length;vs.push(p.slice());vi.set(k,i);if(p.length)trie.push([vertex(p.slice(0,-1)),p[p.length-1],i]);return i;}
 function word(w){const k=wk(w);if(wi.has(k))return wi.get(k);const i=words.length;words.push({prefix:w[0],center:w[1],vertex:vertex(w[0])});wi.set(k,i);return i;}
 data.positives.forEach(word);data.negatives.forEach(word);
 data.implications.forEach(([a,b])=>imp.push([word(a),word(b)]));
 base.forEach(vertex);const queries=[[6,13],[4,11],[13],[6,10,4,4,6]];queries.forEach(vertex);
 const tuples=[[19,16,17,20],[20,16,17,19],[19,20,17,16],[19,16,20,10]],results=[];
 for(let ci=0;ci<4;ci++){
  const par=vs.map((_,i)=>i),eq=[],fixed=new Map();
  function root(x){while(par[x]!==x){par[x]=par[par[x]];x=par[x];}return x;}
  function merge(a,b,reason){a=root(a);b=root(b);if(a===b)return false;par[b]=a;eq.push({left:a,right:b,reason});return true;}
  base.forEach((p,i)=>fixed.set(i===7?0:i<7?i+1:i,vertex(p)));
  queries.forEach((p,q)=>{const v=vertex(p),a=tuples[ci][q];if(fixed.has(a))merge(v,fixed.get(a),["case",q,a]);else fixed.set(a,v);});
  let changed=true;
  while(changed){changed=false;const t=new Map();for(let i=0;i<trie.length;i++){const [u,c,v]=trie[i],k=root(u)+":"+c;if(t.has(k)){const j=t.get(k);if(merge(v,trie[j][2],["determinism",i,j])){changed=true;break;}}else t.set(k,i);}}
  const keys=words.map(w=>root(w.vertex)+":"+String(w.center)),forward=new Map(),reverse=new Map();
  function append(map,k,v){if(!map.has(k))map.set(k,[]);map.get(k).push(v);}
  imp.forEach(([a,b],i)=>{append(forward,keys[a],[keys[b],i]);append(reverse,keys[b],[keys[a],i]);});
  const state=new Map(),trace=[],queue=[];let conflict=null;
  function assign(k,sign,reason){const other=state.get(k);if(other&&other.sign!==sign){trace.push({key:k,sign,reason});conflict={existing:other.step,opposite:trace.length-1};return;}if(other)return;const step=trace.length;trace.push({key:k,sign,reason});state.set(k,{sign,step});queue.push(step);}
  data.positives.forEach((w,i)=>assign(keys[wi.get(wk(w))],1,["positive",i]));
  data.negatives.forEach((w,i)=>assign(keys[wi.get(wk(w))],0,["negative",i,newSet.has(wk(w))]));
  for(let cursor=0;cursor<queue.length&&!conflict;cursor++){
   const step=queue[cursor],row=trace[step],list=(row.sign?forward:reverse).get(row.key)||[];
   for(const [target,edge]of list){assign(target,row.sign,["physical_implication",edge,step]);if(conflict)break;}
  }
  results.push({case:ci,assignment:tuples[ci],conflict,equalities:eq,label_trace:trace,forced_slots:state.size});
 }
 return{vertices:vs,trie,words,implications:imp,results};
}

