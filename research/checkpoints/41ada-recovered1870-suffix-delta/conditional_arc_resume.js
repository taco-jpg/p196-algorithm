
function finiteArcCaseResume(data,base,model,graphs,seeds,caseIds){
 const ALL=2097151, pk=JSON.stringify, index=new Map(model.vertices.map((p,i)=>[pk(p),i])), words=model.words;
 const slot=w=>w.center===null?0:w.center+1, wordMap=new Map(words.map((w,i)=>[pk([w.prefix,w.center]),i]));
 const starts=[];
 data.positives.forEach((w,i)=>starts.push([wordMap.get(pk(w)),1,["positive",i]]));
 data.negatives.forEach((w,i)=>starts.push([wordMap.get(pk(w)),0,["negative",i]]));
 const q=[[6,13],[4,11],[13],[6,10,4,4,6]],tuples=[[19,16,17,20],[20,16,17,19],[19,20,17,16],[19,16,20,10]],out=[];
 function members(x){const r=[];while(x){const b=x&-x;r.push(31-Math.clz32(b));x^=b;}return r;}
 const single=x=>x!==0&&!(x&(x-1));
 for(const ci of caseIds){
  const D=seeds[ci].domains.slice(),T=seeds[ci].transitions.map(r=>r.slice()),F=seeds[ci].finals.map(r=>r.slice()),trace=[];
  base.forEach((p,i)=>D[index.get(pk(p))]=1<<(i===7?0:i<7?i+1:i));q.forEach((p,i)=>D[index.get(pk(p))]=1<<tuples[ci][i]);
  const labels=seeds[ci].labels.map(x=>x.slice()),labelKeys=new Set(labels.map(([w,s])=>w+":"+s));let conflict=null,round=0;
  function narrow(kind,key,before,support,reason){const after=before&support;if(after!==before){trace.push({kind,key,before,after,reason});if(!after)conflict={kind,key,step:trace.length-1};}return after;}
  function term(wi,sign,reason){const w=words[wi],v=w.vertex,c=slot(w);let sup=0;for(const a of members(D[v]))if(F[a][c]&(1<<sign))sup|=1<<a;
   D[v]=narrow("vertex",v,D[v],sup,["terminal_support",wi,sign,reason,F.map(r=>r[c])]);if(conflict)return;
   if(single(D[v])){const a=31-Math.clz32(D[v]);F[a][c]=narrow("final",[a,c],F[a][c],1<<sign,["terminal_singleton",wi,sign,reason,v,D[v]]);}}
  let changed=true;
  while(changed&&!conflict){
   const before=trace.length,oldLabels=labels.length;round++;
   for(let ei=0;ei<graphs[ci].edges.length&&!conflict;ei++){const e=graphs[ci].edges[ei];for(const [u,v]of[[e.u,e.v],[e.v,e.u]]){if(single(D[u]))D[v]=narrow("vertex",v,D[v],ALL^D[u],["inequality",ei,u,D[u]]);if(conflict)break;}}
   for(let li=0;li<labels.length&&!conflict;li++){const [wi,s,r]=labels[li];term(wi,s,["label",li,r]);}
   for(let ei=0;ei<model.trie.length&&!conflict;ei++){
    const [u,c,v]=model.trie[ei];let sup=0;for(const a of members(D[u]))if(T[a][c]&D[v])sup|=1<<a;
    D[u]=narrow("vertex",u,D[u],sup,["transition_parent",ei,D[v],T.map(r=>r[c])]);if(conflict)break;
    let image=0;for(const a of members(D[u]))image|=T[a][c];
    D[v]=narrow("vertex",v,D[v],image,["transition_child",ei,D[u],T.map(r=>r[c])]);if(conflict)break;
    if(single(D[u])){const a=31-Math.clz32(D[u]);T[a][c]=narrow("transition",[a,c],T[a][c],D[v],["transition_singleton",ei,u,D[u],v,D[v]]);}
   }
   for(let ei=0;ei<model.implications.length&&!conflict;ei++){
    const [u,v]=model.implications[ei],wu=words[u],wv=words[v];let su=0,sv=0;
    for(const a of members(D[wu.vertex]))su|=F[a][slot(wu)];for(const a of members(D[wv.vertex]))sv|=F[a][slot(wv)];
    for(const [target,sign,enabled]of [[v,1,su===2],[u,0,sv===1]])if(enabled&&!labelKeys.has(target+":"+sign)){
     const premise=[ei,su,sv,D[wu.vertex],D[wv.vertex],F.map(r=>r[slot(wu)]),F.map(r=>r[slot(wv)])];labels.push([target,sign,["physical_implication",...premise]]);labelKeys.add(target+":"+sign);
    }
   }
   changed=trace.length!==before||labels.length!==oldLabels;if(round>1000)throw Error("round bound");
  }
  out.push({case:ci,assignment:tuples[ci],conflict,rounds:round,domains:D,transitions:T,finals:F,trace,labels});
 }
 return out;
}
