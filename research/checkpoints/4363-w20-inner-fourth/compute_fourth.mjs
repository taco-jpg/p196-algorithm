// Original computation plus a read-only exhaustive witness audit hook.
export function computeFourth(initial, witnessControl = null) {
  const S=[8,16,14,10,2,4], code=(y,z,x)=>361*x+19*z+y;
  const decode=a=>[a%19,Math.floor(a/19)%19,Math.floor(a/361)];
  const scalar=t=>S[t%6], carry=t=>scalar(t)>=10?1:0;
  function successors(t,src) {
    const [y,z,x]=decode(src), c=carry(t), out=new Map();
    function put(yy,zz,xx,witness) {
      if([yy,zz,xx].some(v=>v<0||v>18))throw new Error("Output bounds");
      const b=code(yy,zz,xx);if(!out.has(b))out.set(b,[]);out.get(b).push(witness);
    }
    for(let b=0;b<=1;b++){
      const a=Math.floor((y+b)/10),l=Math.floor((z+a)/10);
      const h=Math.floor((x+c)/10),k=Math.floor((z+h)/10),f=Math.floor((x+l)/10);
      if(t%2===1){
        if(f===c)put((y+b)%10+(y+k)%10,(z+a)%10+(z+h)%10,(x+l)%10+(x+c)%10,{b});
      } else if(t%4===0) {
        put((z+a)%10+(y+k)%10,(x+l)%10+(z+h)%10,(scalar(t)+f)%10+(x+c)%10,{b});
      } else if((scalar(t)+f)%10+(x+c)%10===scalar((t+1)%240)) {
        for(let v=0;v<=18;v++)for(let d=0;d<=1;d++)if(b===Math.floor((v+d)/10))
          put((y+b)%10+(v+Math.floor((y+k)/10))%10,(z+a)%10+(y+k)%10,(x+l)%10+(z+h)%10,{b,v,d});
      }
    }
    return out;
  }
  if (witnessControl) for (let p=0;p<12;p++) for (let src=0;src<6859;src++) witnessControl(p,src,successors(p,src));
  const allowed=initial.map(r=>new Set(r)),next=initial.map(r=>new Map(r.map(a=>[a,new Set()]))),
        prev=initial.map(r=>new Map(r.map(a=>[a,new Set()])));
  const edges=initial.map(()=>[]);
  for(let p=0;p<12;p++)for(const a of initial[p]){
    for(const [b,w] of successors(p,a))if(allowed[(p+1)%12].has(b)){
      next[p].get(a).add(b);prev[(p+1)%12].get(b).add(a);edges[p].push([a,b,w]);
    }
  }
  const stages=[initial.map(r=>r.slice())];
  while(true){
    const old=stages[stages.length-1],sets=old.map(r=>new Set(r));
    const fresh=old.map((row,p)=>row.filter(a=>
      [...prev[p].get(a)].some(b=>sets[(p+11)%12].has(b))&&
      [...next[p].get(a)].some(b=>sets[(p+1)%12].has(b))));
    if(JSON.stringify(fresh)===JSON.stringify(old))break;
    stages.push(fresh);
    if(stages.length>2699)throw new Error("Nonterminating trim");
  }
  const last=stages[stages.length-1],lastSets=last.map(r=>new Set(r));
  const finalEdges=edges.map((es,p)=>es.filter(([a,b])=>lastSets[p].has(a)&&lastSets[(p+1)%12].has(b)));
  return {schema:1,source_relation_sha256:"e6ce6c5857f1fcb6b11c0224853815fe18eea8f00d9c96f01f1907e802c9c6c1",
    initial,stages,edges,finalEdges,roundCounts:stages.map(ss=>ss.map(r=>r.length)),
    totalCounts:stages.map(ss=>ss.reduce((n,r)=>n+r.length,0)),
    finalPairs:last.map(r=>[...new Set(r.map(a=>Math.floor(a/19)))].sort((a,b)=>a-b)),
    finalY:last.map(r=>[...new Set(r.map(a=>a%19))].sort((a,b)=>a-b)),
    finalX:last.map(r=>[...new Set(r.map(a=>Math.floor(a/361)))].sort((a,b)=>a-b))};
}
