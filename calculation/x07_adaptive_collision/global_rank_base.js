function constructGlobalRankBase(dict){
  const N=18*19**3,H=new Uint8Array(N),adj=new Int32Array(4*N).fill(-1),head=new Int32Array(N).fill(-1),src=new Int32Array(4*N),nxt=new Int32Array(4*N);
  const enc=(a,p,f,t)=>(((a-1)*19+p)*19+f)*19+t,dec=i=>[Math.floor(i/6859)+1,Math.floor(i/361)%19,Math.floor(i/19)%19,i%19],div=x=>Math.floor(x/10);
  for(let a=1;a<=18;a++)for(let p=0;p<19;p++)for(let f=0;f<19;f++)for(let t=0;t<19;t++)H[enc(a,p,f,t)]=2*dict.rows[dict.matrices[dict.slices[dict.outer_ids[a-1]][p]][f]][t];
  let E=0;const slacks={};
  for(let a=1;a<=18;a++)for(let p=0;p<19;p++)for(let f=0;f<19;f++)for(let t=0;t<19;t++){
    const old=enc(a,p,f,t);
    for(let d=0;d<2;d++)for(let u=0;u<2;u++){
      const g=div(a+d),aa=g===0?2*a+d:a%10+1,e=div(t+u),c=div(f+e),b=div(p+c),h=div(f+div(p));
      let pp,ff,tt;
      if(g===0&&b===1){pp=1;ff=(p+c)%10+p%10;tt=(f+e)%10+(f+div(p))%10;}
      else if(g===0){pp=(p+c)%10+p%10;ff=(f+e)%10+(f+div(p))%10;tt=(t+u)%10+(t+h)%10;}
      else{pp=p%10+b;ff=(p+c)%10+(f+div(p))%10;tt=(f+e)%10+(t+h)%10;}
      const to=enc(aa,pp,ff,tt),er=2*(1-g)*b+g,slack=H[old]+7*g-3*er-H[to];
      if(slack<0)throw Error("negative slack");slacks[slack]=(slacks[slack]||0)+1;
      if(slack===0){adj[4*old+2*d+u]=to;src[E]=old;nxt[E]=head[to];head[to]=E++;}
    }
  }
  const seen=new Uint8Array(N),order=[];
  for(let s=0;s<N;s++)if(!seen[s]){
    seen[s]=1;const stack=[[s,0]];
    while(stack.length){const frame=stack[stack.length-1],v=frame[0];if(frame[1]===4){order.push(v);stack.pop();continue;}const to=adj[4*v+frame[1]++];if(to>=0&&!seen[to]){seen[to]=1;stack.push([to,0]);}}
  }
  const component=new Int32Array(N).fill(-1),members=[];
  for(let j=order.length-1;j>=0;j--){
    const start=order[j];if(component[start]>=0)continue;const id=members.length,list=[],stack=[start];component[start]=id;
    while(stack.length){const v=stack.pop();list.push(v);for(let k=head[v];k>=0;k=nxt[k])if(component[src[k]]<0){component[src[k]]=id;stack.push(src[k]);}}members.push(list);
  }
  const cyclic=[];
  for(let id=0;id<members.length;id++){
    const vs=members[id];if(vs.length===1&&![0,1,2,3].some(k=>adj[4*vs[0]+k]===vs[0]))continue;
    let internalEdges=0;const ins=new Map(vs.map(v=>[v,0]));
    for(const v of vs)for(let k=0;k<4;k++){const to=adj[4*v+k];if(to>=0&&component[to]===id){internalEdges++;ins.set(to,ins.get(to)+1);}}
    const forbidden=4*enc(1,9,18,18);let removed=0;const queue=[];
    for(const v of vs)for(let k=0;k<4;k++)if(4*v+k===forbidden){const to=adj[4*v+k];if(to>=0&&component[to]===id){ins.set(to,ins.get(to)-1);removed++;}}
    for(const v of vs)if(ins.get(v)===0)queue.push(v);
    for(let qi=0;qi<queue.length;qi++){const v=queue[qi];for(let k=0;k<4;k++){if(4*v+k===forbidden)continue;const to=adj[4*v+k];if(to>=0&&component[to]===id){ins.set(to,ins.get(to)-1);if(ins.get(to)===0)queue.push(to);}}}
    cyclic.push({size:vs.length,internal_edges:internalEdges,contains_named_fragment:vs.includes(enc(1,9,18,18))&&vs.includes(enc(2,1,9,17)),deleted_named_edge:removed,remaining_after_named_edge_delete:vs.length-queue.length,sample:vs.slice(0,8).map(dec),members:vs.sort((a,b)=>a-b)});
  }

  const maxLocal=new Uint32Array(members.length),category=new Uint8Array(N);
  cyclic.forEach((c,i)=>{maxLocal[component[c.members[0]]]=i===0?19:51;for(const v of c.members)category[v]=i+1;});
  const bases=new Uint32Array(members.length);
  for(let id=members.length-1;id>=0;id--)for(const x of members[id])for(let c=0;c<4;c++){
    const y=adj[4*x+c];if(y<0||component[y]===id)continue;
    if(component[y]<=id)throw Error("component ordering is not topological");
    bases[id]=Math.max(bases[id],bases[component[y]]+maxLocal[component[y]]+1);
  }
  const baseValues=Array.from(component,id=>bases[id]),categoryValues=Array.from(category);
  let maxGlobal=0;
  for(let i=0;i<N;i++)maxGlobal=Math.max(maxGlobal,baseValues[i]+maxLocal[component[i]]);
  for(let x=0;x<N;x++)for(let c=0;c<4;c++){
    const y=adj[4*x+c];if(y<0)continue;
    if(category[x]>0&&category[x]===category[y]){if(baseValues[x]!==baseValues[y])throw Error("internal base");}
    else if(baseValues[y]+maxLocal[component[y]]+1>baseValues[x])throw Error("base edge");
  }
  return {status:"EXACT COMPUTATION; no Lean SCC certificate",states:N,edges:4*N,tight_edges:E,slack_distribution:slacks,components:members.length,cyclic_components:cyclic.length,cyclic_states:cyclic.reduce((s,c)=>s+c.size,0),cyclic,table_sha256:"bf7f45efc5d23736b57270d9f28b130b50eb01bcecc054a7e099615d81c8dc60",baseValues,categoryValues,maximum_global_rank:maxGlobal,component_bases:cyclic.map(c=>bases[component[c.members[0]]]),purpose:"Global weighted condensation rank; computational certificate only."};
}
if (typeof module !== 'undefined') module.exports={constructGlobalRankBase};
if (typeof require !== 'undefined' && require.main===module) { const fs=require('fs'); const path=require('path'); const dict=JSON.parse(fs.readFileSync(path.join(__dirname,'front_three_exact_potential_dictionary.json'),'utf8')); const result=constructGlobalRankBase(dict); fs.writeFileSync(path.join(__dirname,'global_rank_base.json'),JSON.stringify(result)+'\n'); console.log(JSON.stringify({states:result.states,maximum_global_rank:result.maximum_global_rank,component_bases:result.component_bases})); }
