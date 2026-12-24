function classifyThreeTight(dict){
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
  return {status:"EXACT COMPUTATION; no Lean SCC certificate",states:N,edges:4*N,tight_edges:E,slack_distribution:slacks,components:members.length,cyclic_components:cyclic.length,cyclic_states:cyclic.reduce((s,c)=>s+c.size,0),cyclic,table_sha256:"bf7f45efc5d23736b57270d9f28b130b50eb01bcecc054a7e099615d81c8dc60",purpose:"Check whether deleting the named edge removes all tight cycles. This is a diagnostic only; the actual physical obstruction is a two-edge relation."};
}

function classifyFourTight(dict,three){
  const enc=(a,p,f,t)=>(((a-1)*19+p)*19+f)*19+t,dec=i=>[Math.floor(i/6859)+1,Math.floor(i/361)%19,Math.floor(i/19)%19,i%19],div=x=>Math.floor(x/10);
  const H=(a,p,f,t)=>2*dict.rows[dict.matrices[dict.slices[dict.outer_ids[a-1]][p]][f]][t];
  const reports=[];
  for(const [componentId,comp] of three.cyclic.entries()){
    const list=comp.members,index=new Map(list.map((v,i)=>[v,i])),N=19*list.length,adj=new Int32Array(4*N).fill(-1),indegree=new Int32Array(N);let edges=0;
    for(let j=0;j<list.length;j++){
      const [a,p,f,t]=dec(list[j]),oldH=H(a,p,f,t);
      for(let v=0;v<19;v++)for(let d=0;d<2;d++)for(let u=0;u<2;u++){
        const g=div(a+d),aa=g===0?2*a+d:a%10+1,e=div(v+u),c=div(t+e),b=div(p+div(f+c)),rt=div(f+div(p)),rv=div(t+rt),er=2*(1-g)*b+g;
        let pp,ff,tt,vv;
        if(g===0&&b===1){pp=1;ff=(p+div(f+c))%10+p%10;tt=(f+c)%10+(f+div(p))%10;vv=(t+e)%10+(t+rt)%10;}
        else if(g===0){pp=(p+div(f+c))%10+p%10;ff=(f+c)%10+(f+div(p))%10;tt=(t+e)%10+(t+rt)%10;vv=(v+u)%10+(v+rv)%10;}
        else{pp=p%10+b;ff=(p+div(f+c))%10+(f+div(p))%10;tt=(f+c)%10+(t+rt)%10;vv=(t+e)%10+(v+rv)%10;}
        const nextTriple=enc(aa,pp,ff,tt);
        if(!index.has(nextTriple)||oldH+7*g!==3*er+H(aa,pp,ff,tt))continue;
        if(vv<0||vv>18)throw Error("fourth bound");
        const from=19*j+v,to=19*index.get(nextTriple)+vv;adj[4*from+2*d+u]=to;indegree[to]++;edges++;
      }
    }
    const queue=[];for(let i=0;i<N;i++)if(indegree[i]===0)queue.push(i);
    for(let k=0;k<queue.length;k++){const x=queue[k];for(let c=0;c<4;c++){const y=adj[4*x+c];if(y>=0&&--indegree[y]===0)queue.push(y);}}
    const report={componentId,three_states:list.length,four_states:N,tight_edges:edges,removed:queue.length,acyclic:queue.length===N,remaining:N-queue.length};
    if(report.acyclic){
      const rank=new Uint32Array(N);
      for(let k=queue.length-1;k>=0;k--){const x=queue[k];for(let c=0;c<4;c++){const y=adj[4*x+c];if(y>=0)rank[x]=Math.max(rank[x],rank[y]+1);}}
      let maxRank=0;for(const v of rank)maxRank=Math.max(maxRank,v);
      report.maximum_rank=maxRank;report.rank=Array.from(rank);
    }else{
      const color=new Uint8Array(N),parent=new Int32Array(N).fill(-1),parentControl=new Uint8Array(N);let cycle=null;
      for(let s=0;s<N&&!cycle;s++)if(indegree[s]>0&&!color[s]){
        const stack=[[s,0]];color[s]=1;
        while(stack.length&&!cycle){
          const frame=stack[stack.length-1],x=frame[0];
          if(frame[1]===4){color[x]=2;stack.pop();continue;}
          const c=frame[1]++,y=adj[4*x+c];if(y<0||indegree[y]===0)continue;
          if(color[y]===0){parent[y]=x;parentControl[y]=c;color[y]=1;stack.push([y,0]);}
          else if(color[y]===1){
            const back=[[x,c,y]];let cursor=x;
            while(cursor!==y){back.push([parent[cursor],parentControl[cursor],cursor]);cursor=parent[cursor];}
            cycle=back.reverse().map(([from,control,to])=>({source:[...dec(list[Math.floor(from/19)]),from%19],outer_input:Math.floor(control/2),fifth_input:control%2,target:[...dec(list[Math.floor(to/19)]),to%19]}));
          }
        }
      }
      if(!cycle)throw Error("missing cycle");report.cycle=cycle;report.cycle_length=cycle.length;
    }
    reports.push(report);
  }
  return {status:"EXACT COMPUTATION; no Lean finite-lift certificate",projection:"All possible tight cycles project into one of the two computed three-cell tight SCCs.",scope:"Four retained front coefficients; binary fifth inlet; actual whole-word adapter remains a separate proof obligation.",table_sha256:three.table_sha256,reports};
}

if (typeof module !== "undefined") module.exports={classifyThreeTight,classifyFourTight};
if (typeof require !== "undefined" && require.main===module) {
  const fs=require("fs"),path=require("path");
  const dict=JSON.parse(fs.readFileSync(path.join(__dirname,"front_three_exact_potential_dictionary.json"),"utf8"));
  const three=classifyThreeTight(dict),four=classifyFourTight(dict,three);
  fs.writeFileSync(path.join(__dirname,"front_three_tight_scc.json"),JSON.stringify(three,null,2)+"\n");
  fs.writeFileSync(path.join(__dirname,"front_four_tight_scc.json"),JSON.stringify(four,null,2)+"\n");
  console.log(JSON.stringify({three_components:three.cyclic.map(c=>c.size),four_cycles:four.reports.map(r=>r.cycle_length)}));
}
