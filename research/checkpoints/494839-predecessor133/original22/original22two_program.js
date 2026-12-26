function original22TwoCoefficients(M,saved,first){
 const pairs=[[5,1],[6,0],[9,1],[10,0],[10,1],[11,0],[14,1],[15,0],[15,1]];
 const cmp=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const uniq=qs=>[...new Map(qs.map(q=>[q.join(","),q])).values()].sort(cmp);
 const parameters=[];for(const p of first.surviving_parameters)for(let y=0;y<=18;y++)parameters.push({V:p.V,K:p.K,x:p.x,y,row:[...p.row,y]});
 let states=uniq(parameters.map(p=>p.row)),calls=0;const early=[{phase:22,states,edges:[]}];
 for(let s=22;s<36;s++){const candidates=[],raw=[];for(let i=0;i<states.length;i++)for(let c=0;c<2;c++){calls++;const q=M.next(s,states[i],c);if(!q||!M.headDomain(s+1).includes(q[0])||(s+1===27&&q.slice(0,7).join(",")!=="14,13,6,4,6,5,2")||(s+1===36&&q[4]!==13))continue;candidates.push(q);raw.push([i,c,q.join(",")]);}states=uniq(candidates);const ix=new Map(states.map((q,i)=>[q.join(","),i]));early.push({phase:s+1,states,edges:raw.map(([i,c,k])=>[i,c,ix.get(k)])});}
 const old=new Map(saved.stages.map(st=>[st.phase,st]));const original36=new Map(old.get(36).states.map((q,i)=>[q.join(","),i]));const toSaved36=states.map(q=>original36.get(q.join(",")));
 if(toSaved36.some(i=>i===undefined))throw Error("New phase36 row outside saved23826 two-cell universe");
 function pull(start,end,indices,guard){
  let ids=[...new Set(indices)].sort((a,b)=>a-b),previous=new Map(ids.map((i,j)=>[i,j]));const out=[{phase:start,states:ids.map(i=>old.get(start).states[i]),original_indices:ids,edges:[]}];
  for(let n=start+1;n<=end;n++){const st=old.get(n),es=st.edges.filter(e=>previous.has(e[0])&&guard(n,st.states[e[2]])),next=[...new Set(es.map(e=>e[2]))].sort((a,b)=>a-b),ix=new Map(next.map((i,j)=>[i,j]));out.push({phase:n,states:next.map(i=>st.states[i]),original_indices:next,edges:es.map(([i,c,j])=>[previous.get(i),c,ix.get(j)])});previous=ix;}return out;
 }
 const common=pull(36,45,toSaved36,(n,q)=>n!==45||q.slice(0,4).join(",")!=="4,5,10,9");
 const last=common[common.length-1],a=[],b=[];for(let i=0;i<last.states.length;i++)(last.states[i].slice(0,4).join(",")==="4,5,12,14"?a:b).push(last.original_indices[i]);
 const branchA=pull(45,53,a,(n,q)=>(n!==49||["10,8,8","10,8,9"].includes(q.slice(0,3).join(",")))&&(n!==53||q[2]!==6));
 const branchB=pull(45,53,b,()=>true);
 function back(stages,terminal){let alive=new Set(terminal??stages.at(-1).states.map((_,i)=>i));const out=[{phase:stages.at(-1).phase,indices:[...alive].sort((a,b)=>a-b)}];for(let i=stages.length-1;i>0;i--){alive=new Set(stages[i].edges.filter(e=>alive.has(e[2])).map(e=>e[0]));out.push({phase:stages[i-1].phase,indices:[...alive].sort((a,b)=>a-b)});}return out.reverse();}
 const backA=back(branchA),backB=back(branchB),allowed45=new Set([...backA[0].indices.map(i=>branchA[0].original_indices[i]),...backB[0].indices.map(i=>branchB[0].original_indices[i])]);
 const backCommon=back(common,last.original_indices.flatMap((v,i)=>allowed45.has(v)?[i]:[])),allowed36=new Set(backCommon[0].indices.map(i=>common[0].original_indices[i]));
 const backEarly=back(early,toSaved36.flatMap((v,i)=>allowed36.has(v)?[i]:[])),alive22=new Set(backEarly[0].indices),seedMap=new Map(early[0].states.map((q,i)=>[q.join(","),i]));
 const surviving=parameters.filter(p=>alive22.has(seedMap.get(p.row.join(","))));
 return{schema:"p196-original22-two-coefficient-data-v1",status:"COMPUTATIONAL_EVIDENCE_NOT_LEAN",pairs,parameters,early_stages:early,at36_mapping_to_saved:toSaved36,common_stages:common,twelve_fourteen_branch:branchA,other45_branch:branchB,backward:{early:backEarly,common:backCommon,twelve_fourteen:backA,other45:backB},surviving_parameters:surviving,surviving_pairs:uniq(surviving.map(p=>[p.V,p.K])),counts:{parameters:parameters.length,new_model_calls:calls,new_model_phases:[22,35],saved_edge_reuse_phases:[36,52],early_rows:early.reduce((s,x)=>s+x.states.length,0),early_edges:early.reduce((s,x)=>s+x.edges.length,0),common_rows:common.reduce((s,x)=>s+x.states.length,0),common_edges:common.reduce((s,x)=>s+x.edges.length,0),twelve_fourteen_terminal53:branchA.at(-1).states.length,other_terminal53:branchB.at(-1).states.length,surviving_parameters:surviving.length,surviving_pairs:uniq(surviving.map(p=>[p.V,p.K])).length},prior171_to79_restriction_required:true,width_lower_bound_required:12,no_phase36_fifteen_premise:true,conditional45_origin_preserved:true,Lean_invocations:0};
}