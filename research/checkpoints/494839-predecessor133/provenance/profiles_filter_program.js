function refineSavedTerminalProfiles(d,depth){
 const bad52four=["13,8,11,4","13,8,11,13","13,17,2,4"],bad52five=["13,17,11,13,8","13,17,11,13,17","13,8,11,4,9","13,17,2,4,9","13,17,11,4,9"];
 const good52six=["13,17,2,13","13,17,11,4","13,17,11,13"];
 const sixth=[
 {q48:[7,12,5,1,14],r:5,q47sixth:10,c47:0,q48sixth:0,c48five:0},
 {q48:[7,12,5,1,14],r:5,q47sixth:9,c47:1,q48sixth:9,c48five:1,c48sixth:1},
 {q48:[7,12,5,1,14],r:7,q47sixth:11,c47:0,q48sixth:2,c48five:0},
 {q48:[7,3,14,10,5],r:5,q47sixth:10,c47:0,q48sixth:0,c48five:0},
 {q48:[7,3,14,10,5],r:7,q47sixth:11,c47:0,q48sixth:2,c48five:0},
 {q48:[7,12,5,10,5],r:7,q47sixth:5,c47:0,q48sixth:11,c48five:1},
 {q48:[7,12,5,10,14],r:5,q47sixth:9,c47:1,q48sixth:0,c48five:0},
 {q48:[7,12,5,10,14],r:5,q47sixth:14,c47:0,q48sixth:9,c48five:1,c48sixth:1},
 {q48:[7,12,5,10,14],r:7,q47sixth:10,c47:1,q48sixth:2,c48five:0},
 {q48:[7,12,5,10,14],r:7,q47sixth:15,c47:0,q48sixth:11,c48five:1}
 ];
 const fifth=[[5,0,10,4,0,8],[7,0,14,8,1,17],[7,1,15,9,0,18]];
 let profiles=[];for(let si=0;si<sixth.length;si++)for(let fi=0;fi<fifth.length;fi++)if(sixth[si].r===fifth[fi][0])profiles.push({sixth:si,fifth:fi,...sixth[si],tuple:fifth[fi]});
 if(depth===1)profiles=[...new Map(profiles.map(p=>[p.q48.join(",")+"|"+p.c48five,p])).values()];
 function uncond(n,q){return !(n===50&&q.slice(0,4).join(",")==="0,17,16,4")&&!(n===52&&bad52four.includes(q.slice(0,4).join(",")))&&!(n===52&&q.length>=5&&bad52five.includes(q.slice(0,5).join(",")));}
 function state(n,q,p){if(!uncond(n,q))return false;if(!p)return n!==53||q[2]!==6;
  if(n===47&&depth===2&&q[5]!==p.q47sixth)return false;
  if(n===48&&(q.slice(0,5).join(",")!==p.q48.join(",")||(depth===2&&q[5]!==p.q48sixth)))return false;
  if(n===49&&(q.slice(0,4).join(",")!=="10,8,6,6"||(depth===2&&q[4]!==p.r)))return false;
  if(n===50&&depth===2&&q[4]!==p.tuple[2])return false;
  if(n===51&&depth===2&&q[4]!==p.tuple[3])return false;
  if(n===52&&(!good52six.includes(q.slice(0,4).join(","))||(depth===2&&q[4]!==p.tuple[5])))return false;
  if(n===53&&(q[2]!==6||(depth===2&&q[3]!==12+p.tuple[1])))return false;return true;
 }
 function carry(s,c,p){if(!p)return true;if(s===47&&depth===2)return c===p.c47;if(s===48)return depth===1?c===p.c48five:p.c48sixth===undefined||c===p.c48sixth;if(s===49&&depth===2)return c===p.tuple[1];if(s===51&&depth===2)return c===p.tuple[4];return true;}
 function pull(parent,p){let ids=parent[0].states.map((_,i)=>i),prev=new Map(ids.map((i,j)=>[i,j]));const out=[{phase:45,states:parent[0].states,parent_indices:ids,edges:[]}];for(let j=1;j<parent.length;j++){const old=parent[j],es=old.edges.filter(e=>prev.has(e[0])&&state(old.phase,old.states[e[2]],p)&&carry(old.phase-1,e[1],p)),next=[...new Set(es.map(e=>e[2]))].sort((a,b)=>a-b),ix=new Map(next.map((i,j)=>[i,j]));out.push({phase:old.phase,states:next.map(i=>old.states[i]),parent_indices:next,edges:es.map(([i,c,k])=>[prev.get(i),c,ix.get(k)])});prev=ix;}return out;}
 function back(stages,terminal){let alive=new Set(terminal??stages.at(-1).states.map((_,i)=>i));const out=[{phase:stages.at(-1).phase,indices:[...alive].sort((a,b)=>a-b)}];for(let j=stages.length-1;j>0;j--){alive=new Set(stages[j].edges.filter(e=>alive.has(e[2])).map(e=>e[0]));out.push({phase:stages[j-1].phase,indices:[...alive].sort((a,b)=>a-b)});}return out.reverse();}
 const branches=[{name:"twelve_fourteen_not_six",parent:"twelve_fourteen_branch",profile:null},{name:"other_not_six",parent:"other45_branch",profile:null},...profiles.map((p,i)=>({name:"other_six_profile_"+i,parent:"other45_branch",profile:p}))].map(b=>{const stages=pull(d[b.parent],b.profile);return{...b,stages,backward:back(stages)};});
 const alive45=new Set();for(const b of branches)for(const i of b.backward[0].indices)alive45.add(d[b.parent][0].original_indices[b.stages[0].parent_indices[i]]);
 const common=d.common_stages,last=common.at(-1),bc=back(common,last.original_indices.flatMap((v,i)=>alive45.has(v)?[i]:[]));
 const alive36=new Set(bc[0].indices.map(i=>common[0].original_indices[i])),be=back(d.early_stages,d.at36_mapping_to_saved.flatMap((v,i)=>alive36.has(v)?[i]:[])),alive22=new Set(be[0].indices),seedIndex=new Map(d.early_stages[0].states.map((q,i)=>[q.join(","),i]));
 const survivors=d.parameters.filter(p=>alive22.has(seedIndex.get(p.row.join(",")))),uniq=xs=>[...new Map(xs.map(x=>[x.join(","),x])).values()];
 return{schema:"p196-saved-terminal-profile-refinement-v1",status:"SAVED_DATA_FILTER_NOT_LEAN",depth,source_guards:{bad52four,bad52five,good52six,sixth,fifth},profiles,branches,backward:{common:bc,early:be},surviving_parameters:survivors,surviving_pairs:uniq(survivors.map(p=>[p.V,p.K])),surviving_triples:uniq(survivors.map(p=>[p.V,p.K,p.x])),phase36_parents:uniq(bc[0].indices.map(i=>common[0].states[i].slice(0,7))),counts:{input_parameters:d.parameters.length,survivors:survivors.length,triples:uniq(survivors.map(p=>[p.V,p.K,p.x])).length,pairs:uniq(survivors.map(p=>[p.V,p.K])).length,profiles:profiles.length,branches:branches.length,branch_rows:branches.reduce((a,b)=>a+b.stages.reduce((s,x)=>s+x.states.length,0),0),branch_edges:branches.reduce((a,b)=>a+b.stages.reduce((s,x)=>s+x.edges.length,0),0)},new_model_calls:0,Lean_invocations:0};
}