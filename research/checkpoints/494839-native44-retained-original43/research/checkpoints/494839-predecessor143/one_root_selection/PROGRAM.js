function selectSingleThreeRowBadRoot(d,prior,leftRows){
 const expect=(v,m)=>{if(!v)throw Error(m);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=p=>[p.V,p.K,p.x,p.y].join(","),norm=(q,c)=>{for(const x of q)c=Math.floor((x+c)/10);return c;},records=[],cache=new Map();
 const low=t=>{const r=leftRows[t%8];return norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0));};
 function lowExit(t,q){const k=t+"|"+q.join(",");if(!cache.has(k)){const x=norm(q,low(t));cache.set(k,x);records.push({phase:t,row:q,left_low:low(t),low_exit:x});}return cache.get(k);}
 const oldOK=(t,q,c,n)=>t%2===1||q.at(-1)!==9||lowExit(t,q)===c||n!==c;
 const newOK=(t,q,r,c,d,e)=>r.at(-1)!==9||lowExit(t,q)===c||d!==c||lowExit(t+1,r)!==c||e!==c;
 const index=d.parameters.findIndex(p=>key(p)==="10,1,2,7");expect(index>=0,"root missing");expect(prior.excluded_previous_survivors.some(p=>key(p)==="10,1,2,7"),"new root not excluded");
 const inv36=new Map();prior.join36.forEach((j,i)=>{expect(!inv36.has(j),"join36 injective");inv36.set(j,i);expect(same(d.early_stages.at(-1).states[i],d.common_stages[0].states[j]),"same36");});
 const chain=[...d.early_stages,...d.common_stages.slice(1).map((s,i)=>i===0?{...s,edges:s.edges.map(e=>{expect(inv36.has(e[0]),"join36 total");return[inv36.get(e[0]),e[1],e[2]];})}:s)];
 const byPhase=new Map(chain.map(s=>[s.phase,s]));
 const node=(stage,i,c)=>({index:i,carry:c,row:stage.states[i]});
 const outIndex=(stage)=>{const m=new Map();stage.edges.forEach((e,i)=>{const k=e[0]+"/"+e[1];if(!m.has(k))m.set(k,[]);m.get(k).push({edge:e,index:i});});return m;};
 let live=[node(chain[0],index,0),node(chain[0],index,1)],initial={phase:22,nodes:live,edges:[]},common=[initial],single=[];
 const target23=byPhase.get(23),outs23=outIndex(target23),map23=new Map();
 for(const n of live)for(const a of outs23.get(n.index+"/"+n.carry)||[])for(let nc=0;nc<2;nc++){
  if(!oldOK(22,n.row,n.carry,nc))continue;const k=a.edge[2]+"/"+nc;if(!map23.has(k))map23.set(k,node(target23,a.edge[2],nc));single.push({source:n.index,carry:n.carry,target:a.edge[2],following:nc,original_edge:a.index});
 }
 live=[...map23.values()];common.push({phase:23,nodes:live,edges:single});
 function block(stages,start,nodes){
  const Q=stages.get(start),R=stages.get(start+1),S=stages.get(start+2);expect(start%2===1&&Q&&R&&S,"block phases");const out1=outIndex(R),out2=outIndex(S),m=new Map(),edges=[];let rejectedOld=0,rejectedNew=0;
  for(const n of nodes)for(const a of out1.get(n.index+"/"+n.carry)||[])for(let middleCarry=0;middleCarry<2;middleCarry++){
   const ri=a.edge[2],r=R.states[ri];for(const b of out2.get(ri+"/"+middleCarry)||[])for(let finalCarry=0;finalCarry<2;finalCarry++){
    if(!oldOK(start+1,r,middleCarry,finalCarry)){rejectedOld++;continue;}
    if(!newOK(start,n.row,r,n.carry,middleCarry,finalCarry)){rejectedNew++;continue;}
    const si=b.edge[2],k=si+"/"+finalCarry;if(!m.has(k))m.set(k,node(S,si,finalCarry));
    edges.push({source:n.index,carry:n.carry,middle:ri,middle_carry:middleCarry,target:si,following:finalCarry,first_edge:a.index,second_edge:b.index});
   }
  }
  return{phase:start+2,nodes:[...m.values()],edges,rejected_old:rejectedOld,rejected_new:rejectedNew};
 }
 for(let s=23;s<=43;s+=2){const stage=block(byPhase,s,live);common.push(stage);live=stage.nodes;}
 const branches={};
 for(const tag of["A","B"]){
  const chain=tag==="A"?d.twelve_fourteen_branch:d.other45_branch,map=new Map(chain.map(s=>[s.phase,s])),start=[];
  for(const n of live){const j=prior.join45[n.index];if(j.branch!==tag)continue;expect(same(n.row,chain[0].states[j.index]),"same45");start.push(node(chain[0],j.index,n.carry));}
  const levels=[{phase:45,nodes:start,edges:[]}];let nodes=start;for(let s=45;s<=51;s+=2){const stage=block(map,s,nodes);levels.push(stage);nodes=stage.nodes;}branches[tag]=levels;
 }
 expect(branches.A.at(-1).nodes.length===0&&branches.B.at(-1).nodes.length===0,"bad root survives");
 return{schema:"P196.single-three-row-root-selection.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",root:d.parameters[index],original_root_index:index,common,branches,counts:{common_nodes:common.reduce((a,s)=>a+s.nodes.length,0),common_edges:common.reduce((a,s)=>a+s.edges.length,0),first_empty_common:common.find(s=>!s.nodes.length)?.phase??null,branch_nodes:Object.fromEntries(Object.entries(branches).map(([k,x])=>[k,x.reduce((a,s)=>a+s.nodes.length,0)])),additional_low_records:records.length},low_carry_records:records,join36:prior.join36,join45:prior.join45,normalized36_to37_source_indices:true,transition_model_calls:0,Lean_invocations:0};
}