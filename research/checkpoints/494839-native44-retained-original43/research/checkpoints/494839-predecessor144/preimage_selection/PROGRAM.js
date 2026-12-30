function selectIncoming21BadRoot(d,prior,leftRows,preimages,knownRows){
 const expect=(v,m)=>{if(!v)throw Error(m);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=p=>[p.V,p.K,p.x,p.y].join(","),norm=(q,c)=>{for(const x of q)c=Math.floor((x+c)/10);return c;},records=[],cache=new Map();
 const low=t=>{const r=leftRows[t%8];return norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0));};
 function lowExit(t,q){const k=t+"|"+q.join(",");if(!cache.has(k)){const x=norm(q,low(t));cache.set(k,x);records.push({phase:t,row:q,left_low:low(t),low_exit:x});}return cache.get(k);}
 const oldOK=(t,q,c,n)=>t%2===1||q.at(-1)!==9||lowExit(t,q)===c||n!==c;
 const newOK=(t,q,r,c,d,e)=>r.at(-1)!==9||lowExit(t,q)===c||d!==c||lowExit(t+1,r)!==c||e!==c;
 const index=d.parameters.findIndex(p=>key(p)==="10,1,6,9");expect(index>=0,"root missing");expect(preimages.length===1,"unique retained preimage");const pre=preimages[0];expect(pre.V===10&&pre.a===12&&pre.d===14&&pre.c21===0&&pre.row22_index===index,"exact preimage");
 const inv36=new Map();prior.join36.forEach((j,i)=>{expect(!inv36.has(j),"join36 injective");inv36.set(j,i);expect(same(d.early_stages.at(-1).states[i],d.common_stages[0].states[j]),"same36");});
 const chain=[...d.early_stages,...d.common_stages.slice(1).map((s,i)=>i===0?{...s,edges:s.edges.map(e=>{expect(inv36.has(e[0]),"join36 total");return[inv36.get(e[0]),e[1],e[2]];})}:s)];
 const byPhase=new Map(chain.map(s=>[s.phase,s]));
 const node=(stage,i,c)=>({index:i,carry:c,row:stage.states[i]});
 const outIndex=(stage)=>{const m=new Map();stage.edges.forEach((e,i)=>{const k=e[0]+"/"+e[1];if(!m.has(k))m.set(k,[]);m.get(k).push({edge:e,index:i});});return m;};
 const initial={phase:21,nodes:[{index:0,carry:0,row:pre.row21}],edges:[]},common=[initial],first=[];
 const target23=byPhase.get(23),outs23=outIndex(target23),map23=new Map(),root22=d.parameters[index].row;
 for(let c22=0;c22<2;c22++)for(const a of outs23.get(index+"/"+c22)||[])for(let c23=0;c23<2;c23++){
  if(!oldOK(22,root22,c22,c23)||!newOK(21,pre.row21,root22,0,c22,c23))continue;
  const k=a.edge[2]+"/"+c23;if(!map23.has(k))map23.set(k,node(target23,a.edge[2],c23));
  first.push({source:0,carry:0,middle:index,middle_carry:c22,target:a.edge[2],following:c23,first_edge:"RETAINED_INCOMING21_RAW",second_edge:a.index});
 }
 let live=[...map23.values()];common.push({phase:23,nodes:live,edges:first});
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
 return{schema:"P196.incoming21-single-root-selection.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",root:d.parameters[index],source21:pre.row21,source21_carry:0,original_root_index:index,common,branches,counts:{common_nodes:common.reduce((a,s)=>a+s.nodes.length,0),common_edges:common.reduce((a,s)=>a+s.edges.length,0),first_empty_common:common.find(s=>!s.nodes.length)?.phase??null,branch_nodes:Object.fromEntries(Object.entries(branches).map(([k,x])=>[k,x.reduce((a,s)=>a+s.nodes.length,0)])),additional_low_records:records.length},low_carry_records:records,join36:prior.join36,join45:prior.join45,normalized36_to37_source_indices:true,known_tail_coverage:[...common,...branches.B.slice(1)].map(s=>{const sets=(knownRows[s.phase]||[[],[]]).map(qs=>new Set(qs.map(q=>q.join(','))));const covered=s.nodes.filter(n=>sets[n.carry].has(n.row.join(','))).length;return{phase:s.phase,nodes:s.nodes.length,covered,all_covered:s.nodes.length>0&&covered===s.nodes.length};}),source21_raw_recomputed:false,transition_model_calls:0,Lean_invocations:0};
}