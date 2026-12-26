function reviewStructure(data,flat) {
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);let assertions=0;
 const ck=(p,m)=>{assertions++;if(!p)throw Error(m);};
 const stages=new Map(flat.map(s=>[s.phase,s])),levels=[],slotsReport=[];
 ck(data.source_phase===22&&data.first_empty_phase===45&&data.levels.length===24,"scope22..45");
 for(let ix=0;ix<data.levels.length;ix++){
  const L=data.levels[ix],old=stages.get(L.phase),seen=new Set();
  ck(L.phase===22+ix&&!!old,"contiguous stage");
  for(const n of L.nodes){
   ck(Number.isInteger(n.old_index)&&n.old_index>=0&&n.old_index<old.states.length,"old index");
   ck(Number.isInteger(n.extra)&&0<=n.extra&&n.extra<=18,"extra alphabet");
   ck(eq(n.row,old.states[n.old_index].concat([n.extra])),"exact prefix extension");
   const k=JSON.stringify(n.row);ck(!seen.has(k),"unique row");seen.add(k);
  }
  levels.push({phase:L.phase,nodes:L.nodes.length,oldWidth:old.states[0]?.length??null,extendedWidth:L.nodes[0]?.row.length??null});
 }
 ck(data.levels[0].nodes.length===19&&data.levels[0].nodes.every((n,i)=>n.extra===i&&eq(n.row,data.seed.concat([i]))),"all19 initial extensions");
 let selected=0,rejected=0,total=0;
 for(let ix=0;ix<23;ix++){
  const L=data.levels[ix],N=data.levels[ix+1],old=stages.get(N.phase),map=new Map(),slots=new Set(),incoming=new Set();
  old.edges.forEach((e,j)=>{const k=e[0]+"/"+e[1];ck(!map.has(k),"old determinism");map.set(k,j);});
  for(const e of N.edges){
   ck(Number.isInteger(e.source)&&0<=e.source&&e.source<L.nodes.length,"source");
   ck((e.eta===0||e.eta===1)&&(e.old_carry===0||e.old_carry===1),"carry bits");
   ck(Number.isInteger(e.target)&&0<=e.target&&e.target<N.nodes.length,"target");
   const a=L.nodes[e.source],b=N.nodes[e.target],r=old.edges[e.old_edge];
   ck(!!r&&r[0]===a.old_index&&r[1]===e.old_carry&&r[2]===b.old_index,"original edge reference");
   ck(b.row.length===a.row.length-(L.phase%4===0?1:0),"exact moving depth");
   const k=e.source+"/"+e.eta;ck(!slots.has(k),"unique slot");slots.add(k);incoming.add(e.target);selected++;
  }
  const rs=data.rejected.filter(r=>r.phase===L.phase);
  for(const r of rs){
   ck(Number.isInteger(r.source)&&0<=r.source&&r.source<L.nodes.length,"rejected source");
   ck((r.eta===0||r.eta===1)&&(r.old_carry===0||r.old_carry===1),"rejected bits");
   ck(r.reason==="saved_prefix_edge_absent"&&!map.has(L.nodes[r.source].old_index+"/"+r.old_carry),"old absence");
   const k=r.source+"/"+r.eta;ck(!slots.has(k),"disjoint slot");slots.add(k);rejected++;
  }
  for(let i=0;i<L.nodes.length;i++)for(let c=0;c<2;c++)ck(slots.has(i+"/"+c),"complete source/carry slots");
  ck(slots.size===2*L.nodes.length&&incoming.size===N.nodes.length,"complete slots/targets");
  ck(rs.length===0||L.phase===44,"only44 omissions");total+=slots.size;
  slotsReport.push({phase:L.phase,source:L.nodes.length,selected:N.edges.length,rejected:rs.length,complete:true});
 }
 ck(selected===13470&&rejected===4326&&total===17796,"counts");
 ck(data.levels[23].nodes.length===0,"empty45");
 return {schema:"p196-next-column-structure-review-v1",status:"PASS_STATIC_REFERENCES",assertions,levels,slotsReport,counts:{nodes:levels.reduce((s,l)=>s+l.nodes,0),selected,rejected,total},subjectFormulaEvaluations:0,qualification:"Recorded absence is not a proof premise. The new full treeStepClaim obligations must certify every actual guarded successor."};
}