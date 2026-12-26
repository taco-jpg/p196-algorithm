function generateDispositionData(raw,hash){
const INPUTS={"query12":{"blob":"34e51feeb460308d24487d4054d88c1c344cd030","sha256":"37bcc9f0300649e541d84b2d3bb8c0bb4e36c276331588da1dbeaab2b05d3f63","bytes":930382},"tuple":{"blob":"037f6ba5b2e6211c85397e58a3989311f5892c8c","sha256":"7bd032079849852b843ab3f0bd79a721b09edc6b2bedd122e2a3b6727d4dd543","bytes":1770643},"savedSix":{"blob":"642a5de5fa93045b2b7ec841391702f179562c58","sha256":"ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42","bytes":1412837},"base159":{"blob":"172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f","sha256":"97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df","bytes":9570},"linked":{"blob":"516770f523e3cbcaf18b43a600824b3c0092077f","sha256":"74202d160fd69f70d2403a8ff406e706340ad83b4d556b55f604d4fda481a6e8","bytes":1356314}}, need=(v,m)=>{if(!v)throw Error(m);}, same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const[k,p]of Object.entries(INPUTS)){const h=hash(raw[k]);need(h.sha256===p.sha256&&h.bytes===p.bytes,"input "+k);}
const q=JSON.parse(raw.query12),tu=JSON.parse(raw.tuple),six=JSON.parse(raw.savedSix),base=JSON.parse(raw.base159),linked=JSON.parse(raw.linked);
need(q.product_nodes===2957&&q.remaining_product_transitions===4743,"query counts");
need(tu.rows.length===2957&&six.graph.five_row_nodes.length===2911&&base.rows.length===159,"domains");
need(linked.linked_cases.length===1776&&linked.negative_case_ids.length===381,"negative domains");
need(six.graph.adjacency.length===2911&&six.graph.adjacency.reduce((n,a)=>n+a.length,0)===5453,"original arrows");
need(q.graph.adjacency.length===2957&&q.graph.adjacency.reduce((n,a)=>n+a.length,0)===4743,"retained arrows");
need(same(base.clock,[2,4,8,16,14,10]),"exact six-phase uniform clock");
const cols=["w","z","x"],neg=new Map();
for(const n of linked.negative_case_ids){const c=linked.linked_cases[n];need(c&&c.id===n&&c.supported===false&&c.parameters.length===16,"negative");const k=JSON.stringify(c.parameters);need(!neg.has(k),"unique negative");neg.set(k,n);}
for(let p=0;p<2957;p++){const r=tu.rows[p];need(r.parent===p&&Number.isInteger(r.five_id)&&r.five_id>=0&&r.five_id<2911,"origin");need(same(r.five_row,six.graph.five_row_nodes[r.five_id].path)&&r.codes.length===8,"history/components");if(p<2911)need(r.five_id===p,"canonical");}
function ports(path){
const r=path.map(i=>{need(Number.isInteger(i)&&i>=0&&i<159,"base index");return base.rows[i];});
const low=r.map(a=>[a.b,Math.floor((a.w+a.b)/10),Math.floor((a.z+Math.floor((a.w+a.b)/10))/10)]);
const high=r.slice(0,5).map(a=>{
 need(Number.isInteger(a.p)&&a.p>=0&&a.p<6,"source phase");
 const hx=Math.floor((a.x+Math.floor(base.clock[a.p]/10))/10);
 const hz=Math.floor((a.z+hx)/10);
 const hw=Math.floor((a.w+hz)/10);
 return[hw,hz,hx];
});
return{phase:r[0].p,columns:cols.map((c,k)=>[...r.map(a=>a[c]),...low.slice(0,5).map(a=>a[k]),...high.map(a=>a[k])])};
}
const short=(a,w,l)=>same(a.slice(0,6),w)&&same(a.slice(6,11),l);
const records=[],rows=[],counts={retained:0,eleven:0,sixteen:0,linked:0,monitor_pending:0};let total=0;
for(let p=0;p<2957;p++){
 const origin=tu.rows[p].five_id,entries=[],seen=new Set();
 for(const t of six.graph.adjacency[origin]){
  need(Number.isInteger(t)&&t>=0&&t<2911&&!seen.has(t),"original target");seen.add(t);total++;
  const vs=q.graph.adjacency[p].filter(v=>{need(Number.isInteger(v)&&v>=0&&v<2957,"retained target");return tu.rows[v].five_id===t;});
  need(vs.length<=1,"ambiguous original target");let e;
  if(vs.length){e={target:t,kind:"retained",argument:vs[0]};counts.retained++;}
  else{
   const pp=ports([...tu.rows[p].five_row,six.graph.five_row_nodes[t].path[4]]);
   if(pp.phase%2===0){
    for(let k=0;k<3&&!e;k++)if(short(pp.columns[k],[11,8,17,12,5,9],[0,1,0,0,1])){e={target:t,kind:"eleven",argument:k,ports:pp.columns[k]};counts.eleven++;}
    for(let k=0;k<3&&!e;k++)if(short(pp.columns[k],[11,8,17,16,14,9],[0,1,0,1,0])){e={target:t,kind:"sixteen",argument:k,ports:pp.columns[k]};counts.sixteen++;}
    for(let k=0;k<3&&!e;k++){const n=neg.get(JSON.stringify(pp.columns[k]));if(n!==undefined){e={target:t,kind:"linked",argument:k,case_id:n,ports:pp.columns[k]};counts.linked++;}}
   }
   if(!e){e={target:t,kind:"monitor",verification:"LEAN_CHECK_PENDING",source_codes:tu.rows[p].codes,incoming_base:six.graph.five_row_nodes[t].path[4]};counts.monitor_pending++;}
  }
  entries.push(e);
 }
 rows.push(entries);records.push({parent:p,origin,entries});
}
need(total<=6000&&counts.retained===4743,"coverage counts");

const entry=e=>"("+e.target+", ."+e.kind+(e.kind==="monitor"?"":" "+e.argument)+")";
function balanced(ids,leaf){if(ids.length===1)return leaf(ids[0]);const m=Math.floor(ids.length/2);return "(if n<"+ids[m]+" then "+balanced(ids.slice(0,m),leaf)+" else "+balanced(ids.slice(m),leaf)+")";}
const lines=[
"import P196.UniformSixRelaxationProbe.Query12ParentSuccessor.Checker","",
"/-! Proposed literal dispositions. Encoded advancement and fallback monitor",
"rejections remain Lean obligations. No support solver or monitor was run. -/",
"namespace UniformSixRelaxationProbe.Query12ParentSuccessor.Recorded",
"open OriginalSeedQuery12Successor Query12ParentSuccessor.Checker",
"set_option autoImplicit false","set_option Elab.async false",
"set_option maxRecDepth 20000","set_option maxHeartbeats 8000000",""
],starts=[];
for(let s=0;s<2957;s+=64){const ids=Array.from({length:Math.min(64,2957-s)},(_,i)=>s+i),name="rowChunk"+String(starts.length).padStart(3,"0");starts.push(s);
lines.push("private def "+name+" (n : Nat) : List (Original × Disposition) :=",
"  "+balanced(ids,i=>"(if n="+i+" then ["+rows[i].map(entry).join(",")+"] else [])"),"");}
lines.push("def data (p : Parent) : List (Original × Disposition) :=","  let n := p.val",
"  "+balanced(starts,s=>"rowChunk"+String(starts.indexOf(s)).padStart(3,"0")+" n"),"",
"def At (n : Nat) : Prop :=","  if h : n<2957 then RowCheck ⟨n,h⟩ (data ⟨n,h⟩) else True","",
"instance (n : Nat) : Decidable (At n) := by","  unfold At","  split <;> infer_instance","",
"def Block (b : Nat) : Prop := ∀ i : Fin 16, At (16*b+i.val)","",
"instance (b : Nat) : Decidable (Block b) := by","  unfold Block","  infer_instance","",
"#print axioms data","end UniformSixRelaxationProbe.Query12ParentSuccessor.Recorded","");
const source=lines.join("\n");
const pilot=["import P196.UniformSixRelaxationProbe.Query12ParentSuccessor.Recorded","",
"namespace UniformSixRelaxationProbe.Query12ParentSuccessor.Pilot",
"set_option autoImplicit false","set_option Elab.async false",
"set_option maxRecDepth 20000","set_option maxHeartbeats 8000000","",
"theorem first_rows : Recorded.Block 0 := by decide +kernel",
"theorem short_filter_rows : Recorded.Block 24 := by decide +kernel",
"theorem transient_tail_rows : Recorded.Block 184 := by decide +kernel","",
"#print axioms first_rows","#print axioms short_filter_rows","#print axioms transient_tail_rows",
"end UniformSixRelaxationProbe.Query12ParentSuccessor.Pilot",""].join("\n");
return{schema:"p196-query12-disposition-format-result.v1",status:"FORMATTED_PROPOSED_DISPOSITIONS_NATIVE_UNVERIFIED",inputs:INPUTS,records,
counts:{...counts,parents:2957,original_targets:total,data_chunks:starts.length,pilot_blocks:[0,24,184],pilot_actual_rows:45,pilot_padding:3},
modules:[
{module:"P196.UniformSixRelaxationProbe.Query12ParentSuccessor.Recorded",source,identity:hash(source),endpoints:["UniformSixRelaxationProbe.Query12ParentSuccessor.Recorded.data"]},
{module:"P196.UniformSixRelaxationProbe.Query12ParentSuccessor.Pilot",source:pilot,identity:hash(pilot),endpoints:["UniformSixRelaxationProbe.Query12ParentSuccessor.Pilot.first_rows","UniformSixRelaxationProbe.Query12ParentSuccessor.Pilot.short_filter_rows","UniformSixRelaxationProbe.Query12ParentSuccessor.Pilot.transient_tail_rows"]}],
activity:{formatter_invocations:1,old_formatter_invocations:0,monitor_evaluations:0,linked_support_searches:0,graph_queries:0,SCC_analyses:0,compiler_calls:0,checker_calls:0},
qualification:"One proposed witness per original outgoing target. Encoded after-state equality, monitor rejection, exact stored-negative matching and full row completeness remain Lean obligations."};
}