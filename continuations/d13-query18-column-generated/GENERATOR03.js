function generateQuery18ColumnLean(certificate,rulesSha){
"use strict";
if(certificate.status!=="RECORDED_TREE_TRANSCRIBED_PENDING_LEAN"||certificate.nodes.length!==191)throw Error("recorded certificate required");
if(rulesSha!=="dede28f4f1089fb98edfe95bd003527a1ac3b63e76df5cdd2a9aca2cc5203b10")throw Error("frozen one-column rules");
const c=certificate,records=c.records,needed=new Set();
const full=v=>(1<<(c.vars[v].max+1))-1;
function mark(id){if(needed.has(id))return;needed.add(id);const r=records[id];if(r.kind==="reduction"){const co=c.constraints[r.constraint];r.premise_proofs.forEach((p,k)=>{if(r.premises[k]!==full(co.vars[k]))mark(p);});}if(r.kind==="decision")mark(r.parent_proof);}
for(const n of c.nodes)mark(n.empty?n.empty.proof:n.split.proof);
function vals(mask){const a=[];for(let i=0;i<19;i++)if(mask&(1<<i))a.push(i);return a;}
const list=m=>"(["+vals(m).join(",")+"] : List Nat)";
const dom=(m,e)=>m===0?"False":e+" ∈ "+list(m);
function term(v){const r=c.vars[v];if(r.d<3)throw Error("unexpected shallower variable");return r.kind+" "+r.i+" "+(r.d-2);}
function bound(v){const r=c.vars[v];if(r.i>16)throw Error("terminal bound used");const projection=r.kind==="A"?".1":r.kind==="L"?".2.1":".2.2";return "((r.bounds "+r.i+" (by decide) "+(r.d-2)+")"+projection+")";}
function finite(v){return "⟨"+term(v)+",Nat.lt_succ_of_le "+bound(v)+"⟩";}
function form(type,names){
 if(type==="low"||type==="high")return "(("+names[0]+"+"+names[1]+")/10)";
 if(type==="even")return "(("+names[0]+"+"+names[1]+")%10+("+names[2]+"+"+names[3]+")%10)";
 if(type==="odd")return "(("+names[0]+"+"+names[1]+")%10+("+names[0]+"+"+names[2]+")%10)";
 throw Error("bad relation");
}
const unique=new Map(),lemmaFor={},lemmaSpecs=[];
for(const rec of records.filter(r=>needed.has(r.id)&&r.kind==="reduction")){
 const co=c.constraints[rec.constraint],key=JSON.stringify([co.type,rec.slot,rec.premises,rec.after]);let name=unique.get(key);
 if(!name){name="step_"+String(unique.size).padStart(3,"0");unique.set(key,name);lemmaSpecs.push({name,type:co.type,slot:rec.slot,premises:rec.premises,after:rec.after,vars:co.vars});}
 lemmaFor[rec.id]=name;
}
let source="import P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules\n\n/-! Kernel-checkable scalar certificates transcribed from the original191-node\nfinite proof. The492 nonempty implications use decide +kernel; ten closed\ncontradictions use direct arithmetic. No solver result, native oracle, hidden period, or physical realization is assumed. -/\nnamespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n\n";
for(const spec of lemmaSpecs){
 const count=spec.vars.length-1,names=Array.from({length:count},(_,i)=>"x"+i),expressions=[...names.map(n=>n+".val"),form(spec.type,names.map(n=>n+".val"))];
 const binders=names.map((n,i)=>"("+n+" : Fin "+(c.vars[spec.vars[i]].max+1)+")").join(" ");
 const premises=spec.premises.map((m,i)=>m===full(spec.vars[i])?null:dom(m,expressions[i])).filter(Boolean);
 let proof="  decide +kernel\n";
 if(spec.after===0){
  const hs=spec.premises.map((m,i)=>({mask:m,index:i,name:"h"+i})).filter(h=>h.mask!==full(spec.vars[h.index]));
  if(hs.length===0||hs.some(h=>h.mask===0))throw Error("nonempty contradiction hypotheses");
  proof="  intro "+[...names,...hs.map(h=>h.name)].join(" ")+"\n";
  for(let i=0;i<count;i++)if(spec.premises[i]===full(spec.vars[i]))
    proof+="  have bound"+i+" : "+names[i]+".val < "+(c.vars[spec.vars[i]].max+1)+" := "+names[i]+".isLt\n";
  proof+="  simp only [List.mem_cons, List.not_mem_nil, or_false] at "+hs.map(h=>h.name).join(" ")+"\n";
  const splits=hs.filter(h=>vals(h.mask).length>1).map(h=>"rcases "+h.name+" with "+vals(h.mask).map(()=>h.name).join(" | "));
  proof+="  "+[...splits,"omega"].join(" <;> ")+"\n";
 }
 source+="private theorem "+spec.name+" : ∀ "+binders+",\n    "+[...premises,dom(spec.after,expressions[spec.slot])].join(" →\n    ")+" := by\n"+proof+"\n";
}
source+="theorem stencil_excluded_with_highs (A L H : Nat → Nat → Nat)\n    (r : Rules A L H) (values : Values A) (inlets : Inlets L)\n    (highs : Highs H) : False := by\n";
const emit=(indent,line)=>{source+=" ".repeat(indent)+line+"\n";};
for(const rec of records.filter(r=>needed.has(r.id)&&r.kind==="initial")){
 const v=c.vars[rec.variable];emit(2,"have h"+rec.id+" : "+dom(rec.mask,term(rec.variable))+" := by");
 if(rec.reason.value!==undefined){
  if(v.d!==3)throw Error("nonboundary observation");
  const h=v.kind==="A"?"values":v.kind==="L"?"inlets":"highs",word=v.kind==="A"?"word":v.kind==="L"?"inletWord":"highWord";
  emit(4,"simpa ["+word+"] using ("+h+" ⟨"+v.i+",by decide⟩)");
 }else{emit(4,"change "+term(rec.variable)+" ∈ List.range "+(v.max+1));emit(4,"exact List.mem_range.mpr (Nat.lt_succ_of_le "+bound(rec.variable)+")");}
}
function node(id,indent){
 const n=c.nodes[id];
 for(const recId of n.reductions){if(!needed.has(recId))continue;const rec=records[recId],co=c.constraints[rec.constraint],last=co.vars.length-1;
  const depth=co.d-2;if(depth<1||depth>(co.type==="low"?5:6))throw Error("law footprint mismatch");
  emit(indent,"have h"+rec.id+" : "+dom(rec.after,term(rec.variable))+" := by");
  const parity=(co.type==="even"||co.type==="odd")?" (by decide)":"";
  emit(indent+2,"have he := r."+co.type+" "+co.i+" (by decide)"+parity+" "+depth+" (by decide) (by decide)");
  let call=lemmaFor[rec.id]+" "+co.vars.slice(0,last).map(finite).join(" ");
  for(let k=0;k<co.vars.length;k++){if(rec.premises[k]===full(co.vars[k]))continue;if(!needed.has(rec.premise_proofs[k]))throw Error("missing premise");call+=" "+(k===last?"(by simpa only [he] using h"+rec.premise_proofs[k]+")":"h"+rec.premise_proofs[k]);}
  emit(indent+2,"have hs := "+call);
  emit(indent+2,rec.slot===last&&rec.after!==0?"simpa only [he] using hs":"exact hs");
 }
 if(n.empty){emit(indent,"exact h"+n.empty.proof);return;}
 if(n.split.values.length!==2||n.split.children.length!==2)throw Error("binary recorded split required");
 const variable=n.split.variable,[a,b]=n.split.values;
 emit(indent,"have cases"+n.id+" : "+term(variable)+"="+a+" ∨ "+term(variable)+"="+b+" := by");
 emit(indent+2,"simpa only [List.mem_cons,List.not_mem_nil,or_false] using h"+n.split.proof);
 emit(indent,"rcases cases"+n.id+" with hc"+n.id+" | hc"+n.id);
 for(let j=0;j<2;j++){emit(indent,"·");const child=c.nodes[n.split.children[j]],decision=records[child.decision];if(decision.variable!==variable||decision.value!==n.split.values[j])throw Error("recorded branch identity");
  emit(indent+2,"have h"+decision.id+" : "+dom(decision.mask,term(variable))+" := by simpa using hc"+n.id);
  node(child.id,indent+2);
 }
}
node(0,2);
source+="\ntheorem stencil_excluded (A L H : Nat → Nat → Nat)\n    (r : Rules A L H) (values : Values A) (inlets : Inlets L) : False :=\n  stencil_excluded_with_highs A L H r values inlets\n    (highs_forced A L H r values)\n\n#print axioms stencil_excluded_with_highs\n#print axioms stencil_excluded\nend UniformSixRelaxationProbe.ThirteenSixEighteenTurn\n";
if(/\bsorry\b|\badmit\b|^axiom\s/m.test(source))throw Error("proof placeholder");
const audit="import P196.UniformSixRelaxationProbe.ThirteenSixEighteenExclusion\n#print axioms UniformSixRelaxationProbe.ThirteenSixEighteenTurn.stencil_excluded_with_highs\n#print axioms UniformSixRelaxationProbe.ThirteenSixEighteenTurn.stencil_excluded\n";
const base={schema:"p196-query18-column18-lean-generation-v1",status:"SOURCE_ONLY_KERNEL_CHECKS_NOT_EXECUTED",source,audit,source_module:"P196.UniformSixRelaxationProbe.ThirteenSixEighteenExclusion",rules_module:"P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules",rules_sha256:rulesSha,original_certificate_sha256:"fced53584218f76a80fa3b60bc537c990409e929a1c3a52015bd72482b8cfe25",counts:{unique_finite_step_lemmas:lemmaSpecs.length,retained_reductions:records.filter(r=>needed.has(r.id)&&r.kind==="reduction").length,retained_initial:records.filter(r=>needed.has(r.id)&&r.kind==="initial").length,recorded_nodes:191,source_characters:source.length},lemma_specs:lemmaSpecs,lemma_for_record:lemmaFor,needed_records:[...needed].sort((a,b)=>a-b),compiler_calls:0,solver_calls:0,graph_calls:0,physical_realization_claimed:false};

if(lemmaSpecs.filter(s=>s.after===0).length!==10)throw Error("ten recorded contradiction types");
if(base.counts.unique_finite_step_lemmas!==502||base.counts.retained_reductions!==2836||base.counts.retained_initial!==56)throw Error("exact recorded dependency footprint");
const prefix="P196.UniformSixRelaxationProbe.",ns="UniformSixRelaxationProbe.ThirteenSixEighteenTurn";
const first=source.indexOf("private theorem step_"),mainStart=source.indexOf("theorem stencil_excluded_with_highs");
if(first<0||mainStart<=first)throw Error("source partition boundaries");
const lemmaRegion=source.slice(first,mainStart),blocks=lemmaRegion.match(/private theorem step_[\s\S]*?(?=private theorem step_|$)/g);
if(!blocks||blocks.length!==502||blocks.join("")!==lemmaRegion)throw Error("exact finite lemma partition");
const opts="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n\n";
const sources=[];
for(let start=0;start<blocks.length;start+=64){
 const end=Math.min(start+64,blocks.length),suffix=String(sources.length).padStart(3,"0"),module=prefix+"ThirteenSixEighteenSupport.Part"+suffix;
 const names=lemmaSpecs.slice(start,end).map(s=>s.name),pub=blocks.slice(start,end).map(b=>b.replace("private theorem ","theorem ")).join("");
 const body="import "+prefix+"ThirteenSixEighteenRules\n\nnamespace "+ns+".Certificate\n"+opts+pub+names.map(n=>"#print axioms "+n+"\n").join("")+"end "+ns+".Certificate\n";
 const endpoints=names.map(n=>ns+".Certificate."+n);
 const audit="import "+module+"\n"+endpoints.map(n=>"#print axioms "+n+"\n").join("");
 sources.push({module,source:body,audit,endpoints,role:"recorded_finite_implications",range:[start,end],status:"SOURCE_ONLY_NATIVE_PENDING"});
}
let main=sources.map(s=>"import "+s.module+"\n").join("")+"\n"+source.slice(source.indexOf("/-!"),first)+"open Certificate\n\n"+source.slice(mainStart);
const ending="end "+ns+"\n",physical="\nopen Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift\nopen N228Construction N76UniformTwoCap N76PhysicalBridge\nopen SpatialFourRigidity.PeriodFree\nopen FiniteNormalizedFieldReadouts\n\ntheorem fields_excluded {M T : Nat}\n    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)\n    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)\n    (ho : ∀ u, t≤u → u≤t+17 → origin u+7≤c)\n    (values : Values (fun i d => Fields.column E (t+i) (c-d)))\n    (inlets : Inlets (fun i d => Fields.inlet E (t+i) (c-d))) : False :=\n  stencil_excluded _ _ _\n    (EvenFourSixEighteenTurn.fields_rules E h t c ht hc heven ho)\n    values inlets\n\ntheorem fields_normalized_excluded {M T : Nat}\n    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)\n    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)\n    (ho : ∀ u, t≤u → u≤t+17 → origin u+7≤c)\n    (values : Values (fun i d =>\n      normalizeCoefficient rotation (Fields.column E (t+i) (c-d))))\n    (inlets : Inlets (fun i d =>\n      normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))) : False :=\n  stencil_excluded _ _ _\n    (EvenFourSixEighteenTurn.fields_normalized_rules E h rotation t c\n      ht hc heven ho) values inlets\n\n#print axioms fields_excluded\n#print axioms fields_normalized_excluded\n";
if(!main.endsWith(ending))throw Error("main namespace boundary");
main=main.slice(0,-ending.length)+physical+ending;
const module=prefix+"ThirteenSixEighteenExclusion",endpoints=["stencil_excluded_with_highs","stencil_excluded","fields_excluded","fields_normalized_excluded"].map(n=>ns+"."+n);
const finalAudit="import "+module+"\n"+endpoints.map(n=>"#print axioms "+n+"\n").join("");
sources.push({module,source:main,audit:finalAudit,endpoints,role:"recorded_tree_exclusion_and_same_fields",status:"SOURCE_ONLY_NATIVE_PENDING"});
for(const s of sources)if(/\bsorry\b|\badmit\b|^axiom\s/m.test(s.source))throw Error("proof placeholder");
return {...base,source:main,audit:finalAudit,reference_source:source,sources,counts:{...base.counts,support_modules:8,exclusion_modules:1,source_modules:9,audited_endpoints:506,finite_lemma_partition_cap:64,main_source_characters:main.length},physical_scope:"Necessary same-field exclusion with the original origin+7 margin; no return, realization or original196 Entry is constructed."};
}