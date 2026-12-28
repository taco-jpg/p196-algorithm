"use strict";
function observeFSixteenSource436(input,U) {
 const observations=[];
 const body=r=>input.pool[input.roles[r]].body;
 const data=r=>JSON.parse(body(r));
 const norm=s=>s.replace(/\s+/g," ").trim();
 function check(id,topic,run){
  try{observations.push({id,topic,pass:!!run()});}
  catch(e){observations.push({id,topic,pass:false,error:String(e&&e.message||e)});}
 }
 const s=body("source"),a=body("audit"),m=data("map"),prep=data("preparation_result"),p=data("projection");
 const c=body("certificate_api"),f=body("fast_inverse"),e=body("earlier_cuts");
 const header=(name)=>{
  const at=s.indexOf("theorem "+name+" ");
  const alt=s.indexOf("theorem "+name+" :");
  const i=at>=0?at:alt;
  if(i<0)throw Error("Missing public declaration "+name);
  const start=i+("theorem "+name).length,end=s.indexOf(" := by",start);
  if(end<0)throw Error("Missing public proof boundary "+name);
  return norm(s.slice(start,end));
 };
 check("01","Exact selected bodies",()=>["source","audit"].every(r=>{
  const x=input.pool[input.roles[r]],i=U.rawIdentity(U.utf8Encode(x.body,33554432));
  return i.computed_git_blob===input.roles[r]&&i.bytes===x.bytes&&i.sha256===x.sha256;
 }));
 check("02","Canonical imports and safe source",()=>s.startsWith("import P196.Agent104P620Witness.FastInverse\nimport P196.Direct196Nongrowth.EarlierFiveAncestryCuts\n")&&
  a.startsWith("import "+m.module+"\n")&&!/\b(sorry|admit|native_decide)\b/.test(s)&&!/^axiom /m.test(s));
 check("03","Frozen134-node literal rendering",()=>p.nodes.length===134&&prep.ordered_nodes.length===134&&prep.counts.edges===150&&
  s.includes("def rankTree : RankTree :=\n  "+prep.rank_tree_lean+"\n")&&
  prep.ordered_nodes.every(n=>p.nodes.some(o=>JSON.stringify(o.word)===JSON.stringify(n.word)&&o.rank===n.rank&&o.row.r===n.saved_row))&&
  (s.match(/^private theorem fast_row_/gm)||[]).length===134);
 check("04","All private fast statement inlets",()=>m.private_fast_rows.every(x=>s.includes(
  "private theorem "+x.name+" :\n    checkRow rankTree SevenColumn.fastPrefixPredecessors "+JSON.stringify(x.word)+" "+x.saved_rank+" = true := by\n  decide"))&&
  !/checkRow rankTree SevenColumn\.prefixPredecessors/.test(s));
 check("05","Tree conjunction and exact complete-enumeration transport",()=>s.includes("  exact "+prep.checked_fast_rows_proof+"\n")&&
  s.includes("(fun p q h =>\n      (SevenColumn.fastPrefixPredecessors_mem_iff (p := p) (s := q)).mpr h)")&&
  c.includes("(complete : ∀ p q, q ∈ pred p → q ∈ fast p) : CheckedRows tree pred")&&
  f.includes("s ∈ fastPrefixPredecessors p ↔ s ∈ prefixPredecessors p")&&
  s.includes("(pred := SevenColumn.prefixPredecessors)\n    (fast := SevenColumn.fastPrefixPredecessors)\n    checked_fast_rows"));
 check("06","Existing complete width obligation",()=>prep.width_conflicts.length===134&&prep.failed_widths.length===0&&
  header("checked_widths")===norm(": rankTree.All (fun w _r => w.length = 5 ∧ P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true)")&&
  e.includes("def shortWidthConflict (w : Word) : Bool := decide")&&
  e.includes("(w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!)"));
 check("07","Three exact roots and0/9/9 lookup claims",()=>s.includes("  [[12,16,4,9,18], [12,16,4,9,14], [12,16,4,9,16]]")&&
  m.roots.every(x=>p.nodes.some(n=>JSON.stringify(n.word)===JSON.stringify(x.word)&&n.rank===x.rank))&&
  header("lookup_tail_eighteen")===norm(": lookup rankTree [12,16,4,9,18] = some 0")&&
  header("lookup_tail_fourteen")===norm(": lookup rankTree [12,16,4,9,14] = some 9")&&
  header("lookup_tail_sixteen")===norm(": lookup rankTree [12,16,4,9,16] = some 9")&&
  header("checked_initials")===norm(": highTailRoots.all (checkInitial rankTree 9) = true"));
 check("08","Eight whole public audit bindings",()=>m.endpoints.length===8&&
  (a.match(/^example\b/gm)||[]).length===8&&
  m.endpoints.every(x=>header(x.name)===norm((x.header?x.header+" ":"")+": "+x.result)&&
   a.includes("example"+(x.header?" "+x.header:"")+" :\n    "+x.result+" :=\n  "+x.application)&&
   a.includes("#print axioms "+m.module+"."+x.name)));
 check("09","Exact twelve-operand actual transport",()=>m.actual_call.arity===12&&
  s.includes("      "+m.actual_call.ordered_arguments.join(" "))&&
  norm(e).includes(norm("(n : Nat) (hn : 0 < n) (t : Nat) : ∀ (d : Nat → Nat) (L r : Nat), Canonical (orbit n t) d L → 5 ≤ L → lookup tree (wordPrefix (columnSum d L) 5) = some r → t ≤ r"))&&
  s.includes("  obtain ⟨r, hr, hr9⟩ := checkInitial_sound hc")&&
  s.includes("  exact rank_age_conflict t r ht hr9 htime"));
 check("10","Only two-Nat new linear helper and deferred finite proofs",()=>s.includes(
  "private theorem rank_age_conflict (t r : Nat)\n    (ht : 10 ≤ t) (hr : r ≤ 9) (htr : t ≤ r) : False := by\n  omega")&&
  (s.match(/^private theorem /gm)||[]).length===135&&
  (s.match(/^  decide$/gm)||[]).length===139&&
  (s.match(/^  omega$/gm)||[]).length===1);
 check("11","Complete two-file creation inverse",()=>{
  const v=data("inverse");return v.pairs.length===2&&Object.keys(v.pool).length===3&&v.pairs.every(pair=>{
   const before=v.pool[pair.initial].body,after=v.pool[pair.final].body,st=pair.stages[0],fw=st.forward[0],rv=st.reverse[0];
   return pair.stages.length===1&&before===""&&st.before===pair.initial&&st.after===pair.final&&
    fw.position===0&&fw.delete_text===""&&fw.insert_text===after&&
    rv.position===0&&rv.delete_text===after&&rv.insert_text===""&&
    (after===s||after===a);
  });
 });
 check("12","Preserved once-only preparation and source-only boundary",()=>{
  const h=data("history");
  return h.source_changes_after_first.length===0&&h.source_comparisons_before_intent===0&&
   h.data_preparation.run.invocations===1&&h.data_preparation.run.status==="COMPLETED"&&
   h.forbidden_invocations.native===0&&h.forbidden_invocations.inverse===0&&h.forbidden_invocations.rank_propagation===0&&
   input.operations.native===0&&input.source_comparison_invocations===0&&
   data("manual").status==="SOURCE_AND_SAVED_DATA_REVIEW_ONLY_NOT_LEAN_VERIFICATION";
 });
 return {schema:"P196_F16_HIGH_TAIL_AUTHOR_SOURCE_OBSERVATIONS_V1",status:observations.every(x=>x.pass)?"PASS_SOURCE_DATA_API_ONLY":"SOURCE_OBSERVATION_FAILURE",
  observations,summary:{total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length},
  calls:{native:0,inverse:0,rank_propagation:0,ancestor_replay:0},
  qualification:"No Lean proof, fast inverse, original inverse, saved rank propagation or old gate was executed."};
}
