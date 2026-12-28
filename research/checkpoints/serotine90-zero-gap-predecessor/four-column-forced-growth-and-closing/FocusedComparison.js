function runFourColumnFocusedComparison(input) {
 const observations=[];
 const body=r=>input.pool[input.roles[r]].body;
 const src=body("source"),map=JSON.parse(body("map")),first=JSON.parse(body("first"));
 const norm=s=>s.replace(/\s+/g," ").trim();
 function proof(name){
  const a=src.indexOf("theorem "+name+"\n");
  const b=src.indexOf(" := by\n",a)+7;
  const next=src.indexOf("\ntheorem ",b),print=src.indexOf("#print axioms",b);
  return src.slice(b,next<0?print:next);
 }
 const core=proof("four_column_prefix_forces_growth"),closing=proof("numeric_no_prefix_ten_fifteen_five_zero");
 function observe(name,fn){try{const value=fn();observations.push({name,pass:value===true,detail:value===true?"PASS":value});}catch(error){observations.push({name,pass:false,error:String(error)});}}
 observe("Exact existing primitive/carry/seam calls",()=>map.suppliers.slice(0,3).every(x=>
   norm(core).includes(norm(x.endpoint+" "+x.arguments.map(a=>a==="t - 1"?"(t - 1)":a).join(" "))))&&
   core.includes("hPhase.2.1,hPhase.2.2.1,hBackB3,hNoClosing"));
 observe("Closing target uses SAME two canonical generations",()=>closing.includes("closing_parent_four")&&
   norm(closing).includes(norm("canonical_next_map n (t - 1) b d K L hb hdNext"))&&
   norm(closing).includes(norm("canonical_exists (orbit n (t - 2))"))&&
   norm(closing).includes(norm("rw [hTwoClock]"))&&
   norm(closing).includes(norm(map.suppliers[3].endpoint+" "+map.suppliers[3].arguments.map(a=>a==="t - 1"?"(t - 1)":a).join(" ")))&&
   closing.includes("hForced.2.2.2.2.2.2.2.2.2.2 hOut3"));
 observe("Qualified dependencies and preserved pre-comparison history",()=>{
   const h=JSON.parse(body("history")),p=JSON.parse(body("primitive_review"));
   return h.source_changes_after_first.length===0&&h.comparison_invocations_before_intent===0&&
     h.native_invocations===0&&h.inverse_or_rank_replays===0&&p.comparison.total===16&&p.comparison.passed===16&&
     input.source_comparison_invocations_before_freeze===0&&input.status==="SOURCE_ONLY_UNCOMPILED"&&
     first.selected_dependencies.primitive_peer_status==="pending at creation";
 });
 return {schema:"P196.FocusedSourceComparisonResult.v1",scope:input.scope,observations,
   total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),
   classification:"Only the three original observer failures; no extra controls or whole replay.",
   selected_source_changes:0,native_invocations:0,whole_replay:0};
}
