function runFourColumnAuthorComparison(input,U) {
  const observations=[];
  const body=role=>input.pool[input.roles[role]].body;
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=s=>s.replace(/\s+/g," ").trim();
  const src=body("source"),aud=body("audit");
  const map=JSON.parse(body("map")),manual=JSON.parse(body("manual"));
  const inverse=JSON.parse(body("inverse")),first=JSON.parse(body("first"));
  function observe(name,fn){
    try { const value=fn(); observations.push({name,pass:value===true,detail:value===true?"PASS":value}); }
    catch(error){observations.push({name,pass:false,error:String(error)});}
  }
  function declaration(s,name){
    const all=[...s.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)\b/gm)];
    const current=all.find(x=>x[1]===name);
    if(!current)throw new Error("Missing declaration "+name);
    const next=all.find(x=>x.index>current.index);
    const print=s.indexOf("#print axioms",current.index);
    const end=next?next.index:(print<0?s.length:print);
    return s.slice(current.index,end).trimEnd();
  }
  function header(name){
    const a=src.indexOf("theorem "+name+"\n");
    const b=src.indexOf(" := by\n",a);
    if(a<0||b<0)throw new Error("Missing public header "+name);
    return src.slice(a,b);
  }
  function proof(name){const d=declaration(src,name);return d.slice(d.indexOf(" := by\n")+7);}
  const core=proof("four_column_prefix_forces_growth");
  const closing=proof("numeric_no_prefix_ten_fifteen_five_zero");
  observe("Whole direct-body identities",()=>{
    for(const [pin,row] of Object.entries(input.pool)){
      U.assertIdentity(U.rawIdentity(U.utf8Encode(row.body)),row.record,pin);
      if(pin!==row.record.computed_git_blob)return false;
    }
    return Object.keys(input.pool).length===input.whole_bodies;
  });
  observe("Immutable first source and audit",()=>first.source.body===src&&first.audit.body===aud&&
    same(first.source.record,input.selected.source)&&same(first.audit.record,input.selected.audit)&&
    first.source_comparison_invocations===0);
  observe("Exact two-file creation and deletion inverse",()=>{
    if(!same(inverse.counts,{pairs:2,stages:2,positions:2,unique_text_bodies:3}))return false;
    return inverse.pairs.every((p,i)=>{
      const target=i===0?src:aud,stage=inverse.stages[i];
      return p.before.exists===false&&p.before.body===""&&p.after.exists===true&&p.after.body===target&&
        stage.position===0&&stage.delete_text===""&&stage.insert_text===target&&
        stage.inverse.position===0&&stage.inverse.delete_text===target&&stage.inverse.insert_text===""&&
        stage.inverse.after_exists===false;
    });
  });
  observe("Complete full12 and full9 imported applications",()=>map.endpoints.every((e,i)=>
    same(e.arguments,i===0?["n","t","hn","ht","c","b","M","K","hc","hb","hK","hPrefix"]:["n","t","hn","ht","d","L","hd","hL","hPrefix"])&&
    header(e.name)===e.full_header&&
    aud.includes(e.full_header.replace("theorem "+e.name,"example")+" :=\n  "+e.audit_application)&&
    aud.includes("#print axioms P196.Direct196Nongrowth.FourColumnForcedGrowthAndClosing."+e.name)));
  observe("Eight literal donor declarations",()=>manual.literal_copies.length===8&&manual.literal_copies.every(x=>
    declaration(src,x.name)===x.declaration.trimEnd()&&
    declaration(input.pool[x.donor].body,x.name)===x.declaration.trimEnd()));
  observe("All new helper assessments bind exact declarations",()=>manual.scalar_or_index_helpers.length===17&&
    manual.new_adapters_and_assemblies.length===6&&manual.max_new_scalar_Nat_values===4&&
    manual.scalar_or_index_helpers.every(x=>x.nat_values<=4&&x.assessment.trim()!==""&&declaration(src,x.name)===x.declaration)&&
    manual.new_adapters_and_assemblies.every(x=>x.assessment.trim()!==""&&declaration(src,x.name)===x.declaration));
  observe("Exact selected source imports and no inverse/rank source dependency",()=>{
    const expected=map.direct_imports.map(x=>"import "+x.module);
    const imports=src.split("\n").filter(x=>x.startsWith("import "));
    const cone=["source","primitive_source","carry_source","ray_source","canonical_provider","foundation"];
    return same(imports,expected)&&cone.every(role=>
      body(role).split("\n").filter(x=>x.startsWith("import ")).every(x=>!/PrefixInverse|PrefixCertificate|Rank|ActualPrefixTransport/.test(x)));
  });
  observe("Derived width and actual predecessor age",()=>norm(core).includes(norm(
    "four_prefix_room B K hB hK"))&&norm(core).includes(norm(
    "previous_width_lower C M K 6 hK7 hWidth"))&&norm(core).includes(norm(
    "OneSixSeventeenObstruction.numeric_no_prefix_two_thirteen_fifteen n (t - 1) hn hAge c M hc ⟨hM3,hC0,hC1,hC2⟩"))&&
    norm(core).includes(norm("core_clock t ht")));
  observe("Current-low growing balances and both first-column phases retained",()=>{
    const grow=declaration(src,"growing_five_seven_twelve_nine");
    return declaration(src,"growing_balance").includes("q i + q (i - 1) + carry q i + backCarry q L i")&&
      norm(grow).includes(norm("⟨hEleven,hLow2,hBack1⟩"))&&grow.includes("grow_twelve_after_eleven")&&
      grow.includes("grow_twelve_after_two")&&grow.includes("grow_nine_after_nine")&&
      grow.includes("NormalizationBridge.outer_small_no_overflow");
  });
  observe("Exact existing primitive/carry/seam calls",()=>map.suppliers.slice(0,3).every(x=>
    norm(core).includes(norm(x.endpoint+" "+x.arguments.map(a=>a==="t - 1"?"(t - 1)":a).join(" "))))&&
    core.includes("hPhase.2.1,hPhase.2.2.1,hBackB3,hNoClosing"));
  observe("Closing target uses SAME two canonical generations",()=>closing.includes("closing_parent_four")&&
    norm(closing).includes(norm("canonical_next_map n (t - 1) b d K L hb hdNext"))&&
    norm(closing).includes(norm("canonical_exists (orbit n (t - 2))"))&&
    norm(closing).includes(norm("rw [hTwoClock]"))&&
    norm(closing).includes(norm(map.suppliers[3].endpoint+" "+map.suppliers[3].arguments.map(a=>a==="t - 1"?"(t - 1)":a).join(" ")))&&
    closing.includes("hForced.2.2.2.2.2.2.2.2.2.2 hOut3"));
  observe("No fifth-coordinate input and exact result scope",()=>map.endpoints.every(e=>
    !/columnSum [a-z]+ [A-Z] 4\b/.test(e.full_header))&&
    header("four_column_prefix_forces_growth").includes("(ht : 3 ≤ t)")&&
    header("numeric_no_prefix_ten_fifteen_five_zero").includes("(ht : 4 ≤ t)")&&
    map.endpoints[0].result_fields.length===11&&
    header("numeric_no_prefix_ten_fifteen_five_zero").endsWith(": False"));
  observe("Public proofs contain no arithmetic solver or proof hole",()=>{
    const code=src.replace(/\/\*[\s\S]*?\*\//g,"").replace(/--[^\n]*/g,"");
    return !/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|run_meta)\b/.test(code)&&
      !/\bomega\b/.test(core)&&! /\bomega\b/.test(closing);
  });
  observe("Qualified dependencies and preserved pre-comparison history",()=>{
    const h=JSON.parse(body("history")),p=JSON.parse(body("primitive_review"));
    return h.source_changes_after_first.length===0&&h.comparison_invocations_before_intent===0&&
      h.native_invocations===0&&h.inverse_or_rank_replays===0&&p.comparison.total===16&&p.comparison.passed===16&&
      input.source_comparison_invocations_before_freeze===0&&input.status==="SOURCE_ONLY_UNCOMPILED"&&
      first.selected_dependencies.primitive_peer_status==="pending at creation";
  });
  return {schema:"P196.BoundedSourceComparisonResult.v1",scope:input.scope,
    classification:"source/API/text-inverse observations; not Lean compilation or mathematical enumeration",
    observations,total:observations.length,passed:observations.filter(x=>x.pass).length,
    failed:observations.filter(x=>!x.pass),invocations:1,old_gate_replays:0,native_invocations:0};
}
