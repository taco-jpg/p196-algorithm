function reviewDToECore(input,U) {
 const observations=[];const need=(v,m)=>{if(!v)throw Error(m);},c=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const body=r=>input.pool[input.roles[r]].body,J=r=>JSON.parse(body(r));
 const source=body("source"),old=body("original_source"),audit=body("audit");
 const observe=(id,f)=>{try{observations.push({id,status:"PASS",details:f()});}catch(e){observations.push({id,status:"FAIL",error:String(e.message||e)});}};
 function decl(s,name){const re=new RegExp("(?:^|\\n)(?:private )?theorem "+name+"\\b"),m=re.exec(s);need(m,"Declaration "+name);const start=m.index+(s[m.index]==="\n"?1:0),after=s.indexOf(":= by",start);need(after>=0,"Proof delimiter "+name);const tail=s.slice(after+5),next=/\n(?:private theorem|theorem|#print|end )/.exec(tail);return{header:s.slice(start,after).trim(),proof:tail.slice(0,next?next.index:tail.length).trim()};}

 observe("whole-custody-original-and-corrected",()=>{
  for(const [sha,e] of Object.entries(input.pool)){const r=U.rawIdentity(U.utf8Encode(e.body,33554432));U.assertIdentity(r,e.record,sha);need(r.computed_git_blob===sha,"Pool identity");}
  need(input.roles.original_source==="f6ffb9284d1963f5be6c24067fff658078a18917","Preserved original");
  need(input.roles.audit==="82fb7225ace8e22fb1188bf6b67b0c116a1b4ad1","Unchanged audit");
  need(J("original_author_checks").passed===46||J("original_author_checks").summary?.passed===46,"Original46 preserved");
  return{whole_bodies:Object.keys(input.pool).length,original_author_comparison_replay:0};
 });
 observe("only-bound-and-one-caller-change",()=>{
  const names=s=>[...s.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),before=names(old),after=names(source);
  need(eq(before,after)&&before.length===16,"Same declarations");
  for(const name of before){
   const a=decl(old,name),b=decl(source,name);
   if(name==="scalar_nine_after_eleven"){
    need(b.header.includes("(hbit : l ≤ 1)"),"Explicit carry bit inlet");
    need(c(b.header.replace("(hbit : l ≤ 1)",""))===c(a.header),"Only private header inlet");
    need(a.proof===b.proof,"Unchanged helper proof");
   }else if(name==="child_seven_one_four_nine_predecessor"){
    need(a.header===b.header,"Unchanged full9 header");
    const inlet="(carry_bounded q N hq.2.2.1 4 (Nat.le_of_lt h4N))";
    need(b.proof.includes(inlet),"Actual inherited bound call");
    need(c(b.proof.replace(inlet,""))===c(a.proof),"Only one supplied caller inlet");
   }else need(a.header===b.header&&a.proof===b.proof,"Unchanged declaration "+name);
  }
  return{declarations:16,private_bound_additions:1,caller_inlets:1,public_type_changes:0};
 });
 observe("full7-full9-full11-audits",()=>{
  const exports=J("original_operand_map").exports;
  need(eq(exports.map(e=>e.full_arity),[7,9,11]),"Full arities");
  for(const e of exports){
   const h=decl(source,e.name).header.replace(new RegExp("^theorem "+e.name+"\\s*"),"");
   need(c(h)===c(e.type),"Complete result/header "+e.name);
   const expected="example "+e.type+" := by exact "+e.qualified_name+" "+e.arguments.join(" ");
   need(c(audit).includes(c(expected)),"Full literal imported application "+e.name);
   need(audit.includes("#print axioms "+e.qualified_name),"Audit axiom query");
  }
  return{full_arities:[7,9,11],complete_result_audits:3};
 });
 observe("exact-Foundation-and-canonical-API-inlets",()=>{
  const author=J("original_author_input"),f=body("foundation"),p=body("canonical_provider");
  for(const [role,s] of [["foundation",f],["canonical",p]])for(const api of author.contracts[role]){
   need(c(s).includes(c("theorem "+api.name+" "+api.type)),"Exact provider "+api.name);
  }
  need(c(decl(source,"nongrowing_balance").header)===c(decl(body("literal_donor"),"nongrowing_balance").header),"Literal adapter header");
  need(decl(source,"nongrowing_balance").proof===decl(body("literal_donor"),"nongrowing_balance").proof,"Literal adapter body");
  need(source.includes("(carry_bounded q N hq.2.2.1 4 (Nat.le_of_lt h4N))"),"Carry bound at4");
  need(source.includes("have h4N : 4 < N := Nat.lt_of_lt_of_le (by decide : 4 < 5) hN"),"Bound domain from existing width");
  return{new_caller_assumptions:0,bound_index:4,width_boundary:5,inherited_replay:0};
 });
 observe("SAME-clock-full-map-width-and-projection",()=>{
  const p=decl(source,"child_seven_one_four_nine_actual_predecessor").proof;
  for(const span of [
   "have hdBefore : Canonical (orbit n ((t-1)+1)) d M := by rw [clock_succ t ht] exact hd",
   "obtain ⟨f,hf,hrep⟩ := representation_next (orbit n (t-1)) e q N he (fun _ _ => rfl)",
   "obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree (step (orbit n (t-1))) f d (nextWidth q N) M hf hdStep",
   "have hMap (i : Nat) (hi : i < M) : nextColumns q N i = columnSum d M i := (hrep i (by rw [hw]; exact hi)).symm.trans (hcols i (by rw [hw]; exact hi))",
   "have hAll := child_seven_one_four_nine_predecessor q N hq hN ((hMap 0 h0M).trans hD0) ((hMap 1 h1M).trans hD1) ((hMap 2 h2M).trans hD2) ((hMap 3 h3M).trans hD3) h4",
   "have hWidth : M = N := hw.symm.trans hNext",
   "exact ⟨hProjected.1,hWidth,hMap,hProjected.2⟩"
  ])need(c(p).includes(c(span)),"Literal canonical join");
  return{actual_time_precondition:"1≤t",map_domain:"i<M",width:"M=N",seed_positivity_added:false};
 });
 observe("scalar-cases-and-public-solver-boundary",()=>{
  const m=J("original_operand_map");
  need(eq(m.common,{predecessor_prefix:[3,10,11,14],low_at_1_to_4:[0,1,1,1],reflected_at_1_to_4:[1,1,1,0],terminal_low:0}),"Common carried ports");
  need(eq(m.fifth_cases,[{child:17,predecessor:8,low_next:0,reflected_next:0},{child:9,predecessor:4,low_next:0,reflected_next:0},{child:9,predecessor:9,low_next:1,reflected_next:0},{child:14,predecessor:6,low_next:0,reflected_next:1}]),"Four cases preserved");
  for(const e of m.exports)need(!/\bomega\b/.test(decl(source,e.name).proof),"Public solver call");
  const lean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  need(!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(lean),"Proof substitute");
  need(eq(source.match(/^import .+$/gm),["import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]),"Sole import");
  return{fifth_cases:4,public_omega:0,rank_inverse_dependencies:false};
 });

 observe("original-create-inverse-and-exact-two-insertions",()=>{
  const inv=J("original_creation_inverse"),pool=new Map(inv.bodies.map(e=>[e.record.computed_git_blob,e]));
  need(eq(inv.counts,{pairs:2,stages:2,positions:2,bodies:3}),"Original creation dimensions");
  for(const e of inv.bodies)U.assertIdentity(U.rawIdentity(U.utf8Encode(e.body,33554432)),e.record,"Original inverse body");
  for(const pair of inv.pairs){
   const before=pool.get(pair.before.computed_git_blob).body,after=pool.get(pair.after.computed_git_blob).body;
   let text=before;for(const s of pair.stages){need(text.slice(s.position,s.position+s.removed.length)===s.removed,"Creation removed slice");text=text.slice(0,s.position)+s.inserted+text.slice(s.position+s.removed.length);}
   need(text===after,"Creation forward");
   const r=pair.inverse;need(after.slice(r.position,r.position+r.removed.length)===r.removed,"Creation reverse slice");
   need(after.slice(0,r.position)+r.inserted+after.slice(r.position+r.removed.length)===before,"Creation reverse");
  }
  const repair=J("first_repair");need(repair.spans.length===2,"Two repair spans");let current=old;
  for(const s of repair.spans){
   U.assertIdentity(U.rawIdentity(U.utf8Encode(current,33554432)),s.before,"Repair before");
   need(current.slice(s.start,s.start+s.from.length)===s.from,"Repair deleted slice");
   const next=current.slice(0,s.start)+s.to+current.slice(s.start+s.from.length);
   U.assertIdentity(U.rawIdentity(U.utf8Encode(next,33554432)),s.after,"Repair after");
   need(next.slice(0,s.start)+s.from+next.slice(s.start+s.to.length)===current,"Repair inverse");
   current=next;
  }
  need(current===source,"Exact corrected source");
  return{original_creation_pairs:2,original_creation_stages:2,repair_insertions:2,public_audit_changes:0,text_inverse_only:true};
 });
 observe("counterexample-history-and-source-only-limits",()=>{
  const f=J("peer_defect");
  need(eq(f.witness,{a:19,l:2,b:0})&&f.chronology.independent_comparison_invocations===0,"Preserved first objection");
  need(f.selected_source.computed_git_blob===input.roles.original_source,"Defect original identity");
  need(J("initial_peer_manual").status==="ONE_CONCRETE_PRIVATE_BOUND_DEFECT_REPAIR_PENDING","Initial manual not overwritten");
  need(J("manual_review").status==="MANUAL_REPAIRED_SOURCE_API_REVIEW_COMPLETE_NATIVE_PENDING","Corrected manual qualification");
  return{original_false_helper_preserved:true,original46_preserved:true,Lean_failure_claim:false,native_acceptance_claim:false};
 });
 return {schema:"p196-independent-repaired-core-source-observations-v1",status:observations.every(x=>x.status==="PASS")?"PASS_SOURCE_ONLY":"FAIL_SOURCE_OBSERVATION",
 total:observations.length,passed:observations.filter(x=>x.status==="PASS").length,failed:observations.filter(x=>x.status==="FAIL"),observations,
 operations:{Lean:0,native:0,finite_search:0,inverse_algorithm:0,rank:0,ancestor_checker:0,author_checker:0}};
}
