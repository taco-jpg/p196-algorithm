"use strict";
const H=new Function(input.hash_library)(),P=new Function(input.lean_contract_parser)();
const names=new Function("return ("+input.binder_names_function+");")();
const checks=[];
function check(id,ok,detail){checks.push({id,passed:!!ok,...(ok?{}:{detail:detail??null})});}
function eq(id,a,b){check(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
function pin(id,s,p){eq(id,H.pin(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
const T=Object.fromEntries(input.targets.map(x=>[x.key,x]));
const refs=Object.fromEntries(input.references.map(x=>[x.key,x.content]));
const plan=JSON.parse(input.plan),origins=input.parent_plans.map(x=>({...x,plan:JSON.parse(x.content)}));
const base=origins.find(x=>x.label==="wzero").plan;
const rows={...plan.providers,...plan.pending_providers,...Object.fromEntries(plan.targets.map(x=>[x.module,x]))};
const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
const prints=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
for(const c of input.configs){
 const t=T[c.key],r=rows[c.module],sig=P.signature(t.source,c.theorem),body=P.body(P.decl(t.source,"def",c.definition));
 pin(c.key+".source",t.source,c.source);pin(c.key+".full",t.full,c.audit);pin(c.key+".imported",t.imported,c.imported_audit);
 eq(c.key+".source_row",r.source,c.source);eq(c.key+".full_row",r.audit,c.audit);eq(c.key+".imported_row",r.imported_audit,c.imported_audit);
 eq(c.key+".public_names",[...t.source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[c.theorem]);
 eq(c.key+".definition_names",[...t.source.matchAll(/^def (\w+)/gm)].map(x=>x[1]),[c.definition]);
 eq(c.key+".imports",imports(t.source),r.imports);
 const ex=P.examples(t.full);eq(c.key+".full_examples",ex.length,2);
 eq(c.key+".literal_full_type",ex[0].slice(0,ex[0].indexOf(":= by")).trim(),sig);
 check(c.key+".exact_full_application",ex[0].endsWith("exact _root_."+c.ns+"."+c.theorem+" "+names(sig).join(" ")));
 const expected="(t n : Nat) (d : Nat → Nat) :\n    "+c.definition+" t n d ↔\n    ("+body+") := Iff.rfl";
 eq(c.key+".literal_expanded_predicate",ex[1],expected);
 eq(c.key+".saved_signature",c.full_type,sig);eq(c.key+".saved_body",c.expanded_predicate_body,body);
 eq(c.key+".formal_argument_count",names(sig).length,6);
 const eps=[c.ns+"."+c.theorem,c.ns+"."+c.definition];
 eq(c.key+".source_prints",prints(t.source),eps);eq(c.key+".full_prints",prints(t.full),eps);eq(c.key+".imported_prints",prints(t.imported),eps);
 eq(c.key+".pending_status",r.status,"SOURCE_ONLY_UNCOMPILED");eq(c.key+".null_object",r.object,null);
 check(c.key+".no_escape",!/\b(sorry|admit|native_decide|run_tac|unsafe|axiom)\b/.test(t.source));
 check(c.key+".options",t.source.includes("set_option autoImplicit false")&&t.source.includes("set_option Elab.async false"));
}
for(const r of input.references){
 pin("reference."+r.key,r.content,r.pin);
 if(r.module){eq("reference_row."+r.key,rows[r.module].source.git_blob,r.pin.git_blob);eq("reference_imports."+r.key,imports(r.content),rows[r.module].imports);}
}
for(const o of origins)pin("origin."+o.label,o.content,o.pin);
const actual=T.actual.source,caller=T.caller.source;
const oldActual=refs.oldActual,oldCaller=refs.oldCaller;
const def=(s,n)=>P.decl(s,"def",n),body=(s,n)=>P.body(def(s,n));
const oldAD=def(oldActual,"LateEightZeroSelectedAt"),newAD=def(actual,"LateThreeFourteenSelectedAt");
const added="  (columnSum d n 4=13 → columnSum d n 5=14 →\n    columnSum d n 6=13 → columnSum d n 7=5 ∨ columnSum d n 7=14) ∧\n  (columnSum d n 4=13 → columnSum d n 5=14 → columnSum d n 6=4 →\n    (14≤columnSum d n 7 ∧ columnSum d n 7≤17 → columnSum d n 7=14) ∧\n    (columnSum d n 7=14 → columnSum d n 8≠9)) ∧\n";
eq("actual.literal_inverse",newAD.replace("def LateThreeFourteenSelectedAt","def LateEightZeroSelectedAt").replace(added,"").replace("_root_.Direct196Overflow.BCase100ThreeFourteenSelectedReturn.FourNineFifteenFiveElevenThreeFourteenAt","_root_.Direct196Overflow.BCase100EightZeroSelectedReturn.FourNineFifteenFiveElevenEightZeroAt"),oldAD);
check("actual.new_ports_exact_once",newAD.split(added).length===2);
const oldFB=body(oldCaller,"FifteenElevenFiveNineEightZeroFutureAt"),newFB=body(caller,"FifteenElevenFiveNineThreeFourteenFutureAt");
const marker="  ∃ (r : Nat → Nat) (R b : Nat),\n";
const oldAt=oldFB.indexOf(marker)+marker.length,newAt=newFB.indexOf(marker)+marker.length;
eq("caller.outer_prefix_literal",newFB.slice(0,newAt),oldFB.slice(0,oldAt));
const pieces=P.splitAnd(newFB.slice(newAt));
eq("caller.exact_two_inner_conjuncts",pieces.length,2);
eq("caller.whole_old_body_literal",P.stripParens(pieces[0]),oldFB.slice(oldAt).trim());
const oldInner=oldFB.slice(oldAt),oldUni=oldInner.slice(oldInner.lastIndexOf("    ∀ (e : Nat → Nat) (K : Nat),")).trim();
const newUni=pieces[1].trim();
eq("caller.universal_premises_literal",newUni.replace("_root_.Direct196Overflow.BSixteenEightFourZeroThreeFourteenSelected.LateThreeFourteenSelectedAt","_root_.Direct196Overflow.BSixteenEightFourZeroEightZeroSelected.LateEightZeroSelectedAt"),oldUni);
eq("caller.public_entry_unchanged",P.signature(caller,"actual_fifteen_eleven_five_nine_three_fourteen_future").replace("FifteenElevenFiveNineThreeFourteenFutureAt","FifteenElevenFiveNineEightZeroFutureAt"),P.signature(oldCaller,"actual_fifteen_eleven_five_nine_eight_zero_future"));
eq("caller.old109_guards_preserved",(oldFB.match(/109≤t-2/g)||[]).length,2);
eq("caller.new109_guard_additive",(newFB.match(/109≤t-2/g)||[]).length,3);
check("caller.no_new_public_clock",!P.signature(caller,"actual_fifteen_eleven_five_nine_three_fourteen_future").includes("109"));
check("caller.original_once",caller.split(".actual_fifteen_eleven_five_nine_eight_zero_future\n").length===2);
check("caller.old_history_once",caller.split("oldSelectedHistory e K canK roomK widthK nextK mapsK oneK headK lateK").length===2);
check("caller.same_D_refiner",caller.includes("(t-2) K e eighthPort selectedTail retainedHistory"));
check("caller.old_body_constructor",caller.includes("r,R,b,wholeOldBody,?_"));
check("caller.parent_projection",caller.includes("have oldSelectedBody := wholeOldBody.1\n  have oldThirteenBody := oldSelectedBody.1\n  have oldFields := oldThirteenBody.1")&&caller.includes("have oldSelectedHistory := wholeOldBody.2"));

const markerA="  ∃ (u v w : Nat → Nat) (R J b h : Nat),";
const oldAB=body(oldActual,"LateEightZeroSelectedAt");
const roomFields=P.splitAnd(oldAB.slice(oldAB.indexOf(markerA)+markerA.length));
eq("caller.room_widthV_source",roomFields[5],"R+1=n");
eq("caller.room_J_source",roomFields[11],"8≤J");
eq("caller.room_widthW_source",roomFields[12],"J+1=R");
check("caller.room_rcases_positions",caller.includes("_canU,_historyU,_farU,_canV,_historyV,widthV0,\n    _nextV,_oneV,_mapsV,_canW,_adW,roomJ0,widthW0,_remaining"));
check("caller.room_nine_derived",caller.includes("have roomNine : 9≤K := by omega"));
const oldX=body(refs.oldCore,"FourNineFifteenFiveElevenEightZeroAt");
const xPrefix=oldX.slice(0,oldX.indexOf("∃"));
eq("actual.X_room_projection",P.splitAnd(xPrefix).slice(0,4),["Canonical (orbit 196 t) d n","wordPrefix (columnSum d n) 5=[4,9,15,5,11]","10≤n","4≤t"]);
check("actual.room_nine_from_same_history",actual.includes("have xRoomHistory := originalHistory")&&actual.includes("have roomTen : 10≤J := xRoomHistory.2.2.1\n  have roomNine : 9≤J := by omega"));
function span(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<0)throw Error("span missing");return s.slice(i,j);}
eq("actual.canonical_join_literal",span(actual,"  have base :","  have selectedFar5 :"),span(oldActual,"  have base :","  have selectedFar5 :"));
eq("actual.old_low_callback_literal",span(actual,"  have banFifteenLow :","  have banTwoThree :"),span(oldActual,"  have banFifteenLow :","  have banFifteenMiddle :"));
check("actual.same_oldest_core_call",actual.includes("(t-7) J x selectedFar5 banFifteenLow banTwoThree banTwoOther originalHistory"));
check("actual.same_outer_constructor",actual.includes("x,e,wholeXBody,selectedHistory⟩"));
check("actual.canonical_unique_once",actual.split("canonical_unique").length===2);
for(const [key,name,tail]of[
 ["x23History","selected_ports_x_fifteen_two_three_impossible","xHead wFive headV5 head4Five head3 head2 head1 selectedPort seventhPort selectedTail"],
 ["xTwoPhysical","selected_ports_x_fifteen_two_seventh_impossible","xHead xEighth wFive headV5 head4Five head3 head2 head1 selectedPort seventhPort eighthPort"]]){
 check("actual.api_exists:"+name,refs[key].includes("theorem "+name+"\n"));
 check("actual.same_tail_arguments:"+name,actual.includes(tail));
}
check("actual.x23_room9",span(actual,"  have banTwoThree :","  have banTwoOther :").includes("roomNine adX adW"));
check("actual.x2_room8",span(actual,"  have banTwoOther :","  have selectedHistory :").includes("roomJ adX adW"));
for(const key of ["banFifteenLow","banTwoThree","banTwoOther"]){
 const start=actual.indexOf("  have "+key+" :"),next=actual.indexOf("\n  have ",start+1),s=actual.slice(start,next);
 for(const q of ["(columnSum x J) (columnSum w J) (columnSum v R) (columnSum r4 n)","(columnSum r3 n) (columnSum r2 n) (columnSum r1 n) (columnSum d n)","using mapsV4","using maps4","using maps3","using maps2","using maps1"])check("actual."+key+".same_frame:"+q,s.includes(q));
}
const oldD=span(oldCaller,"    have adK :","    have ports :=").split("\n").map(x=>x.startsWith("  ")?x.slice(2):x).join("\n").replace("  have roomSeven : 7≤K := by omega\n","");
eq("caller.original_D_zero_binding_literal",span(caller,"  have adK :","  have eighthPort :"),oldD);
for(const [key,name]of[["eighthPort","physical_selected_fourteen_eighth_ports"],["fourTail","physical_selected_four_seventh_tail"]]){
 check("caller.parent_api_exists:"+name,refs[key].includes("theorem "+name+"\n"));
 check("caller.parent_called_once:"+name,caller.split("."+name+"\n").length===2);
}
check("caller.same_two_future_frames",caller.split("K (columnSum e K) (columnSum r R) (columnSum d n)").length===3);
check("caller.original_selected_F_port",caller.split("(by simpa only [widthN] using selectedF)").length===3);
check("caller.eighth_projection",caller.includes("exact ports.2.1 thirteenSeventh"));
check("caller.four_tail_projection",caller.includes("exact ⟨fun bounds => (ports.1 bounds).1,ports.2⟩"));
check("caller.zero_E_low4_derived",caller.includes("have bZero : b=0 := by omega\n  have zeroE4 : carry (columnSum r R) 4=0 := lowE4.trans bZero"));
check("caller.selected_ninth_supplier_room",caller.includes("K (columnSum e K) (columnSum r R) (columnSum d n) roomNine"));
const rootContract=JSON.parse(refs.rootCoreContracts).contract;
eq("root_core_exact_argument_names",rootContract.argument_names,["t","n","x","far5","fifteenLow","twoThree","twoOther","original"]);
check("root_core_preserves_W_tuple",refs.rootCore.includes("retainedEarlierBody,selectedThreeFourteen")&&refs.rootCore.includes("wholeXBody,selectedEarlier"));
check("root_core_family_exact",refs.rootCore.includes("(columnSum w W 5=3 ∨ columnSum w W 5=12)")&&refs.rootCore.includes("columnSum w W 6=14 → False"));
eq("inherited161_count",Object.keys(plan.providers).length,161);
for(const [m,r]of Object.entries(base.providers))eq("literal_original_provider:"+m,plan.providers[m],r);
eq("qualified139_count",Object.values(plan.providers).filter(x=>x.object).length,139);
eq("original_null22_count",Object.values(plan.providers).filter(x=>!x.object).length,22);
for(const [m,r]of Object.entries(base.pending_providers))eq("literal_old_pending:"+m,plan.pending_providers[m],r);
for(const r of base.targets)eq("literal_old_target_as_pending:"+r.module,plan.pending_providers[r.module],r);
for(const o of origins.slice(1)){
 for(const [m,r]of Object.entries(o.plan.providers))eq("literal_subset:"+o.label+":"+m,plan.providers[m],r);
 for(const r of [...Object.values(o.plan.pending_providers),...o.plan.targets])eq("literal_added_parent:"+o.label+":"+r.module,plan.pending_providers[r.module],r);
}
for(const [m,r]of Object.entries(rows))eq("graph_row_imports:"+m,plan.graph[m],r.imports);
const standard=new Set(["Lean","Std"]),seen=new Set(),active=new Set(),order=[];
function visit(m){if(standard.has(m)||seen.has(m))return;if(active.has(m)||!plan.graph[m])throw Error("cycle/missing "+m);active.add(m);for(const d of plan.graph[m])visit(d);active.delete(m);seen.add(m);order.push(m);}
plan.targets.forEach(x=>visit(x.module));
eq("graph250_nodes",seen.size,250);eq("stored250_nodes",plan.node_count,250);
eq("graph382_project_edges",Object.values(plan.graph).flat().filter(x=>!standard.has(x)).length,382);
eq("stored382_edges",plan.project_import_edges,382);eq("topological_order",plan.topological_order,order);
eq("pending87_rows",Object.keys(plan.pending_providers).length,87);
eq("exact_graph_vertices",Object.keys(plan.graph).sort(),Object.keys(rows).sort());
for(const c of input.configs){
 const seen2=new Set();function walk(m){if(standard.has(m)||seen2.has(m))return;seen2.add(m);plan.graph[m].forEach(walk);}walk(c.module);
 const expected=c.key==="actual"?236:250;
 eq("minimal_closure_count:"+c.key,seen2.size,expected);
 eq("minimal_closure_record:"+c.key,plan.minimal_target_closures[c.module],{node_count:expected,modules:order.filter(x=>seen2.has(x))});
}
check("source_only_qualification",plan.status==="SOURCE_ONLY_UNCOMPILED"&&input.qualification.lean_native==="NOT_RUN");
check("no_profile_or_native_replay",input.qualification.inverse_or_scalar_profiles_rerun===0&&input.qualification.provider_replays===0&&plan.native_actions===0);
return {schema:"p196-three-fourteen-integration-author-checks-v1",status:checks.every(x=>x.passed)?"PASS_SOURCE_CHECKS_NATIVE_PENDING":"FAIL_SOURCE_CHECKS",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,scope:"Literal public types/predicates, exact inherited metadata, complete graph, SAME-row proof bindings and required width/clock guards. No scalar/inverse rerun, provider execution or Lean native action.",native_actions:0,provider_replays:0,object_acquisitions:0};
