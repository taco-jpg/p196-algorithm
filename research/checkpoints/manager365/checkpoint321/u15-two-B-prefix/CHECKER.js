"use strict";
function run(D,H,S,G,F){
 const checks=[],ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const rd=S.scan(D.raw),ad=S.scan(D.actual),er=S.scan(D.parent_raw),ea=S.scan(D.parent_actual),ca=S.scan(D.C_actual),qu=S.scan(D.q78_upstream),qb=S.scan(D.q78_B);
 const find=(ds,n)=>{const v=ds.find(d=>d.name===n);if(!v)throw Error(n);return v;};
 const api=JSON.parse(D.api),inv=JSON.parse(D.inverse),field=JSON.parse(D.field_transport),supply=JSON.parse(D.supply),arg=JSON.parse(D.argument);
 const rp=rd.filter(d=>!d.private),ap=ad.filter(d=>!d.private),pub=[...rp,...ap],reuse=[...qu,...qb].filter(d=>!d.private);
 for(const[k,id]of Object.entries(D.expected))ck("identity:"+k,eq(H.ident(D[k]),id),H.ident(D[k]));
 for(const d of [...rd,...ad]){
  const a=[...api.public,...api.private].find(x=>x.qualified===d.qualified);
  for(const k of ["header","binders","type","body","declaration"])ck("API:"+d.qualified+":"+k,!!a&&a[k]===d[k]);
  ck("API_arguments:"+d.qualified,!!a&&a.arity===d.arity&&eq(a.args,d.args));
 }
 for(const d of reuse){
  const a=api.reused_public.find(x=>x.qualified===d.qualified);
  for(const k of ["header","binders","type","body","declaration"])ck("reused_API:"+d.qualified+":"+k,!!a&&a[k]===d[k]);
  ck("reused_arguments:"+d.qualified,!!a&&a.arity===d.arity&&eq(a.args,d.args));
 }
 const inventory=ds=>({queries:ds.length,arguments:ds.reduce((n,d)=>n+d.arity,0),bodies:ds.filter(d=>d.kind==="def").length});
 ck("raw_inventory",eq(inventory(rp),{queries:4,arguments:39,bodies:1}));
 ck("actual_inventory",eq(inventory(ap),{queries:5,arguments:35,bodies:3}));
 ck("public_inventory",eq(inventory(pub),{queries:9,arguments:74,bodies:4}));
 ck("reused_inventory",eq(inventory(reuse),{queries:4,arguments:38,bodies:2}));
 ck("private_count",[...rd,...ad].filter(d=>d.private).length===34);
 const rm="P196.Direct196Nongrowth.TwoEntryTenEightOuterPrefixObstruction",am="P196.Direct196Nongrowth.TwoEntryActualTenEightSeventhExcluded";
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ck("raw_imports",eq(imports(D.raw),["P196.Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor"]));
 ck("actual_imports",eq(imports(D.actual),[rm,"P196.Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor","P196.Direct196Nongrowth.TwoEntryTenEightEightAcceptedPredecessor"]));
 ck("raw_public",D.raw_public===G.audit([rm],rp));
 ck("actual_public",D.actual_public===G.audit([am],ap));
 ck("combined_public",D.combined_public===G.audit([rm,am],pub));
 ck("reused_public",D.reused_public===G.audit(["P196.Direct196Nongrowth.TwoEntryTenEightEightUpstreamPorts","P196.Direct196Nongrowth.TwoEntryTenEightEightAcceptedPredecessor"],reuse));
 const rebuild=inv.audit_construction.prefix+D.parent_full+inv.audit_construction.separator1+G.section(reuse)+inv.audit_construction.separator2+G.section(pub);
 ck("full_forward",rebuild===D.full);
 ck("full_inverse",D.full.slice(inv.audit_construction.prefix.length,inv.audit_construction.prefix.length+D.parent_full.length)===D.parent_full);
 ck("full_query_count",(D.full.match(/^#print axioms /gm)||[]).length===288);
 ck("full_assertion_count",(D.full.match(/^example\b/gm)||[]).length===288);
 const parentCounts=JSON.parse(D.parent_api).counts.full,ic=inventory(reuse),nc=inventory(pub);
 ck("full_counts",eq(api.counts.full,{queries:parentCounts.queries+ic.queries+nc.queries,arguments:parentCounts.arguments+ic.arguments+nc.arguments,bodies:parentCounts.bodies+ic.bodies+nc.bodies}));
 for(const d of [...reuse,...pub]){
  const sec=G.section([d]);
  ck("full_complete_contract:"+d.qualified,D.full.includes(sec));
  ck("own_namespace:"+d.qualified,sec.indexOf("open "+d.namespace)<sec.indexOf("example"));
  ck("axiom_query:"+d.qualified,D.full.includes("#print axioms "+d.qualified));
 }
 for(const name of ["raw","actual"]){
  const item=inv.files.find(f=>f.module===api.selected[name].module);
  ck("new_file_forward:"+name,!!item&&item.before===""&&item.after===D[name]&&eq(H.ident(item.after),H.ident(D[name])));
  ck("new_file_inverse:"+name,!!item&&item.after.slice(item.after.length)===""&&item.before==="");
  ck("autoImplicit:"+name,D[name].includes("set_option autoImplicit false"));
  ck("no_prohibited_proof:"+name,!/\b(sorry|admit|axiom|native_decide)\b/.test(D[name]));
  ck("no_token_prefix_binder:"+name,!/\(prefix\s*:|\bintro prefix\b|\bhave prefix\b/.test(D[name]));
 }
 for(const item of inv.copied_helpers){
  const donor=item.source.git_blob===H.ident(D.parent_raw).git_blob?er:item.source.git_blob===H.ident(D.parent_actual).git_blob?ea:ca;
  const child=item.name.startsWith("supply_")?ad:rd;
  ck("helper_original:"+item.name,find(donor,item.name).declaration===item.before);
  ck("helper_selected:"+item.name,find(child,item.name).declaration===item.after);
  ck("helper_literal:"+item.name,item.before===item.after);
 }
 const oldP=find(ea,"TenEightSevenOuterPhaseAt"),oldA=find(ea,"ActualTenEightSevenOuterHistory"),newP=find(ad,"TenEightSeventhExcludedAt"),newA=find(ad,"ActualTenEightSeventhExcludedHistory");
 ck("point_parent_literal",newP.body.includes(oldP.body));
 ck("point_fields",eq(F(newP.body).slice(1,-1),F(oldP.body))&&F(newP.body).length===99&&F(oldP.body).length===97);
 ck("actual_parent_literal",newA.body.includes(oldA.body));
 ck("actual_fields",eq(F(newA.body).slice(1,-1),F(oldA.body))&&F(newA.body).length===47&&F(oldA.body).length===45);
 ck("point_first",F(newP.body)[0].field==="TenEightSevenOuterPhaseAt t W P w d p g");
 ck("actual_first",F(newA.body)[0].field==="ActualTenEightSevenOuterHistory t P d p g");
 ck("point_field_metadata",field.pointwise.before===oldP.body&&field.pointwise.after===newP.body&&eq(field.pointwise.before_fields,F(oldP.body))&&eq(field.pointwise.after_fields,F(newP.body)));
 ck("actual_field_metadata",field.actual.before===oldA.body&&field.actual.after===newA.body&&eq(field.actual.before_fields,F(oldA.body))&&eq(field.actual.after_fields,F(newA.body)));
 const orig=find(ea,"retain_same_ten_eight_seven_outer"),act=find(ad,"retain_same_ten_eight_seventh_excluded");
 ck("original_nine_header",orig.binders===act.binders&&eq(orig.args,act.args)&&act.arity===9);
 ck("original_nine_metadata",api.original_nine_binders===act.binders&&eq(api.original_nine_args,act.args)&&supply.original_nine.after===act.binders);
 const point=find(ad,"enrich_same_ten_eight_seventh_excluded");
 const names=s=>s.split(",").map(x=>x.trim()).filter(Boolean);
 const pointNames=names(point.body.match(/rcases history with\s*⟨([\s\S]*?)⟩/)[1]);
 const actualNames=names(act.body.match(/rcases selected with\s*⟨([\s\S]*?)⟩/)[1]);
 ck("point_destruct_order",eq(pointNames,field.pointwise.input_names)&&pointNames.length===97);
 ck("actual_destruct_order",eq(actualNames,field.actual.input_names)&&actualNames.length===45);
 const lastTuple=(body,mark)=>names(body.slice(body.lastIndexOf(mark)+mark.length,body.lastIndexOf("⟩")));
 ck("point_constructor_order",eq(lastTuple(point.body,"⟨retained, "),[...pointNames,"excluded"]));
 ck("actual_constructor_order",eq(lastTuple(act.body,"⟨parent, "),[...actualNames,"enrich"]));
 ck("point_room_from_system",point.body.includes("have room : 8 < L := system.1"));
 ck("q77_from_old_result",point.body.includes("outerResult q8 u15 q68 q77")&&point.body.includes("room result"));
 ck("q78_same_upstream",point.body.includes("⟨system, suppliedPorts, suppliedReturns⟩"));
 ck("q78_same_accepted",point.body.includes("(columnSum b K) ⟨upstream, joined, incomingB⟩"));
 ck("q78_full_B_patterns",point.body.includes("have patterns := (refined.2 q78).2")&&point.body.includes("rcases alternatives with first | second | third"));
 ck("same_C_supply",point.body.includes("((t - 9) - 1) L K H b c beforeB.2.1 beforeC"));
 ck("same_outer_supply",point.body.includes("t L K H b c room beforeB.2.1 beforeC"));
 ck("B3_from_same_incoming",point.body.includes("rcases incomingB with ⟨_ab, _endB, _mapB, _b0, _b1, _b2, value, _a3⟩"));
 ck("same_outer_fields",point.body.includes("_prefixF, _centerF, physical⟩"));
 const ports=find(S.scan(D.primitive_ports),"EightFifteenEightPorts");
 const pname=point.body.match(/rcases suppliedPorts with\s*⟨([\s\S]*?)⟩/)[1];
 ck("complete_exit_destruct",names(pname).length===F(ports.body).length&&names(pname).at(-1)==="firstExitCases");
 ck("first_exit_exact_tail",F(ports.body).at(-1).field.includes("(k = 4 ∧ (q 7 = 7 ∨ q 7 = 8))")&&F(ports.body).at(-1).field.includes("(5 ≤ k ∧ (q 7 = 1 ∨ q 7 = 6 ∨ q 7 = 9 ∨ q 7 = 10))"));
 ck("first_exit_no_new_assumption",point.body.includes("firstExitCases k hk exit before"));
 ck("both_early_removed",point.body.includes("False.elim (notSeven seven)")&&point.body.includes("False.elim (notEight eight)"));
 ck("late_result_retained",point.body.includes("· exact late"));
 const exitDef=find(ad,"EightSeventhExcluded");
 ck("explicit_nonclosure",exitDef.body.includes("q 7 ≠ 7 ∧ q 7 ≠ 8")&&exitDef.body.includes("5 ≤ k ∧ (q 7 = 1 ∨ q 7 = 6 ∨ q 7 = 9 ∨ q 7 = 10)"));
 const forbidden=find(rd,"OuterForbiddenBPrefix");
 ck("two_B_prefixes",forbidden.body==="(b 4 = 4 ∧ b 5 = 8 ∧ b 6 = 1) ∨\n  (b 4 = 9 ∧ b 5 = 7 ∧ b 6 = 11 ∧ b 7 = 14)");
 ck("generic_no_q7",!find(rd,"same_outer_B_prefix_impossible").binders.includes("q ")&&!find(rd,"same_outer_B_prefix_impossible").binders.includes("q7"));
 ck("generic_true_C",find(rd,"same_outer_B_prefix_impossible").binders.includes("EightSevenSecondIncoming L b c"));
 ck("generic_true_outer",find(rd,"same_outer_B_prefix_impossible").binders.includes("EightSevenOuterIncoming L J c e f"));
 ck("remaining_C_patterns",find(rd,"same_outer_remaining_pattern_impossible").binders.includes("(c 4 = 11 ∧ c 5 = 13 ∧ c 6 = 10)")&&find(rd,"same_outer_remaining_pattern_impossible").binders.includes("(c 4 = 14 ∧ c 5 = 3 ∧ c 6 = 5 ∧ c 7 = 17)"));
 ck("correlated_sixth_two",find(rd,"growing_sixth_two").type.includes("previous = 12 ∧ inlet = 1 ∧ outer = 1")&&find(rd,"growing_sixth_two").type.includes("x = 9 ∧ lo = 1 ∧ back = 0 ∧ inner = 0"));
 ck("both_E2_initial_modes",find(rd,"same_outer_remaining_pattern_impossible").body.includes("rcases f4cases with seven | sixteen"));
 ck("low_B_true_bit",find(rd,"low_phase_forbidden_prefix").body.includes("carry_bounded b L admissible.2.2.1 8"));
 ck("low_B_outgoing_correlation",find(rd,"low_phase_forbidden_prefix").body.includes("carry b 5 ≤ carry b 8"));
 const peerU=JSON.parse(D.q78_upstream_peer),peerB=JSON.parse(D.q78_B_peer);
 ck("q78_upstream_peer_pin",H.ident(D.q78_upstream_peer).git_blob==="2f4351ff0dd87871fc4e65e1f1a38b26aebbf3b7");
 ck("q78_B_peer_source",peerB.source.git_blob===H.ident(D.q78_B).git_blob);
 ck("q78_B_peer_source_only",peerB.status==="PASS_SOURCE_API_ONLY_UNCOMPILED");
 ck("dependency_source_only",api.dependency_review.outer_A6_12.status==="PASS_SOURCE_API_ONLY_UNCOMPILED");
 ck("no_native_claim",Object.values(supply.execution).every(x=>x===0));
 ck("argument_open_modes",arg.open.includes("q7=1,6,9,10 continuing nine-band arms"));
 return {schema:"p196.agent295.seventh-excluded.executed-text-api-checks.v1",status:checks.every(c=>c.pass)?"PASS_TEXT_DATA_ONLY":"CHANGES_REQUIRED",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,execution:{JavaScript_text_data:true,Lean_parser:0,native:0,provider:0,enumeration:0,host:0,ref:0}};
}
return {run};
