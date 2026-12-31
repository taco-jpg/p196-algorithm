"use strict";
function run(D,H,S,G,F){
 const checks=[],ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const rd=S.scan(D.raw),ad=S.scan(D.actual),lr=S.scan(D.parent_raw),la=S.scan(D.parent_actual),er=S.scan(D.outer_raw),br=S.scan(D.B_raw),pd=S.scan(D.partial);
 const find=(ds,n)=>{const d=ds.find(x=>x.name===n);if(!d)throw Error(n);return d;};
 const rp=rd.filter(d=>!d.private),ap=ad.filter(d=>!d.private),pub=[...rp,...ap],all=[...rd,...ad];
 const api=JSON.parse(D.api),inv=JSON.parse(D.inverse),field=JSON.parse(D.field_transport),supply=JSON.parse(D.supply),arg=JSON.parse(D.argument);
 for(const[k,id]of Object.entries(D.expected))ck("identity:"+k,eq(H.ident(D[k]),id),H.ident(D[k]));
 for(const d of all){
  const a=[...api.public,...api.private].find(x=>x.qualified===d.qualified);
  for(const k of["header","binders","type","body","declaration"])ck("API:"+d.qualified+":"+k,!!a&&a[k]===d[k]);
  ck("API_arguments:"+d.qualified,!!a&&a.arity===d.arity&&eq(a.args,d.args));
 }
 const inventory=ds=>({queries:ds.length,arguments:ds.reduce((n,d)=>n+d.arity,0),bodies:ds.filter(d=>d.kind==="def").length});
 ck("raw_inventory",eq(inventory(rp),{queries:5,arguments:83,bodies:2}));
 ck("actual_inventory",eq(inventory(ap),{queries:4,arguments:29,bodies:2}));
 ck("new_inventory",eq(inventory(pub),{queries:9,arguments:112,bodies:4}));
 ck("all_declarations",all.length===54&&all.filter(d=>d.private).length===45);
 const rm="P196.Direct196Nongrowth.TwoEntryTenEightOuterNineContinuation",am="P196.Direct196Nongrowth.TwoEntryActualTenEightOuterExclusion";
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ck("raw_imports",eq(imports(D.raw),["P196.Direct196Nongrowth.TwoEntryTenEightOuterPrefixObstruction"]));
 ck("actual_imports",eq(imports(D.actual),[rm,"P196.Direct196Nongrowth.TwoEntryActualTenEightSeventhExcluded"]));
 ck("raw_public",D.raw_public===G.audit([rm],rp));
 ck("actual_public",D.actual_public===G.audit([am],ap));
 ck("combined_public",D.combined_public===G.audit([rm,am],pub));
 const rebuilt=inv.audit_construction.prefix+D.parent_full+inv.audit_construction.suffix_marker+G.section(pub);
 ck("full_forward",rebuilt===D.full);
 ck("full_inverse",D.full.slice(inv.audit_construction.prefix.length,inv.audit_construction.prefix.length+D.parent_full.length)===D.parent_full);
 ck("full_queries",(D.full.match(/^#print axioms /gm)||[]).length===297);
 ck("full_assertions",(D.full.match(/^example\b/gm)||[]).length===297);
 const inherited=JSON.parse(D.parent_api).counts.full,newCount=inventory(pub);
 ck("full_counts",eq(api.counts.full,{queries:inherited.queries+newCount.queries,arguments:inherited.arguments+newCount.arguments,bodies:inherited.bodies+newCount.bodies}));
 for(const d of pub){
  const section=G.section([d]);
  ck("full_literal_contract:"+d.qualified,D.full.includes(section));
  ck("own_namespace:"+d.qualified,section.indexOf("open "+d.namespace)<section.indexOf("example"));
  ck("full_axiom_query:"+d.qualified,D.full.includes("#print axioms "+d.qualified));
 }
 for(const n of["raw","actual"]){
  const item=inv.files.find(x=>x.module===api.selected[n].module);
  ck("source_forward:"+n,item.before===""&&item.after===D[n]);
  ck("source_inverse:"+n,item.after.slice(item.after.length)===""&&item.before==="");
  ck("source_identity:"+n,eq(H.ident(D[n]),{bytes:item.after_identity.bytes,sha256:item.after_identity.sha256,git_blob:item.after_identity.git_blob}));
  ck("autoImplicit:"+n,D[n].includes("set_option autoImplicit false"));
  ck("no_prohibited:"+n,!/\b(sorry|admit|axiom|native_decide)\b/.test(D[n]));
  ck("no_bare_prefix_binder:"+n,!/\(prefix\s*:|\bhave prefix\b|\bintro prefix\b/.test(D[n]));
 }
 const donors={};for(const[k,ds]of[["parent_raw",lr],["parent_actual",la],["outer_raw",er],["B_raw",br]])donors[H.ident(D[k]).git_blob]=ds;
 for(const copy of inv.copied_helpers){
  const before=find(donors[copy.source.git_blob],copy.name),after=find(copy.name.startsWith("supply_")?ad:rd,copy.name);
  ck("helper_donor:"+copy.name,before.declaration===copy.before);
  ck("helper_child:"+copy.name,after.declaration===copy.after);
  ck("helper_literal:"+copy.name,copy.before===copy.after);
 }
 ck("copied_count",inv.copied_helpers.length===35);
 ck("B_cell_definition",find(br,"Cell").body===find(rd,"Cell").body);
 const span=inv.preserved_partial.span;
 ck("partial_forward",D.partial.slice(0,span.start)+span.after+D.partial.slice(span.start+span.before.length)===D.raw);
 ck("partial_inverse",D.raw.slice(0,span.start)+span.before+D.raw.slice(span.start+span.after.length)===D.partial);
 ck("partial_add_only",span.before==="");
 for(const d of pd){
  const current=find(rd,d.name);
  ck("partial_header:"+d.name,d.header===current.header);
  ck("partial_body:"+d.name,d.body===current.body);
 }
 const oldP=find(la,"TenEightSeventhExcludedAt"),oldA=find(la,"ActualTenEightSeventhExcludedHistory"),newP=find(ad,"TenEightOuterExcludedAt"),newA=find(ad,"ActualTenEightOuterExcludedHistory");
 ck("pointwise_old_literal",newP.body.includes(oldP.body)&&eq(F(newP.body).slice(1,-1),F(oldP.body)));
 ck("actual_old_literal",newA.body.includes(oldA.body)&&eq(F(newA.body).slice(1,-1),F(oldA.body)));
 ck("pointwise_counts",F(oldP.body).length===99&&F(newP.body).length===101);
 ck("actual_counts",F(oldA.body).length===47&&F(newA.body).length===49);
 ck("pointwise_first",F(newP.body)[0].field==="TenEightSeventhExcludedAt t W P w d p g");
 ck("actual_first",F(newA.body)[0].field==="ActualTenEightSeventhExcludedHistory t P d p g");
 ck("pointwise_field_metadata",field.pointwise.before===oldP.body&&field.pointwise.after===newP.body&&eq(field.pointwise.after_fields,F(newP.body)));
 ck("actual_field_metadata",field.actual.before===oldA.body&&field.actual.after===newA.body&&eq(field.actual.after_fields,F(newA.body)));
 const original=find(la,"retain_same_ten_eight_seventh_excluded"),retainer=find(ad,"retain_same_ten_eight_outer_excluded"),point=find(ad,"enrich_same_ten_eight_outer_excluded");
 ck("Original9_literal",original.binders===retainer.binders&&eq(original.args,retainer.args)&&retainer.arity===9);
 ck("Original9_API",api.original_nine_binders===retainer.binders&&eq(api.original_nine_args,retainer.args));
 const names=s=>s.split(",").map(x=>x.trim()).filter(Boolean);
 const pnames=names(point.body.match(/rcases history with\s*⟨([\s\S]*?)⟩/)[1]),anames=names(retainer.body.match(/rcases selected with\s*⟨([\s\S]*?)⟩/)[1]);
 const tuple=(s,mark)=>names(s.slice(s.lastIndexOf(mark)+mark.length,s.lastIndexOf("⟩")));
 ck("pointwise_destruct",eq(pnames,field.pointwise.input_names)&&pnames.length===99);
 ck("actual_destruct",eq(anames,field.actual.input_names)&&anames.length===47);
 ck("pointwise_constructor",eq(tuple(point.body,"⟨retained, "),[...pnames,"notEight"]));
 ck("actual_constructor",eq(tuple(retainer.body,"⟨parent, "),[...anames,"enrich"]));
 ck("same_system_room",point.body.includes("have system := (eight q8).1")&&point.body.includes("have room : 8 < L := system.1"));
 ck("same_C_supply",point.body.includes("((t - 9) - 1) L K H b c beforeB.2.1 beforeC"));
 ck("same_outer_supply",point.body.includes("t L K H b c room beforeB.2.1 beforeC"));
 ck("same_complete_input",point.body.includes("⟨system, residual q8 u15 q68, allReturns q8 u15 q68,\n        joined, (accepted q8).1, incomingC, physical⟩"));
 ck("no_q7_actual_guard",!field.new_tail.includes(" 7 "));
 ck("actual_conclusion_exact",field.new_tail==="(columnSum w W 4 = 8 → columnSum u U 5 = 15 →\n              columnSum w W 6 ≠ 8)");
 const inp=find(rd,"EightOuterNineInput"),data=find(rd,"EightOuterNineData"),main=find(rd,"eight_outer_nine_from_ports"),closed=find(rd,"eight_outer_nine_impossible"),last=find(rd,"eight_outer_input_impossible");
 ck("input_seven_complete_fields",F(inp.body).length===7);
 for(const word of["EightEntrySystem","EightFifteenEightPorts","EightAllLowReturnData","GrowingTenJoin","EightAcceptedIncoming","EightSevenSecondIncoming","EightSevenOuterIncoming"])ck("input_retains:"+word,inp.body.includes(word));
 ck("input_no_q7",!inp.body.includes("q 7"));
 ck("data_54_fields",F(data.body).length===54&&field.raw_data_names.length===54&&eq(F(data.body),field.raw_data_fields));
 ck("data_entire_input_first",F(data.body)[0].field==="EightOuterNineInput L W P J a r u v q h p g b c e f");
 ck("raw_single_input",main.arity===17&&closed.arity===17&&last.arity===17);
 ck("selected_data_destruct",eq(names(closed.body.match(/rcases data with\s*⟨([\s\S]*?)⟩/)[1]),field.raw_data_names));
 const expectedRaw=[...field.raw_data_names];expectedRaw[0]="retained";expectedRaw[field.raw_data_names.indexOf("room")]="moreRoom";expectedRaw.splice(-4,4,"selectedNine.1","selectedNine.2.1","selectedNine.2.2.1","selectedNine.2.2.2");
 ck("selected_data_constructor",eq(tuple(main.body,"⟨retained, "),expectedRaw.slice(1)));
 ck("true_zero_join",main.body.includes("have ql5 : carry q 5 = 0")&&main.body.includes("simpa only [ql5] using joined"));
 ck("accepted_high_fifth_reused",main.body.includes("eight_entry_accepted_high_fifth L W P"));
 ck("real_B_first_cells",main.body.includes("prefix_two_cells")&&main.body.includes("prefix_six_three")&&main.body.includes("prefix_six_twelve"));
 ck("zero_epsilon_both_modes",main.body.includes("have b 6")===false&&main.body.includes("have b6 : b 6 = 1 ∨ b 6 = 6"));
 ck("zero_actual_outer",main.body.includes("retainedC retainedOuter b3 b4 b5 b6"));
 ck("C_low_three_derived",main.body.includes("simp only [carry, c0, c1, c2] <;> decide"));
 ck("three_phase_r_bound",main.body.includes("middle_three_chain_impossible")&&main.body.includes("cc7 bc7 ac7 rlo"));
 ck("twelve_same_cells",main.body.includes("middle_twelve_chain")&&main.body.includes("cc7 bc7 ac7 rlo cCases"));
 ck("outer_last_true_cells",main.body.includes("last_outer_cell")&&main.body.includes("ec7 fc7 fCases eupper"));
 ck("terminal_room_not_assumed",main.body.includes("have endpointNotEight : J ≠ 8")&&main.body.includes("rw [eq] at endF")&&main.body.includes("have moreRoom : 9 < L := by omega"));
 ck("three_upstream_same_cells",main.body.includes("last_upstream_nine")&&main.body.includes("rc7 uc7 vc7 ulo vlo"));
 ck("old_nine_modes_reused",main.body.includes("rcases nextCases with first | six | seven | eight | nine"));
 for(const s of["c 7 = 1","e 7 = 10","f 6 = 0","f 7 = 9","carry c (L - 8) = 1","carry e 8 = 1","carry e (L - 8) = 1","carry f 8 = 0","carry f (J - 7) = 1","carry f (J - 8) = 1","9 < L"])ck("critical_port:"+s,data.body.includes(s));
 ck("eighth_growing_offsets",closed.body.includes("(carry f 8) (carry f (J - 7)) (carry f 9)")&&closed.body.includes("(carry f (J - 8)) (carry f (J - 9))"));
 ck("eighth_C_reflected",closed.body.includes("rw [cl8, cb8] at cc8"));
 ck("eighth_E_correlated",closed.body.includes("rw [el8, eb8] at ec8"));
 ck("eighth_F_correlated",closed.body.includes("rw [f7, fl8, fb7, fb8] at fc8"));
 const eighth=find(rd,"outer_eighth_cells_impossible");
 ck("eighth_full_cells",eighth.binders.includes("GCell f8 9 e8 0 1 fl9 1 fb9")&&eighth.binders.includes("Cell e8 c8 1 1 el9 eb9")&&eighth.binders.includes("Cell c8 b8 0 1 cl9 cb9"));
 ck("eighth_two_step_argument",eighth.body.includes("have upper : e8 ≤ 9")&&eighth.body.includes("have zero : c8 = 0"));
 ck("complete_derivation_reused_once",(last.body.match(/eight_outer_nine_from_ports/g)||[]).length===1);
 ck("room_no_new_supplier",!D.raw.includes("1377")&&!D.actual.includes("1377")&&supply.room.shared_1377.includes("Not invoked"));
 ck("open_branch_scope",arg.open.includes("q4=8/u15/q6=17")&&arg.open.includes("q4=17"));
 ck("no_native_claim",Object.values(supply.execution).every(x=>x===0));
 return {schema:"p196.agent295.outer-nine-exclusion.executed-text-api-checks.v1",status:checks.every(c=>c.pass)?"PASS_TEXT_DATA_ONLY":"CHANGES_REQUIRED",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,execution:{JavaScript_text_data:true,Lean_parser:0,native:0,provider:0,enumeration:0,host:0,ref:0}};
}
return {run};
