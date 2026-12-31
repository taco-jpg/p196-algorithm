return function(I,H,S,G,F){
const checks=[];const add=(name,pass)=>checks.push({name,pass:!!pass});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const query=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
const ds=S.scan(I.source),pd=S.scan(I.parent_source),rd=S.scan(I.raw_source),by=n=>ds.find(d=>d.name===n),pb=n=>pd.find(d=>d.name===n);
const phase=by("TenEightSevenAncestorPhaseAt"),history=by("ActualTenEightSevenAncestorHistory"),enrich=by("enrich_same_ten_eight_seven_ancestor"),retain=by("retain_same_ten_eight_seven_ancestor");
add("source_identity",eq(H.ident(I.source),I.api.source));add("parent_identity",eq(H.ident(I.parent_source),I.api.parent.source));add("raw_identity",eq(H.ident(I.raw_source),I.api.raw_dependency.source));
add("public4_29_2",ds.length===4&&ds.reduce((n,d)=>n+d.arity,0)===29&&ds.filter(d=>d.kind==="def").length===2&&ds.every(d=>!d.private));
for(const d of ds){const a=I.api.public.find(x=>x.name===d.name);add("API.header."+d.name,a?.header===d.header);add("API.args."+d.name,eq(a?.args,d.args));add("API.body."+d.name,a?.body===d.body);add("API.source."+d.name,eq(a?.source,H.ident(I.source)));const sec=G.section([d]);add("own_namespace."+d.name,sec.slice(0,sec.indexOf("example")).includes("open "+d.namespace));}
for(const u of I.api.used_public){const owner=u.source.git_blob===H.ident(I.parent_source).git_blob?pd:rd;const d=owner.find(x=>x.qualified===u.qualified);add("used_header."+u.name,d?.header===u.header);add("used_type."+u.name,d?.type===u.type);add("used_args."+u.name,eq(d?.args,u.args));add("used_body."+u.name,d?.body===u.body);add("used_query."+u.name,query(I.parent_audit).includes(u.qualified));}
const inv=I.inverse;
add("exact_phase_template",phase.body===inv.phase_template.prefix+pb("TenEightAllLowReturnPhaseAt").body+inv.phase_template.suffix);
add("exact_actual_template",history.body===inv.history_template.prefix+pb("ActualTenEightAllLowReturnHistory").body+inv.history_template.suffix);
const fp=F(pb("TenEightAllLowReturnPhaseAt").body),fn=F(phase.body),ap=F(pb("ActualTenEightAllLowReturnHistory").body),an=F(history.body);
add("phase_fields91_93",fp.length===91&&fn.length===93);add("actual_fields39_41",ap.length===39&&an.length===41);
add("whole_old_phase_first",fn[0].field==="TenEightAllLowReturnPhaseAt t W P w d p g");add("whole_old_actual_first",an[0].field==="ActualTenEightAllLowReturnHistory t P d p g");
fp.forEach((x,i)=>add("phase_literal_field."+i,eq(x,fn[i+1])));ap.forEach((x,i)=>add("actual_literal_field."+i,eq(x,an[i+1])));
function tuple(body,anchor){const pos=body.indexOf(anchor),left=body.indexOf("⟨",pos),right=body.indexOf("⟩",left);if(pos<0||left<0||right<0)throw Error("tuple");return body.slice(left+1,right).split(",").map(s=>s.trim()).filter(Boolean);}
const ei=tuple(enrich.body,"rcases history with"),eo=tuple(enrich.body,"  exact\n"),ai=tuple(retain.body,"rcases selected with"),ao=tuple(retain.body,"  exact\n");
add("pointwise_input91",ei.length===91&&eq(ei,inv.proof_field_maps.enrich.new_input));add("pointwise_output93",eo.length===93&&eq(eo,["retained",...ei,"ancestors"]));
add("actual_input39",ai.length===39&&eq(ai,inv.proof_field_maps.retain.new_input));add("actual_output41",ao.length===41&&eq(ao,["parent",...ai,"enrich"]));
fp.forEach((x,i)=>{if(x.exists)add("pointwise_witness."+x.exists,ei[i]===x.exists&&eo[i+1]===x.exists);});ap.forEach((x,i)=>{if(x.exists)add("actual_witness."+x.exists,ai[i]===x.exists&&ao[i+1]===x.exists);});
add("original9_args",eq(retain.args,pb("retain_same_ten_eight_all_low_return").args)&&retain.arity===9);add("original9_binders_literal",retain.binders===pb("retain_same_ten_eight_all_low_return").binders&&retain.binders===I.api.original_nine_binders);
add("pointwise8_args",enrich.arity===8&&eq(enrich.args,pb("enrich_same_ten_eight_all_low_return").args));add("pointwise_full_history",enrich.binders.endsWith("(history : TenEightAllLowReturnPhaseAt t W P w d p g)"));
add("old_result_saved",enrich.body.includes("have retained := history"));add("one_parent_actual_call",(retain.body.match(/\bretain_same_ten_eight_all_low_return\b/g)||[]).length===1);add("one_raw_call",(enrich.body.match(/\beight_seven_ancestor_from_ports\b/g)||[]).length===1);
add("same_system",enrich.body.includes("have system := (eight q8).1"));add("same_ports",enrich.body.includes("have selected := residual q8 u15 q68"));
add("four_existing_guards",enrich.body.includes("intro q8 u15 q68 q77"));
const call="eight_seven_ancestor_from_ports L W P\n      (columnSum a L) (columnSum r M) (columnSum u U)\n      (columnSum v V) (columnSum w W) (columnSum d P) p g\n      system selected).2.2.2 q77";
add("same_all_eight_functions",enrich.body.includes(call));add("same_selected_q10",retain.body.includes("(allReturns q10)"));
add("no_new_predecessor",![enrich.body,retain.body].some(s=>/\b(?:canonical_exists|previous_columns|canonical_unique|Classical\.choose|obtain)\b/.test(s)));
add("no_repeated_generic_classifier",![enrich.body,retain.body].some(s=>/\b(?:mixed_low_following_return|three_low_following_return|zero_back_low_exit_following_nine)\b/.test(s)));
add("no_new_arithmetic_tactic",![enrich.body,retain.body].some(s=>/\b(?:omega|decide|native_decide|simp|rw|calc)\b/.test(s)));
add("no_holes",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(I.source));
add("one_direct_import",(I.source.match(/^import /gm)||[]).length===1&&I.source.startsWith("import P196.Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts\n"));
add("original_options",I.source.includes("set_option autoImplicit false")&&I.source.includes("set_option Elab.async false"));
add("declared_wordPrefix_owner",I.source.includes("open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection"));
add("public_audit_generation",I.public_audit===inv.audit.public_import+G.section(ds));
add("parent_full_literal",I.full_audit===inv.audit.prefix+I.parent_audit+inv.audit.suffix);
add("appended_new_full_contracts",inv.audit.suffix==="\n\n"+G.section(ds));
add("parent_full_identity",eq(H.ident(I.parent_audit),inv.audit.parent));
const qs=query(I.full_audit);add("full_unique246",qs.length===246&&new Set(qs).size===246);add("full_examples246",(I.full_audit.match(/^example\b/gm)||[]).length===246);add("full_args1894",1865+ds.reduce((n,d)=>n+d.arity,0)===1894);add("full_bodies136",134+ds.filter(d=>d.kind==="def").length===136);
add("declared_carry_owner",!/\bFoldedDecimal\.carry\b/.test(I.full_audit));add("imports_before_examples",!/^import /m.test(I.full_audit.slice(I.full_audit.indexOf("example"))));
add("new_module_forward",inv.ordered_spans.length===1&&inv.ordered_spans[0].before===""&&inv.ordered_spans[0].after===I.source);
add("new_module_inverse",I.source.replace(inv.ordered_spans[0].after,inv.ordered_spans[0].before)==="");
return {schema:"p196.q68-upstream-eight.actual-executed-checks.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),scope:"Cloud JavaScript source text, public API, full retained bodies, witness-field and audit/inverse checks only. No Lean/parser/native execution, fixture search or arithmetic classification."};
};