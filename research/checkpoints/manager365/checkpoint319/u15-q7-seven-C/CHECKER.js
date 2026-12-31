"use strict";
function run(D,H,S,G,F){
 const C=[],ck=(name,pass,evidence)=>C.push({name,pass:!!pass,evidence});
 const rd=S.scan(D.raw),ad=S.scan(D.actual),pb=S.scan(D.parent_B),pa=S.scan(D.parent_actual);
 const find=(xs,n)=>xs.find(x=>x.name===n),rp=rd.filter(x=>!x.private),ap=ad.filter(x=>!x.private),all=[...rd,...ad],pub=[...rp,...ap];
 const api=JSON.parse(D.api),inv=JSON.parse(D.inverse),sup=JSON.parse(D.supply);
 for(const[k,v]of Object.entries(D.expected))ck("identity:"+k,JSON.stringify(H.ident(D[k]))===JSON.stringify(v),H.ident(D[k]));
 for(const d of all){
  const a=[...api.public,...api.private].find(x=>x.qualified===d.qualified);
  for(const k of ["header","type","body","binders"])ck("API:"+d.qualified+":"+k,!!a&&a[k]===d[k]);
  ck("arguments:"+d.qualified,!!a&&a.arity===d.arity&&JSON.stringify(a.args)===JSON.stringify(d.args));
 }
 ck("raw_inventory",rp.length===5&&rp.reduce((s,d)=>s+d.arity,0)===42&&rp.filter(d=>d.kind==="def").length===3);
 ck("actual_inventory",ap.length===4&&ap.reduce((s,d)=>s+d.arity,0)===29&&ap.filter(d=>d.kind==="def").length===2);
 ck("declaration_inventory",all.length===18&&all.filter(d=>d.private).length===9);
 for(const[k,src]of [["raw",D.raw],["actual",D.actual]]){
  ck("no_holes:"+k,!/(?:\bsorry\b|\badmit\b|^axiom\s|\bnative_decide\b|^unsafe\s)/m.test(src));
  ck("autoImplicit_false:"+k,src.includes("set_option autoImplicit false\n"));
  ck("async_false:"+k,src.includes("set_option Elab.async false\n"));
  ck("no_width_import:"+k,!/^import .*Width/m.test(src));
 }
 const rm="P196.Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor",am="P196.Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor";
 ck("raw_import",JSON.stringify([...D.raw.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor"]));
 ck("actual_imports",JSON.stringify([...D.actual.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify([rm,"P196.Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts"]));
 ck("raw_public",D.raw_public===G.audit([rm],rp));
 ck("actual_public",D.actual_public===G.audit([am],ap));
 ck("combined_public",D.combined_public===G.audit([am,rm],pub));
 ck("raw_full",D.raw_full==="import "+rm+"\n"+D.parent_full+"\n"+G.section(rp));
 ck("full",D.full==="import "+am+"\n"+D.raw_full+"\n"+G.section(ap));
 const qs=[...D.full.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 ck("full251_plus9",qs.length===260&&new Set(qs).size===260);
 ck("full_counts",JSON.stringify(api.counts.full)===JSON.stringify({queries:260,arguments:2000,bodies:145}));
 ck("carry_owner",!D.full.includes("FoldedDecimal.carry")&&D.full.includes("#print axioms DecimalDigits.carry"));
 for(const d of pub){
  ck("public_full_assertion:"+d.qualified,D.combined_public.includes(G.section([d])));
  ck("inherited_full_assertion:"+d.qualified,D.full.includes(G.section([d])));
  ck("query_once:"+d.qualified,qs.filter(q=>q===d.qualified).length===1);
 }
 for(const f of inv.files){
  const src=f.module===rm?D.raw:D.actual;
  ck("creation_before:"+f.module,f.before==="");
  ck("creation_after:"+f.module,f.after===src);
  ck("creation_identity:"+f.module,H.ident(f.after).git_blob===f.after_identity.git_blob);
 }
 ck("full_inverse",inv.audit_construction.prefix+D.parent_full+inv.audit_construction.suffix===D.full);
 for(const n of ["Cell","actual_ng_cell"]){
  ck("literal_helper:"+n,find(rd,n).declaration===find(pb,n).declaration);
  const x=inv.copied_helpers.find(x=>x.name===n);ck("helper_inverse:"+n,x.before===x.after&&x.after===find(rd,n).declaration);
 }
 for(const[k,on,nn]of [["pointwise","TenEightSevenAncestorPhaseAt","TenEightSevenSecondPhaseAt"],["actual","ActualTenEightSevenAncestorHistory","ActualTenEightSevenSecondHistory"]]){
  const old=find(pa,on),now=find(ad,nn),of=F(old.body),nf=F(now.body),m=sup.field_transport[k];
  ck("field_count:"+k,nf.length===of.length+2,[of.length,nf.length]);
  ck("whole_parent_body:"+k,now.body.includes(old.body));
  ck("first_parent:"+k,nf[0].field.startsWith(on+" "));
  for(let i=0;i<of.length;i++)ck("field:"+k+":"+i,JSON.stringify(of[i])===JSON.stringify(nf[i+1]));
  ck("supply_fields:"+k,JSON.stringify(m.old_fields)===JSON.stringify(of)&&JSON.stringify(m.new_fields)===JSON.stringify(nf));
  ck("inverse_template:"+k,inv.actual_templates[k].old_body===old.body&&inv.actual_templates[k].selected_body===now.body);
 }
 function names(body,which){
  const m=which==="in"?body.match(/rcases (?:history|selected) with\s*⟨([\s\S]*?)⟩/):body.match(/\n  exact\n    ⟨([\s\S]*)⟩$/);
  if(!m)throw Error("tuple "+which);return m[1].split(",").map(s=>s.trim());
 }
 const en=find(ad,"enrich_same_ten_eight_seven_second"),ep=find(ad,"retain_same_ten_eight_seven_second");
 for(const[k,d,first,last]of [["pointwise",en,"retained","second"],["actual",ep,"parent","enrich"]]){
  const a=names(d.body,"in"),b=names(d.body,"out");
  ck("same_constructor:"+k,JSON.stringify(b)===JSON.stringify([first,...a,last]));
  ck("same_names:"+k,JSON.stringify(a)===JSON.stringify(sup.field_transport[k].destruct_names));
 }
 const oldEP=find(pa,"retain_same_ten_eight_seven_ancestor");
 ck("original9_binders",ep.binders===oldEP.binders&&ep.binders===api.original_nine_binders);
 ck("original9_arity",ep.arity===9&&JSON.stringify(ep.args)===JSON.stringify(oldEP.args));
 ck("same_old_endpoint",ep.body.includes("retain_same_ten_eight_seven_ancestor t P d p g ht old fourth start"));
 ck("same_q3_guard",ep.body.includes("(ancestorPhase q10)"));
 const sh=find(ad,"supply_same_second_incoming");
 for(const [label,needle]of [
 ["canonical_C","(orbit 196 (s - 1)) c H hc"],
 ["same_width","have hHL : H = L := by omega"],
 ["full_map","have selected := mapC i (by omega)"],
 ["prefix_owner","simpa [SevenColumnProjection.wordPrefix, SevenColumnProjection.segment] using prefixC"]
 ])ck(label,sh.body.includes(needle));
 for(const [label,needle]of [
 ["same_C_clock","supply_same_second_incoming ((t - 9) - 1)"],
 ["same_C_record","L K H b c beforeB.2.1 beforeC"],
 ["same_system","(eight q8).1"],["same_ports","residual q8 u15 q68"],
 ["same_returns","allReturns q8 u15 q68"],["same_ancestors","ancestors q8 u15 q68"],
 ["same_B","(accepted q8).1"],["same_supplied_tuple","⟨acceptedResult, sameC⟩"]
 ])ck(label,en.body.includes(needle));
 ck("one_B_call",(en.body.match(/eight_seven_accepted_predecessor/g)||[]).length===1);
 ck("one_C_call",(en.body.match(/eight_seven_second_predecessor/g)||[]).length===1);
 const chain=find(rd,"same_earlier_four_cell_restriction");
 ck("chain_arity",chain.arity===9);
 ck("C3_carry_derived",chain.body.includes("simp only [carry, c0, c1, c2] <;> decide"));
 for(const i of [3,4,5,6,7]){
  ck("actual_C_cell:"+i,chain.body.includes("actual_ng_cell L c "+i+" ac terminal"));
  ck("same_C_map:"+i,chain.body.includes("mapC "+i+" "));
 }
 ck("five_C_cells",(chain.body.match(/actual_ng_cell L c/g)||[]).length===5);
 ck("no_later_map",!chain.body.includes("mapC 8")&&!chain.body.includes("mapC 9"));
 for(const[n,t]of [["c_third","out = 1 ∧ inner = 1"],["c_fourth","x = 14 ∧ out = 1 ∧ inner = 0"],["c_fifth","x = 3 ∧ out = 0 ∧ inner = 0"],["c_sixth","x = 5 ∧ out = 0 ∧ inner = 1"],["c_seventh_not_eighteen","y ≠ 18"]])ck("scalar_contract:"+n,find(rd,n).type===t);
 const main=find(rd,"eight_seven_second_predecessor"),bm=find(pb,"eight_seven_accepted_predecessor");
 ck("whole_B_input",main.binders.includes(bm.type));
 ck("whole_B_output",main.type.includes(bm.type));
 ck("old_first",main.body.includes("refine ⟨old, ?_⟩"));
 ck("room_from_old",main.body.includes("have room : 8 < L := previous.1.1.1.1"));
 ck("same_Bphase",main.body.includes("have bphase := data.2.2.1"));
 ck("same_C_application",main.body.includes("L b c (by omega) old.2 b3 b4 b5 b6"));
 const data=find(rd,"EightSevenSecondAncestorData").body;
 for(const [label,needle]of [["old_full_data","EightSevenAcceptedData L W P a r u v q h p g b ∧"],["single_exclusion","¬ (a 6 = 3 ∧ a 7 = 18)"],["low_survives","(a 6 = 3 → a 7 = 9)"],["high_survives","(a 7 = 18 → a 6 = 12)"]])ck(label,data.includes(needle));
 const ods=[...pb,...pa];
 for(const u of api.used_public){
  const d=ods.find(d=>d.qualified===u.qualified);
  ck("used_header:"+u.qualified,!!d&&d.header===u.header);
  ck("used_body:"+u.qualified,!!d&&d.body===u.body);
 }
 for(const o of api.used_primitive_owners){
  const src=o.name==="canonical_admissible"?D.foundation:o.name==="SameNongrowingFourStep"?D.nogrowth_owner:D.word_owner;
  ck("owner_id:"+o.qualified,H.ident(src).git_blob===o.source.git_blob);
  ck("owner_span:"+o.qualified,src.includes(o.declaration));
 }
 ck("parent_peer",JSON.parse(D.B_peer_decision).verdict==="PASS_SOURCE_API_ONLY_UNCOMPILED");
 ck("source_only",api.status==="SOURCE_ONLY_UNCOMPILED");
 ck("execution0",Object.values(api.execution).every(v=>v===0));
 return{schema:"p196.q7-seven-second295.checks.v1",status:C.every(x=>x.pass)?"PASS_TEXT_DATA_API_ONLY":"CHECK_FAILURE",total:C.length,passed:C.filter(x=>x.pass).length,checks:C,scope:"JS text/hash/API/inverse comparisons only. No Lean/parser/native/provider/fixture/ref execution."};
}
return {run};
