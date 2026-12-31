"use strict";
function verify(F,H,S,G) {
 const checks=[]; const test=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 const raw=F.raw, actual=F.actual, api=JSON.parse(F.api), inv=JSON.parse(F.inverse);
 const rd=S.scan(raw),ad=S.scan(actual),pd=S.scan(F.parent_actual),pr=S.scan(F.parent_raw);
 const pub=[...rd,...ad].filter(d=>!d.private);
 for(const [name,record] of Object.entries(F.identities)) {
   const actualId=H.ident(F[name]); test("identity:"+name,
     actualId.bytes===record.bytes&&actualId.sha256===record.sha256&&actualId.git_blob===record.git_blob,
     actualId);
 }
 test("new public inventory",pub.length===7&&pub.reduce((n,d)=>n+d.arity,0)===52&&pub.filter(d=>d.kind==="def").length===3);
 test("full inventory",api.inventory.full.queries===199&&api.inventory.full.arguments===1512&&api.inventory.full.body_checks===108);
 test("public generated literal",G.audit(["P196.Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts","P196.Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors"],pub)===F.public_audit);
 for(const d of pub) {
   const record=api.new_public.find(x=>x.qualified===d.qualified);
   test("full declaration:"+d.qualified,!!record&&record.declaration===d.declaration);
   test("ordered binders:"+d.qualified,!!record&&record.binders===d.binders&&JSON.stringify(record.args)===JSON.stringify(d.args));
   test("type:"+d.qualified,!!record&&record.type===d.type);
   test("axiom request:"+d.qualified,F.public_audit.includes("#print axioms "+d.qualified));
   if(d.kind==="def")test("whole body:"+d.qualified,F.public_audit.includes("("+d.body+") := by\n  exact Iff.rfl"));
 }
 const original=pd.find(d=>d.name==="retain_same_ten_eight"),successor=ad.find(d=>d.name==="retain_same_ten_eight_accepted");
 test("original nine binders literal",original.binders===successor.binders&&successor.arity===9);
 test("old endpoint called once",(actual.match(/have parent := retain_same_ten_eight t P d p g ht old fourth start/g)||[]).length===1);
 test("whole old phase body",ad.find(d=>d.name==="TenEightAcceptedPhaseAt").body.includes(pd.find(d=>d.name==="TenEightPhaseAt").body));
 test("whole old result body",ad.find(d=>d.name==="ActualTenEightAcceptedHistory").body.includes(pd.find(d=>d.name==="ActualTenEightHistory").body));
 test("old result first",ad.find(d=>d.name==="ActualTenEightAcceptedHistory").body.startsWith("ActualTenEightHistory t P d p g ∧"));
 test("old phase first",ad.find(d=>d.name==="TenEightAcceptedPhaseAt").body.startsWith("TenEightPhaseAt t W P w d p g ∧"));
 for(const d of rd.filter(d=>d.private))test("private literal donor:"+d.name,pr.find(p=>p.name===d.name)?.declaration===d.declaration);
 for(const d of api.additional_imported) {
   const ownerBody=d.name==="same_actual_one_ten_predecessor"?F.same_a:d.name==="SameNongrowingFourStep"?F.same_step:F.supplier;
   const declaration=S.scan(ownerBody).find(p=>p.qualified===d.qualified);
   test("imported full declaration:"+d.qualified,declaration?.declaration===d.declaration);
   test("imported owner:"+d.qualified,H.ident(ownerBody).git_blob===d.owner.git_blob);
   test("imported complete audit:"+d.qualified,F.additional_audit.includes(G.section([d])));
 }
 test("additional inventory",api.additional_imported.length===4&&api.additional_imported.reduce((n,d)=>n+d.arity,0)===35);
 test("full query requests",(F.full_audit.match(/^#print axioms /gm)||[]).length===199);
 test("full type examples",(F.full_audit.match(/^example/gm)||[]).length===199);
 const parentTail=F.parent_audit.replace(/^(?:import .+\n)+\n?/,"");
 test("all parent audit bytes retained",F.full_audit.includes(parentTail));
 let fwd=F.parent_audit;
 for(const [i,s] of inv.full_parent_audit.ordered_spans.entries()) {
   test("audit forward match:"+i,fwd.slice(s.offset,s.offset+s.before.length)===s.before);
   fwd=fwd.slice(0,s.offset)+s.after+fwd.slice(s.offset+s.before.length);
 }
 test("full audit forward equality",fwd===F.full_audit);
 let back=F.full_audit;
 for(const [i,s] of [...inv.full_parent_audit.ordered_spans].reverse().entries()) {
   test("audit reverse match:"+i,back.slice(s.offset,s.offset+s.after.length)===s.after);
   back=back.slice(0,s.offset)+s.before+back.slice(s.offset+s.after.length);
 }
 test("full audit inverse equality",back===F.parent_audit);
 for(const f of inv.added_files) {
   test("new module creation:"+f.path,f.before===null);
   test("new module whole after:"+f.path,H.ident(f.after).git_blob===f.identity.git_blob);
 }
 for(const item of inv.parent_definition_insertions)
   test("parent body extraction:"+item.parent,item.child_body.slice(item.offset,item.offset+item.literal_parent_body.length)===item.literal_parent_body);
 const required=[
 ["same a", "same_actual_one_ten_predecessor\n    (t - 8) M L r a"],
 ["real prior clock", "have previousTime : (t - 8) - 1 = t - 9 := by omega"],
 ["accepted call on a", "actual_ten_eighteen_to_fourteen\n    (t - 9) L 1 1 1 a"],
 ["same B canonical/map record","SameNongrowingFourStep (t - 9) L a b K"],
 ["same C canonical/map record","SameNongrowingFourStep ((t - 9) - 1) K b c H"],
 ["existing eight system","have system := (eight q8).1"],
 ["derived zero bit","rw [zero] at joinedZero"],
 ["B canonical admissibility","NormalizationBridge.canonical_admissible _ _ _ hb"],
 ["B actual width","simpa only [widthB] using original"],
 ["B full map","simpa only [widthB] using mapB i hi"],
 ["same raw instantiation","(columnSum w W) (columnSum d P) p g (columnSum b K)"],
 ["u15 retained","(columnSum u U 5 = 15 →"],
 ["q4 guard","have accepted : columnSum w W 4 = 8 →"]
 ];
 for(const [name,text] of required)test("actual scope:"+name,actual.includes(text));
 for(const [name,text] of [
  ["B complete map","(∀ i, i < L → nextColumns b L i = a i)"],
  ["genuine reflected cut","carry b (L - 4) = 0"],
  ["same true fourth","actual_ng_cell L b 4 ab terminal room"],
  ["valid zero-cell contradiction","cell_zero_low_impossible (b 4)"],
  ["original high join","GrowingTenJoin L 0 a r u"],
  ["u15 not excluded","(u 5 = 15 → r 5 = 7 ∧ a 5 = 16)"],
  ["actual reflected r bit","carry_bounded r W ar.2.2.1 (W - 6)"]
 ])test("raw scope:"+name,raw.includes(text));
 for(const [name,source] of [["raw",raw],["actual",actual]]) {
   test("no admitted proof:"+name,!/\b(sorry|admit|native_decide)\b/.test(source));
   test("no added axiom:"+name,!/^axiom\s/m.test(source));
   test("autoImplicit disabled:"+name,source.includes("set_option autoImplicit false"));
   test("no limit escalation:"+name,!/set_option\s+(maxHeartbeats|maxRecDepth)/.test(source));
 }
 test("u15 nonexclusion",!raw.includes("u 5 ≠ 15")&&!actual.includes("columnSum u U 5 ≠ 15"));
 test("no false helper copied",!raw.includes("flat_double_inlet_upper")&&!actual.includes("flat_double_inlet_upper"));
 const bad=checks.filter(x=>!x.pass);
 return {schema:"p196.q4-eight-accepted-ancestors.text-data-checks.v1",status:bad.length?"FAILED":"PASS_TEXT_DATA_ONLY",count:checks.length,passed:checks.length-bad.length,failed:bad.length,checks,native:0,Lean_parser:0,mathematical_certificate:"Independent source review and future native gates remain separate."};
}
return {verify};
