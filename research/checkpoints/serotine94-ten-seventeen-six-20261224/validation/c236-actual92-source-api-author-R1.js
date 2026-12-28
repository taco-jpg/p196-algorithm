(function(I,O,U,A,D,E){
"use strict";const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},norm=s=>s.replace(/\s+/g," ").trim(),eq=U.eq,pe=(a,b)=>a&&b&&(a.blob??a.blob_sha)===(b.blob??b.blob_sha)&&a.bytes===b.bytes&&a.sha256===b.sha256;
const P=JSON.parse(I.parent.raw),F=JSON.parse(I.supplier.raw),C=O.components,S=O.source.raw,T=O.audit.raw;
ck("source and audit identities exact",U.git(S)===O.source.pin.blob&&U.sha256(S)===O.source.pin.sha256&&U.bytes(S)===O.source.pin.bytes&&U.git(T)===O.audit.pin.blob&&U.sha256(T)===O.audit.pin.sha256&&U.bytes(T)===O.audit.pin.bytes);
ck("author construction57 all pass",O.check_count===57&&O.all_checks_pass&&O.checks.every(x=>x.pass));
ck("one exact full6 endpoint",E.length===1&&E[0].explicit_inputs===6&&eq(E[0].ordered_inputs,["k","d","L","hcan","prefixData","fourth"]));
ck("literal complete audit type after whitespace normalization",norm(E[0].complete_source_header.replace(/^theorem \S+/,"example"))===norm(E[0].complete_audit_header));
ck("public application and qualified axiom query exact",E[0].complete_audit_application===C.thm+" k d L hcan prefixData fourth"&&T.includes(E[0].qualified_axiom_query));
ck("exact three public supplier interfaces pinned",A.length===3&&eq(A.map(a=>a.explicit_inputs),[6,9,11])&&A.every(a=>{const r=O.complete_source_context.find(x=>x.module===a.module);return r&&pe(r.pin,a.source)&&r.complete_text.includes(a.complete_header)&&C.body.includes(a.application);}));
ck("all exact imported definitions found in pinned context",Object.keys(D).length===26&&Object.values(D).every(d=>{const r=O.complete_source_context.find(x=>x.module===d.module);return r&&pe(r.pin,d.source)&&r.complete_text.includes(d.complete_definition);}));
ck("all17 inherited definitions literal",Object.entries(P.exact_imported_definitions).every(([k,v])=>eq(D[k],v)));
const ad=D.ActualReflectedThirdOlderGrowthData.complete_definition;
ck("full11 output fourth outer conjunct is 11<=K",ad.includes("Canonical (orbit 196 K) dU LU ∧\n  FourFourteenFifteenReflectedThirdEarlierData\n    (columnSum dU LU) v q r LU LV L N ∧\n  (K + 11 ≤ 4 * LU ∧ 2 * LU ≤ K + 7) ∧ 11 ≤ K ∧"));
ck("supplier retains all three canonical ancestors and edges",["Canonical (orbit 196 (K - 1)) a LA","Canonical (orbit 196 (K - 2)) b LB","Canonical (orbit 196 (K - 3)) c LC","PhysicalStep (columnSum a LA) (columnSum dU LU) LA LU","PhysicalStep (columnSum b LB) (columnSum a LA) LB LA","PhysicalStep (columnSum c LC) (columnSum b LB) LC LB"].every(s=>ad.includes(s)));
ck("exact same four word full9 application",A[1].ordered_inputs.length===9&&A[1].application.endsWith("LN LM LEll LK base"));
ck("exact same canN and t-minus13 full11 application",A[2].application.includes("(t - 13) nPrev")&&A[2].application.endsWith("LN LM LEll LK canN earlier"));
ck("clock projection derives bounds inside existing guard",C.body.includes("older.2.2.2.1")&&C.body.includes("have tLate : 24 ≤ t := by omega")&&C.body.includes("have kLate : 28 ≤ k := by omega")&&C.oldDef.includes("t + 4 = k"));
ck("clock and width not new caller assumptions",!C.header.includes("tLate")&&!C.header.includes("kLate")&&!C.header.includes("canN")&&O.scope.new_clock_hypotheses===0);
ck("no wrapper canonical choice or physical construction",!/canonical_exists|physical_step_of_orbit|Classical\.choose/.test(C.body)&&C.helper==="");
ck("complete earlier and older records retained",C.incoming_suffix.includes("FourFourteenFifteenReflectedThirdEarlierData")&&C.incoming_suffix.includes("ActualReflectedThirdOlderGrowthData")&&C.body.includes("exact ⟨earlier, older, tLate, kLate⟩"));
ck("both exact supplier row formulas and refined13-or7 branches remain",D.SameElevenSevenSixteenFourthRows.complete_definition.includes("v 3 = 7")&&D.SameElevenSevenSixteenFourthRows.complete_definition.includes("v 3 = 16")&&D.SameElevenSevenSixteenFourthRows.complete_definition.includes("u 3 = 3 + 10 * (1 - carry v (LV - 2))")&&D.SameElevenSevenSixteenFourthRows.complete_definition.includes("u 3 = 7 + carry v (LV - 1) + 10 * (1 - carry v (LV - 2))")&&D.SameElevenSevenSixteenFourthRows.complete_definition.includes(" ∨")&&D.ReflectedThirdOlderGrowthData.complete_definition.includes("u 3 = 13")&&D.ReflectedThirdOlderGrowthData.complete_definition.includes("u 3 = 7"));
ck("all parent branch records and canonical witnesses retained",["canN","canM","canEll","canK","fourteenFifteen","twoSevenGrowing","twoFourIncoming","twoSevenIncoming"].every(n=>C.selected_inner_names.includes(n)));
ck("old parent context and source remain literal",eq(O.complete_source_context.slice(0,112),P.complete_source_context)&&O.components.oldDef===P.new_module.components.newDef);
ck("public caller and strict source settings unchanged",C.header.replace(C.thm,P.new_module.components.thm).replace(C.defName,P.new_module.components.defName)===P.new_module.components.header&&eq(S.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]));
ck("no source escape or unchecked proof tactic",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|set_option max/.test(S));
ck("one endpoint no new private theorem",S.match(/^theorem /gm).length===1&&!/^private theorem /m.test(S));
ck("original custody preserved without invented admission",F.original_custody.new_admissions===0&&O.scope.new_originals===0);
return {status:"AUTHOR_SOURCE_API_ONLY_NATIVE_NOT_RUN",checks,check_count:checks.length,all_checks_pass:checks.every(x=>x.pass),public_interface:E[0],called_interfaces:A,definition_count:Object.keys(D).length,clock_projection:"older.2.2.2.1",new_native_admissions:0,p196:"UNDECIDED"};
})
