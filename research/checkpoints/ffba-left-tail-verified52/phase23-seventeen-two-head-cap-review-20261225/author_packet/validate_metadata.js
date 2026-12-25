const checks=[],check=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g,"");
for(const r of input.fixed_files){
 const s=docs[r.path];
 check("sha:"+r.path,H.sha256(s)===r.sha256,r.sha256);
 check("blob:"+r.path,H.gitBlobOfText(s,H.utf8)===r.git_blob,r.git_blob);
 check("bytes:"+r.path,H.utf8(s).length===r.utf8_bytes,r.utf8_bytes);
}
const source=docs[input.source_path],a=H.inspectLeanSource(source);
const reg=JSON.parse(docs["registry.json"]),headers=JSON.parse(docs["complete_headers.json"]),dep=JSON.parse(docs["dependency_bindings.json"]);
check("frozen_source_pin",H.sha256(source)===input.source_pin.sha256&&H.gitBlobOfText(source,H.utf8)===input.source_pin.git_blob_sha,input.source_pin);
check("registry_exact_source",reg.source===input.source_path&&reg.sha256===input.source_pin.sha256&&reg.utf8_bytes===input.source_pin.utf8_bytes);
check("one_direct_import",same(a.imports,dep.direct_imports)&&a.imports.length===1);
check("two_current_audits",a.audits.length===2&&same(a.audits,reg.endpoints)&&same(a.audits,headers.audits));
check("four_complete_declarations",Object.keys(a.declarations).length===4);
for(const [name,d] of Object.entries(a.declarations))check("header:"+name,headers.declarations[name]===d.header);
check("no_admitted_or_native_proof",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(source)&&!/#eval/.test(source));
const parent=docs["support/RootEightPhaseTwentyThreeSeventeenSuffix.lean"],p=H.inspectLeanSource(parent);
const oldName="UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenSuffix.returning_nine_nine_seventeen_suffix";
const newName="UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenTwoHead.returning_nine_nine_seventeen_two_head";
const oldHeader=p.declarations[oldName].header.slice(0,-2).trimEnd();
check("literal_parent_result_prefix",a.declarations[newName].header===oldHeader.replace("theorem returning_nine_nine_seventeen_suffix","theorem returning_nine_nine_seventeen_two_head")+"\n        ∧ Phase31TwoHeadRefinement Q :=");
check("preserved_all_18_parent_entries",source.includes("exact ⟨hold,hlaterOld,h23,hword,hthree,s,R,hQ21,hR,hs,hcarry,\n    h27,hports,hcells,hcor,h31,hinterior,hsuffix,hrefinement⟩"));
check("same_original_B",source.includes("(hBword : B=12::9::9::17::J)")&&source.includes("Q h P hrow12 V B J htrace hlater hBword"));
check("same_parent_limits",same(source.match(/^set_option .*$/gm),parent.match(/^set_option .*$/gm)));
check("inherited_namespace_open",source.includes("open PhaseTwentySevenNineNineSecond"));
const core=JSON.parse(docs["evidence/accepted537/core537.json"]);
check("exact_537_base",core.accepted_count===537&&core.pairs.length===537&&H.sha256(docs["evidence/accepted537/core537.json"])===dep.accepted_base_context.core_sha256);
check("base_does_not_invent_parent_acceptance",!core.pairs.some(x=>x.module===dep.direct_imports[0])&&dep.accepted_base_context.extension_not_manufactured===true);
for(const r of dep.support_sources){
 const s=docs[r.path],tuple=core.pairs.find(x=>x.module===r.module);
 check("accepted_api_source:"+r.module,H.sha256(s)===r.source_sha256&&H.utf8(s).length===r.utf8_bytes);
 check("accepted_api_tuple:"+r.module,!!tuple&&same(tuple,r.tuple));
 check("accepted_api_imports:"+r.module,same(H.inspectLeanSource(s).imports,r.imports));
}
check("all33_accepted_snapshots",dep.support_sources.length===33);
const r=JSON.parse(docs["adopted_parent_repair_review/original_success/receipt.json"]),result=JSON.parse(docs["adopted_parent_repair_review/original_success/result.json"]);
check("parent_current_source",H.sha256(parent)===dep.parent_verified_original.source.sha256&&parent===docs["adopted_parent_repair_review/current.lean"]&&parent===docs["adopted_parent_repair_review/original_success/source.lean"]);
check("parent_direct_tuple",dep.direct_tuples.length===1&&dep.direct_tuples[0].source_sha256===H.sha256(parent)&&dep.direct_tuples[0].object_sha256===r.olean_sha256&&same(dep.direct_tuples[0].imports,p.imports));
check("parent_receipt_pin",H.sha256(docs["adopted_parent_repair_review/original_success/receipt.json"])===dep.parent_verified_original.receipt_sha256&&result.receipt_sha256===dep.parent_verified_original.receipt_sha256);
check("parent_original_pass",r.passed===true&&r.source_unchanged===true&&r.axiom_audit_passed===true&&r.steps.length===2&&r.steps.every(x=>x.exit_code===0)&&r.olean_sha256===result.object_sha256);
check("parent_three_standard_audits",p.audits.length===3&&p.audits.every(n=>r.axioms[n].every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
check("old_failed_parent_preserved",JSON.parse(docs["adopted_parent_repair_review/history/original_receipt.json"]).passed===false&&dep.prior_parent_history.not_accepted===true&&H.sha256(docs["adopted_parent_repair_review/history/original_07090.lean.txt"])===dep.prior_parent_history.failed_source_sha256);
check("full_delta_peer_adopted",H.sha256(docs[dep.adopted_peer.path])===dep.adopted_peer.sha256&&JSON.parse(docs[dep.adopted_peer.path]).checks.count===72);
const traceSource=docs["support/RootEightPhaseThirtyEightPhysical.lean"];
const mt=/abbrev PhaseThirtyOneThirtyEightTrace[\s\S]*?:=\n([\s\S]*?)\n\ntheorem/.exec(traceSource);
if(!mt)throw Error("missing complete trace definition");
const fields=mt[1].split(/\s*∧\s*/).map(compact);
check("actual_Q32_field4",fields[3]==="Q32=N152CarrySeparation.NeutralRunInverse.aligned(Q31)00");
check("actual_Q32_bound_field5",fields[4]==="bounded(Q32)");
check("actual_terminal16_field6",fields[5]==="phase32Prefix(Q32)=Q33++[16]");
check("actual_Q33_bound_field7",fields[6]==="bounded(Q33)");
check("actual_Q33_reverse_field10",fields[9]==="exitCarry(Q33).reverse1=1");
check("trace_projection_exact",source.includes("obtain ⟨_,_,_,hrow32,h32,hm32,h33,_,_,hr33,_⟩ := h31"));
const obligations=[
 ["same_N_reverse","(hrN : exitCarry (n::S).reverse 0=1)"],
 ["same_phase31_word","(hUword : U=N152CarrySeparation.NeutralRunInverse.aligned (2::n::S) 0 0)"],
 ["complete_phase32_terminal","(hmap : phase32Prefix U=A++[16])"],
 ["same_phase33_reverse","(hrA : exitCarry A.reverse 1=1)"],
 ["complete_double_peel","have hcut : 9::w::R=A++[16]"],
 ["terminal_length_guard","have hRlen : R.length=K.length+1"],
 ["short_word_split","cases A with"],
 ["actual_second_reverse_equation","have hwhole : (9+(w+exitCarry T.reverse 1)/10)/10=1"],
 ["explicit_low_quotient","have hdiv : (u+q)/10=0 := Nat.div_eq_of_lt (by omega)"],
 ["exact_terminal_suffix","have hrest : phase32AfterSecond K 9=T++[16]"],
 ["same_early_word","Q 29=10::5::b::Y"],
 ["same_phase31_tail","Q 31=2::9::S"],
 ["same_phase33_word","Q 33=9::(14+exitCarry K.reverse 0)::T"],
 ["nonempty_physical_suffix","have hYne : Y≠[]"],
 ["actual_length_relation","have hSlen : S.length=Y.length+1"],
 ["inherited_quotient","(m+1)/10=(m+exitCarry L.reverse 0)/10"],
 ["two_actual_rows","((b=3 ∧ exitCarry Y.reverse 1=1 ∧ m=7) ∨\n      (b=8 ∧ exitCarry Y.reverse 1=0 ∧ m=16))"],
 ["same_trace_once","have hrefinement := same_trace_two_head_refinement Q h31 hsuffix"]
];
for(const [id,needle] of obligations)check("proof_obligation:"+id,source.includes(needle));
check("private_macro_reused",source.includes("ffba_twelve_nine_nine_reverse_digits_cons 5 (u::K) 0")&&source.includes("ffba_twelve_nine_nine_reverse_digits_cons u K 0")&&docs[dep.inherited_private_api.macro_source].includes("ffba_twelve_nine_nine_reverse_digits_cons"));
const target=H.inspectLeanSource(docs[dep.inherited_private_api.target_source]);
check("private_target_complete_header",target.declarations[dep.inherited_private_api.target_name].header===dep.inherited_private_api.complete_header);
const pf=JSON.parse(docs["history/author_preflight.json"]),draft=docs["history/author_preflight_1acada.lean.txt"];
check("author_preflight_inverse",source.replace(pf.after,pf.before)===draft&&H.sha256(draft)===pf.old_sha256&&pf.compiler_failure_claimed===false);
check("new_native_pending",reg.status==="SOURCE_ONLY_INDEPENDENT_PEER_AND_NATIVE_PENDING"&&dep.new_module_native_status==="PENDING");
check("zero_author_proof_actions",["compiler_calls","checker_calls","intake_calls","archive_reads","object_reads","accepted_replays"].every(k=>dep[k]===0));
return {schema:"p196-seventeen-two-head-author-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,checks,execution_context:"CLOUD_V8_TEXT_SOURCE_AND_DATA_ONLY",formal_proof_execution:false};