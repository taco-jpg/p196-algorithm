
const checks=[],check=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
const same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
for(const r of input.fixed_files){
 const t=docs[r.path];
 check("sha:"+r.path,H.sha256(t)===r.sha256,r.sha256);
 check("blob:"+r.path,H.gitBlobOfText(t,H.utf8)===r.git_blob,r.git_blob);
 check("bytes:"+r.path,H.utf8(t).length===r.utf8_bytes,r.utf8_bytes);
}
const s=docs[input.source_path],a=H.inspectLeanSource(s);
const reg=JSON.parse(docs["registry.json"]),dep=JSON.parse(docs["dependency_bindings.json"]),hdr=JSON.parse(docs["complete_headers.json"]);
const parent=docs["support/RootEightPhaseTwentyThreeSeventeenLate.lean"],p=H.inspectLeanSource(parent);
check("source_pin",H.sha256(s)===input.source_pin.sha256&&H.utf8(s).length===16043,input.source_pin);
check("single_import",same(a.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSeventeenLate"]),a.imports);
check("registry_imports",same(a.imports,reg.imports),reg.imports);
check("two_audits",a.audits.length===2&&same(a.audits,reg.endpoints),a.audits);
check("six_headers",Object.keys(a.declarations).length===6&&same(a.declarations,hdr.declarations),Object.keys(a.declarations));
check("no_admission",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(s)&&!/^\s*(?:axiom|opaque)\s/m.test(s),true);
check("no_reduce_rewrite",!/\b(?:rw|rewrite)\s*\[[^\]]*\bNat\.reduce(?:Mod|Div|Add)\b/.test(s),true);
check("parent_source",H.sha256(parent)==="6cbf6e974b9fab1208982a308a03771ce64e67e5b56fcc1e73de985c8726fde2",true);
check("parent_headers",same(p.declarations,hdr.parent_declarations),true);
const oldName="UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenLate.returning_nine_nine_seventeen_head31";
const newName="UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenCarryRows.returning_nine_nine_seventeen_carry_rows";
const typePart=h=>h.slice(h.indexOf("\n")).replace(/\s*:=\s*$/,"");
check("complete_old_type_prefix",typePart(a.declarations[newName].header).startsWith(typePart(p.declarations[oldName].header)+" ∧"),true);
const body=s.slice(a.declarations[newName].start),take=body.match(/obtain ⟨([^⟨⟩]+)⟩ :=/)[1].split(",").map(x=>x.trim()),give=[...body.matchAll(/exact ⟨([^⟨⟩]+)⟩/g)].at(-1)[1].split(",").map(x=>x.trim());
check("same_parent_witnesses",take.length===14&&give.length===15&&same(give.slice(0,-1),take)&&give.at(-1)==="hcorrelated",{take,give});
check("options_exact",same([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...parent.matchAll(/^set_option .+$/gm)].map(x=>x[0])),true);
check("broad_support_reused_once",(s.match(/PhaseTwentyThreeSeventeenLate\.phase27_two_five_head31/g)||[]).length===1,true);
check("physical_parent_reused_once",(s.match(/PhaseTwentyThreeSeventeenLate\.returning_nine_nine_seventeen_head31/g)||[]).length===1,true);

const oldRaw=p.declarations["UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenLate.phase27_two_five_head31"].header,newRaw=a.declarations["UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenCarryRows.phase27_two_five_correlated"].header;
check("full_raw_hypotheses_exact",oldRaw.slice(oldRaw.indexOf("\n"),oldRaw.indexOf(" :\n"))===newRaw.slice(newRaw.indexOf("\n"),newRaw.indexOf(" :\n")),true);
const core=JSON.parse(docs["evidence/accepted534_core.json"]);
check("core_count",core.pairs.length===534,core.pairs.length);
check("core_pin",H.sha256(docs["evidence/accepted534_core.json"])==="e5ec98f79ac8271dfb75b99ea4addce7aaf7eb2e38e3701c69cd61c9d4fa7a13",true);
check("new_target_absent",!core.pairs.some(x=>x.module===reg.module),reg.module);
check("standalone_parent_separate",!core.pairs.some(x=>x.module===dep.direct_parent.module),dep.direct_parent.module);
check("support_count",dep.support_sources.length===26,dep.support_sources.length);
let oldCount=0;
for(const r of dep.support_sources){
 const t=docs[r.path],i=H.inspectLeanSource(t);
 check("support_pin:"+r.path,H.sha256(t)===r.source_sha256&&H.utf8(t).length===r.utf8_bytes,r.source_sha256);
 check("support_headers:"+r.path,same(i.declarations,hdr.support_headers[r.path]),Object.keys(i.declarations).length);
 check("support_imports:"+r.path,same(i.imports,r.tuple.imports)&&r.tuple.source_sha256===H.sha256(t),i.imports);
 if(r.authority==="evidence/accepted534_core.json"){oldCount++;check("accepted_tuple:"+r.path,same(core.pairs.find(x=>x.module===r.tuple.module),r.tuple),r.tuple);}
}
check("accepted_tuple_count",oldCount===25,oldCount);
const receipt=JSON.parse(docs["evidence/verified_parent/receipt.json"]);
check("parent_receipt_pin",H.sha256(docs["evidence/verified_parent/receipt.json"])==="09de66e094f3640e6a632e71f1ba5e2242a2bba6b8a15284aab35fcca26be382",true);
check("parent_snapshot",receipt.source_sha256===H.sha256(parent)&&docs["evidence/verified_parent/RootEightPhaseTwentyThreeSeventeenLate.lean"]===parent,true);
check("parent_original_pass",receipt.passed&&receipt.source_unchanged&&receipt.axiom_audit_passed,true);
check("parent_original_steps",same(receipt.steps.map(x=>[x.name,x.exit_code]),[["compile",0],["official_kernel_replay",0]]),true);
check("parent_object_pin",receipt.olean_sha256==="4338d85dc7af12accd71e6b74169b8c60c046d0fc49e374d2760d3b88c17c6db",receipt.olean_sha256);
check("parent_audit_names",same(Object.keys(receipt.axioms).sort(),p.audits.slice().sort()),Object.keys(receipt.axioms));
for(const [name,axs]of Object.entries(receipt.axioms))check("parent_axioms:"+name,axs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),axs);
for(const step of receipt.steps)check("parent_log:"+step.name,H.sha256(docs["evidence/verified_parent/"+step.name+".log"])===step.log_sha256,step.log_sha256);
check("peer_pin",H.sha256(docs["adopted_reviews/parent_full_cap_review.json"])==="06d454a417af9375301c34eb4dc5620b69253cfe1c96b62d2ae0087889fec16c",true);
check("peer_pass",JSON.parse(docs["adopted_reviews/parent_full_cap_review.json"]).status.startsWith("PASS"),true);
const term=dep.inherited_private_api,target=H.inspectLeanSource(docs[term.target_source]),macro=docs[term.macro_source],tick=String.fromCharCode(96);
check("private_macro",macro.includes('macro "'+term.macro+'" : term =>')&&macro.includes(tick+term.target_module)&&macro.includes(tick+term.target_name),term);
check("private_api_header",target.declarations[term.target_name].header===term.complete_header,term.complete_header);

const fragments={
 actual_k27:"let k := exitCarry U.reverse 1",
 actual_c29:"let c := exitCarry V.reverse 1",
 actual_e28:"let e := exitCarry R.reverse 1",
 terminal10:"(hm28 : phase28Prefix W=A++[10])",
 consumed6:"(hm30 : phase30Prefix D=6::Z)",
 prior_v_set:"simpa only [List.tail_cons,List.headD_cons] using hknown.1",
 prior_head_set:"(by simpa only [s] using hz) hknown.2",
 actual_k23:"let k := exitCarry (Q 23).tail.tail.reverse 1",
 row1:"(k23=0 ∧ k27=0 ∧ v29=7 ∧ c29=1 ∧ a31=7)",
 row2:"(k23=0 ∧ k27=1 ∧ v29=8 ∧ c29=0 ∧ a31=8)",
 row3:"(k23=1 ∧ k27=1 ∧ v29=5 ∧ c29=0 ∧ a31=2)",
 row4:"(k23=1 ∧ k27=1 ∧ v29=5 ∧ c29=1 ∧ a31=3)",
 low_branch:"(k=0 → (Q 31).headD 0=7 ∨ (Q 31).headD 0=8)",
 high_branch:"(k=1 → (Q 31).headD 0=2 ∨ (Q 31).headD 0=3)"
};
for(const [id,text]of Object.entries(fragments))check("actual_boundary:"+id,s.includes(text),text);
const failure=JSON.parse(docs["history/local_source_write_failure.json"]);
check("local_write_failure_preserved",failure.source_file_written===false&&failure.proof_execution===0&&failure.result.exit_code===1&&failure.result.output.includes("No space left on device"),true);
const failed=checks.filter(x=>!x.pass);
return {schema:"p196-seventeen-carry-rows-text-api-validation/v1",status:failed.length?"FAIL":"PASS",execution_context:"CLOUD_V8_TEXT_HASH_AND_SCHEMA_ONLY",passed:checks.length-failed.length,failed:failed.length,checks,numerical_census:0,compiler_calls:0,checker_calls:0,replay_calls:0,intake_calls:0,archive_reads:0,object_reads:0,ref_actions:0};
