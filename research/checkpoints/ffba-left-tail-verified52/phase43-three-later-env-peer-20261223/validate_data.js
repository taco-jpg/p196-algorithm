function validateK3Review(files,binding,actualCommit,H,own) {
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(t,row)=>typeof t==="string"&&H.sha256(t)===row.sha256&&H.utf8(t).length===row.bytes&&(!row.git_blob||H.gitBlobOfText(t,H.utf8)===row.git_blob);
 const src=files["RootEightPhaseFortyThreeThreeLater.lean"],old=files["history/unexecuted_182071.lean.txt"];
 const manifest=JSON.parse(files["manifest.json"]),dep=JSON.parse(files["dependency_bindings.json"]),apis=JSON.parse(files["api_contracts.json"]);
 const core=JSON.parse(files["accepted_context/core601.json"]),registry=JSON.parse(files["endpoint_registry.json"]),heads=JSON.parse(files["complete_headers.json"]),defs=JSON.parse(files["complete_definitions.json"]);
 const peer=JSON.parse(files["adopted_parent/root_full_peer.json"]),receipt=JSON.parse(files["accepted_context/parent601/receipt.json"]),result=JSON.parse(files["accepted_context/parent601/original_result.json"]),accepted=JSON.parse(files["accepted_context/parent601/acceptance_review.json"]);
 ck("fixed author commit",actualCommit.sha==="84eaae656cee35f3ff636c769c5f1c3b41498580"&&binding.commit===actualCommit.sha);
 ck("fixed author tree",actualCommit.commit.tree.sha==="761ff7016a0deb8c834a7f87a8f6207ffd0515d7"&&binding.tree===actualCommit.commit.tree.sha);
 ck("sole exact author parent",actualCommit.parents.length===1&&actualCommit.parents[0].sha==="4e90aa2c7bbd9f41775fb59a371a44f098685683");
 ck("all49 current paths",Object.keys(files).length===49&&binding.files.length===49&&actualCommit.files.length===49);
 ck("all725524 bytes",Object.values(files).reduce((n,t)=>n+H.utf8(t).length,0)===725524);
 for(const row of binding.files){
  const path=row.path.slice(binding.prefix.length+1),t=files[path],change=actualCommit.files.find(x=>x.filename===row.path);
  ck("current content pin "+path,pin(t,row));
  ck("actual added-only leaf "+path,change?.status==="added"&&change.sha===row.git_blob);
 }
 ck("manifest has48 other files",manifest.files_excluding_manifest.length===48);
 for(const row of manifest.files_excluding_manifest)ck("manifest pin "+row.path,pin(files[row.path],row));
 ck("source exact current2abb",pin(src,{sha256:"2abb2f4a654e82b743d510bf846cf51a410744c4c90b7bb982f62603a10835e0",bytes:18660,git_blob:"dd488b9a31b2bc2cef72aa0a71a271b8abd59ae0"}));
 ck("one direct P196 import",eq(src.split("\n").filter(x=>x.startsWith("import ")),["import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeRefinement"]));
 ck("whole accepted601 core pin",H.sha256(files["accepted_context/core601.json"])==="20b7afc99831881e0974bd5fd0b35c97ec4f163e80b3bdbc0fc3a3c777b5b014"&&core.pairs.length===601&&core.accepted_count===601);
 ck("new target absent from accepted core",!core.pairs.some(x=>x.module===registry.module));
 ck("22 complete suppliers",dep.full_support_sources.length===22);
 for(const row of dep.full_support_sources){
   ck("support full text "+row.module,pin(files[row.path],row));
   ck("support exact accepted tuple "+row.module,eq(core.pairs[row.ordered_index],row.accepted_tuple));
   ck("support source tuple identity "+row.module,row.accepted_tuple.module===row.module&&row.accepted_tuple.source_sha256===row.sha256);
 }
 ck("25 full API contracts",apis.length===25);
 for(const api of apis){
   const t=files["support/"+api.module.replace(/\./g,"/")+".lean"];
   ck("API actual defining source "+api.name,H.sha256(t)===api.source_sha256&&H.gitBlobOfText(t,H.utf8)===api.source_git_blob);
   ck("API complete exact text "+api.name,t.includes(api.full_text));
 }
 const macro=JSON.parse(files["private_macro_contracts.json"]);
 ck("one inherited exact macro",macro.length===1);
 for(const m of macro){
   const t=files["support/"+m.declaring_module.replace(/\./g,"/")+".lean"],target=files["support/"+m.target_module.replace(/\./g,"/")+".lean"];
   ck("macro defining source",H.sha256(t)===m.source_sha256&&t.includes(m.full_text));
   ck("macro exact complete private target",target.includes(m.target_full_declaration)&&m.target_name==="reverse_digits_cons");
   ck("macro used unchanged",src.includes(m.macro)&&!src.includes("mkPrivateNameCore"));
 }
 ck("eight full own headers",Object.keys(heads).length===8);
 const ownHeaders=Array.from(src.matchAll(/^(?:private )?theorem [^\n]+/gm)).map(m=>src.slice(m.index,src.indexOf(":=",m.index)+2));
 for(const [name,row]of Object.entries(heads))ck("complete own header "+name,ownHeaders.includes(row.header)&&src.slice(row.start,row.start+row.header.length)===row.header);
 ck("five own definitions",defs.length===5);
 for(const row of defs)ck("complete own definition "+row.name,src.includes(row.full_text));
 ck("two public endpoints",registry.public_endpoints.length===2&&registry.audit_count===2&&registry.private_proofs.length===6);
 for(const e of registry.public_endpoints)ck("public full contract "+e.name,ownHeaders.includes(e.complete_header)&&src.includes("#print axioms "+e.name.split(".").pop()));
 const delta=JSON.parse(files["history/namespace_preflight.json"]);
 ck("unexecuted182 pin",H.sha256(old)===delta.old_sha256&&H.utf8(old).length===18630);
 ck("namespace-only forward inverse",old.replace(delta.before,delta.after)===src&&src.replace(delta.after,delta.before)===old);
 ck("namespace site unique",old.split(delta.before).length===2&&src.split(delta.after).length===2);
 ck("all old headers exact",eq(ownHeaders,Array.from(old.matchAll(/^(?:private )?theorem [^\n]+/gm)).map(m=>old.slice(m.index,old.indexOf(":=",m.index)+2))));
 ck("namespace defining FiveSixSecondRows present",src.includes("open PhaseFortyThreeThreeRefinement PhaseThirtyNineFiveSixSources")&&files["support/P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyNineFiveSixSources.lean"].includes("abbrev FiveSixSecondRows"));
 ck("unobserved preventive history explicit",delta.observed_compiler_failure===false);
 const prior=JSON.parse(files["prior_result_preservation.json"]);
 ck("literal prior seven-field result",src.includes(prior.parent_result_literal+" ∧ ThreeLaterTrace Q :=")&&prior.old_fields===7&&prior.new_fields===8);
 ck("exact prior constructor projections",src.includes(prior.physical_constructor));
 ck("same original U and W retained",src.includes("have hThreeKeep := hThree")&&src.includes("have hnew : ThreeLaterTrace Q := ⟨U,W,h45,hUword,hThreeActual,hnewRaw⟩"));
 ck("all raw44 fields and12 witnesses",own.constructor.witnesses.length===12&&own.constructor.field_count===44&&own.constructor.term_count===56);
 for(const f of own.constructor.fields)ck("raw constructor field "+f.position,typeof f.term==="string"&&f.term.length>0&&own.definitions.NineDownstreamWords.includes(f.type));
 ck("same actual Q46 through Q51 call",src.includes("(Q 46) (Q 47) (Q 48) (Q 49) (Q 50) (Q 51)")&&src.includes("h46same h47same h47f h48word h48map h49f h50word h50map"));
 ck("phase46 full residual inlet1",own.definitions.phase46NineResidual.includes("digits D 1++[4+exitCarry D 1]")&&own.definitions.phase46NineResidual.includes("exitCarry D.reverse 1"));
 ck("phase48 full residual inlet1 reverse0",own.definitions.phase48NineResidual.includes("digits Y 1++[2+exitCarry Y 1]")&&own.definitions.phase48NineResidual.includes("exitCarry Y.reverse 0"));
 ck("phase50 full residual inlet1 reverse0",own.definitions.phase50SevenResidual.includes("digits X 1++[8+exitCarry X 1]")&&own.definitions.phase50SevenResidual.includes("exitCarry X.reverse 0"));
 for(const fragment of ["V=(18::n::E)++[14]","phase48NineResidual Y v=R++[4]","phase50SevenResidual X (15+s)=J++[16]","exitCarry R (z/10)=0","s=exitCarry (z::R).reverse 0"])ck("literal residual/port "+fragment,src.includes(fragment));
 ck("parent full source exact8d075",H.sha256(files["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeThreeRefinement.lean"])==="8d0750633e8dd0b071dea231dad6f0d3b0e4d22430f3798a705846ff879a7ceb");
 ck("adopt original601 receipt",H.sha256(files["accepted_context/parent601/receipt.json"])==="5e6e14a46aab61e99002e78ecd56284e0b9afdc949101d615d82e244e422dcb8"&&receipt.passed===true&&receipt.source_unchanged===true);
 ck("adopt original compile/replay passes",receipt.steps.length===2&&receipt.steps[0].name==="compile"&&receipt.steps[1].name==="official_kernel_replay"&&receipt.steps.every(x=>x.exit_code===0));
 ck("original exact pinned tools",receipt.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&receipt.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 ck("original actual600 context distinct from601 catalog",result.accepted_context.count===600&&accepted.actual_execution_accepted_count===600&&accepted.accepted_count===601);
 const parentPair=core.pairs.find(x=>x.module===receipt.module);
 ck("same original parent source/object tuple",parentPair.source_sha256===receipt.source_sha256&&parentPair.object_sha256===receipt.olean_sha256&&result.source_sha256===receipt.source_sha256&&result.object_sha256===receipt.olean_sha256&&result.receipt_sha256===H.sha256(files["accepted_context/parent601/receipt.json"]));
 ck("two original in-module allowed audits",receipt.axiom_audit_passed===true&&Object.keys(receipt.axioms).length===2&&Object.values(receipt.axioms).every(xs=>xs.every(x=>["propext","Quot.sound","Classical.choice"].includes(x))));
 ck("existing601 acceptance report adopted",accepted.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&accepted.outputs["core601.json"].sha256===H.sha256(files["accepted_context/core601.json"])&&accepted.prior_assessment_rerun===false&&accepted.proof_calls===0);
 ck("historical544 remains incomplete",accepted.original544_gate_status==="INCOMPLETE"&&accepted.original544_whole_gate_passed===false&&core.original544_whole_gate_passed===false);
 ck("Root full parent peer retained",H.sha256(files["adopted_parent/root_full_peer.json"])==="7276aab6259932727c2eed9fc18c337c374a1adabdc210b6ce014fb4022e3555"&&peer.status==="PASS_COMPLETE_NEW_SOURCE_MATHEMATICS_AND_API"&&peer.subject.source_sha256===receipt.source_sha256);
 const ac=JSON.parse(files["checks.json"]);ck("preserved206 author checks",ac.status==="PASS"&&ac.checks_passed===206&&ac.checks.length===206&&ac.checks.every(x=>x.pass));
 ck("unchanged pinned options",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false")&&src.includes("set_option maxRecDepth 10000")&&src.includes("set_option maxHeartbeats 4000000"));
 ck("no introduced proof bypass",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(src));
 return {schema:"p196-independent-source-data-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_total:checks.length,checks,failed:checks.filter(x=>!x.pass),execution_context:"CLOUD_V8_STATIC_TEXT_HASH_DATA_ONLY",native_proof_calls:0,object_reads:0,archive_reads:0,acceptance_assessment_calls:0,scalar_enumeration_calls:0};
}