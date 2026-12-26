return function validate(docs,input,H) {
 const checks=[];const ck=(n,b)=>{checks.push({name:n,pass:!!b});if(!b)throw Error(n);};
 for(const p of input.files){const t=docs[p.path];ck("SHA "+p.path,H.sha256(t)===p.sha256);ck("bytes "+p.path,H.utf8(t).length===p.bytes);ck("Git "+p.path,H.gitBlobOfText(t,H.utf8)===p.git_blob);}
 const registry=JSON.parse(docs["registry.json"]),src=docs["RootEightPhaseThirtyFiveOneFollowingPort.lean"],si=H.inspectLeanSource(src),dep=JSON.parse(docs["dependency_bindings.json"]),api=JSON.parse(docs["api_contracts.json"]);
 ck("subject source pin",H.sha256(src)===registry.source.sha256);ck("subject three audits",si.audits.length===3);ck("subject fifteen declarations",Object.keys(si.declarations).length===15);
 ck("one direct import",JSON.stringify(si.imports)===JSON.stringify(dep.direct_imports));
 for(const ep of registry.endpoints)ck("complete endpoint "+ep.name,si.declarations[ep.name]?.header===ep.header);
 ck("registry equals audits",JSON.stringify(registry.endpoints.map(x=>x.name))===JSON.stringify(si.audits));
 const headers=JSON.parse(docs["complete_headers.json"]);for(const [name,header]of Object.entries(headers.declarations))ck("complete own header "+name,si.declarations[name]?.header===header);
 for(const a of api.headers){ck("supplier header hash "+a.name,H.sha256(a.header)===a.header_sha256);ck("supplier complete header "+a.name,H.inspectLeanSource(docs[a.path]).declarations[a.name]?.header===a.header);}
 for(const a of api.aliases){ck("private alias hash "+a.name,H.sha256(a.text)===a.sha256);ck("private alias exact "+a.name,docs[a.path].includes(a.text));ck("private alias target "+a.name,!!H.inspectLeanSource(docs[a.target_path]).declarations[a.target]);}
 for(const a of api.definitions){ck("full definition hash "+a.name,H.sha256(a.text)===a.sha256);ck("full definition exact "+a.name,docs[a.path].includes(a.text));}
 const core=JSON.parse(docs[dep.historical_core.path]);ck("historical core pin",H.sha256(docs[dep.historical_core.path])===dep.historical_core.sha256&&core.accepted_count===548);
 for(const p of dep.historical_exact_tuples){const row=core.pairs.find(x=>x.module===p.module);ck("historical accepted tuple "+p.module,!!row&&row.source_sha256===p.source_sha256&&row.object_sha256===p.object_sha256&&JSON.stringify(row.imports)===JSON.stringify(p.imports));ck("historical complete source "+p.module,H.sha256(docs[p.path])===p.source_sha256);}
 for(const p of dep.current_originals){
  const r=JSON.parse(docs[p.receipt_path]),v=JSON.parse(docs[p.result_path]);
  ck("current source "+p.tag,H.sha256(docs[p.source_path])===p.source_sha256);
  ck("current original receipt "+p.tag,H.sha256(docs[p.receipt_path])===p.receipt_sha256);
  ck("current original result "+p.tag,H.sha256(docs[p.result_path])===p.result_sha256);
  ck("original source identity "+p.tag,r.source_sha256===p.source_sha256&&v.source_sha256===p.source_sha256);
  ck("original object pin "+p.tag,r.olean_sha256===p.object_sha256&&v.object_sha256===p.object_sha256);
  ck("original two successful stages "+p.tag,r.passed===true&&r.source_unchanged===true&&r.steps.length===2&&r.steps[0].name==="compile"&&r.steps[1].name==="official_kernel_replay"&&r.steps.every(s=>s.exit_code===0));
  ck("original in-module audits "+p.tag,r.axiom_audit_passed===true&&JSON.stringify(Object.keys(r.axioms))===JSON.stringify(p.audits));
 }
 const parent=H.inspectLeanSource(docs["support/RootEightPhaseThirtyFiveOnePullback.lean"]);
 const oldHeader=parent.declarations["UniformCapLeftTailDynamics.PhaseThirtyFiveOnePullback.returning_phase35_five_third_one_sources"].header;
 const ownHeader=si.declarations["UniformCapLeftTailDynamics.PhaseThirtyFiveOneFollowingPort.returning_phase35_one_small_following"].header;
 const oldType=oldHeader.slice(oldHeader.indexOf("Head12CompleteTrace")).replace(/\\s+/g," ").replace(/ :=$/,"");
 ck("full original physical conclusion retained",ownHeader.replace(/\\s+/g," ").includes(oldType));
 ck("prior conclusion retained by value",src.includes("refine ⟨hprior,?_⟩"));
 ck("complete terminal10",src.includes("phase34AfterCell 1 M=N++[10]"));
 ck("complete terminal4",src.includes("phase36AfterFourteen (aligned (5::1::N) 0 1)=(6::S)++[4]"));
 ck("complete phase8 word",src.includes("(hPword : P=phase8Prefix R 8)"));
 ck("actual middle low inlet",src.includes("let U := aligned A (a/10) 1"));
 ck("same phase37 witness",src.includes("have hsame : V0=V := (List.cons.inj (h37old.symm.trans h37)).2"));
 ck("same phase39 word",src.includes("simpa only [h39] using hraw"));
 ck("explicit K10",src.includes("(hK10 : (Q 33).tail.tail.headD 0=10)"));
 ck("explicit small second hypotheses",src.includes("(hp6 : (Q 39).tail.headD 0≤6) (hp3 : (Q 39).tail.headD 0≠3)"));
 ck("paired physical public result",src.includes("(Q 39).tail.headD 0=2 ∧ exitCarry (Q 39).tail.tail.reverse 1=1 := by"));
 ck("actual derived carries",src.includes("one_small_following_scalar f n r")&&src.includes("let f := exitCarry N.reverse 1")&&src.includes("let n := exitCarry H.reverse 0")&&src.includes("let r := exitCarry R2.reverse 0"));
 ck("short word exclusions",src.includes("hNne rfl")&&src.includes("hSne rfl")&&src.includes("change (0:Nat)=1 at hHrev")&&src.includes("have hbad : (4:Nat)≤0"));
 const peer=JSON.parse(docs["adopted_reviews/one_pullback_cap_review.json"]);
 ck("full parent Cap peer",H.sha256(docs["adopted_reviews/one_pullback_cap_review.json"])==="e3cb763fcb13fa316cd1fa91822cbc329af3a813db34b0483eb650267ee2990a"&&peer.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API");
 ck("parent peer exact subject",peer.subject.source_sha256===H.sha256(docs["support/RootEightPhaseThirtyFiveOnePullback.lean"]));
 const original=JSON.parse(docs["evidence/one_pullback/original_result.json"]),context=JSON.parse(docs["evidence/one_pullback/accepted_context.json"]),assessment=JSON.parse(docs["evidence/one_pullback/accepted579_review.json"]);
 ck("actual parent577 context",context.count===577&&JSON.stringify(original.accepted_context)===JSON.stringify(context));
 ck("evidence-only579 adoption",assessment.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&assessment.accepted_count===579&&assessment.actual_execution_accepted_count===577&&assessment.new_original_standalone_passes===1&&assessment.proof_calls===0);
 for(const p of dep.current_originals){const r=JSON.parse(docs[p.receipt_path]);ck("only allowed original axioms "+p.tag,Object.values(r.axioms).every(a=>a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));}
 ck("one direct accepted supplier",si.imports.length===1&&si.imports[0]===original.module);
 ck("four exact current originals",dep.current_originals.length===4);
 ck("no sorry or native decisions",! /\\b(?:sorry|admit|native_decide|by_contra)\\b/.test(src));
 ck("no simproc in rewrite tactic",! /(?:rw|rewrite)\\s*\\[[^\\]]*Nat\\.reduce(?:Mod|Div|Add)/.test(src));
 const history=JSON.parse(docs["history/preflight63d_binding.json"]),oldManifest=JSON.parse(docs[history.original_manifest_path]),delta=JSON.parse(docs["preflight_delta.json"]);
 ck("exact original manifest pin",H.sha256(docs[history.original_manifest_path])===history.original_manifest_sha256);
 for(const row of oldManifest.files){const path=history.changed_preimages[row.path]||row.path,t=docs[path];ck("exact63d preimage "+row.path,typeof t==="string"&&H.sha256(t)===row.sha256&&H.utf8(t).length===row.bytes&&H.gitBlobOfText(t,H.utf8)===row.git_blob);}
 const priorSource=docs[history.changed_preimages["RootEightPhaseThirtyFiveOneFollowingPort.lean"]];
 ck("exact one-site forward",priorSource.split(delta.from).length===2&&priorSource.replace(delta.from,delta.to)===src);
 ck("exact one-site inverse",src.split(delta.to).length===2&&src.replace(delta.to,delta.from)===priorSource);
 const priorHeaders=H.inspectLeanSource(priorSource);
 ck("all fifteen prior headers unchanged",JSON.stringify(Object.fromEntries(Object.entries(priorHeaders.declarations).map(([n,d])=>[n,d.header])))===JSON.stringify(Object.fromEntries(Object.entries(si.declarations).map(([n,d])=>[n,d.header]))));
 ck("all imports and audits unchanged",JSON.stringify(priorHeaders.imports)===JSON.stringify(si.imports)&&JSON.stringify(priorHeaders.audits)===JSON.stringify(si.audits));
 ck("preflight not an observed failure",delta.status==="UNEXECUTED_PREFLIGHT_CORRECTION"&&history.no_native_attempt===true);
 return {schema:"p196-source-data-api-validation/v1",status:"PASS",execution_context:"CLOUD_V8_TEXT_DATA_ONLY",checks:checks.length,results:checks,compiler_calls:0,checker_calls:0,proof_replays:0,object_reads:0,numerical_census_calls:0};
};