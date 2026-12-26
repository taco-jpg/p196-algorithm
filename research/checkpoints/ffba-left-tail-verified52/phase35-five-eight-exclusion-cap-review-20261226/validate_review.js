function validateJ8Peer(p, rows, api, deps, H) {
 const checks=[]; const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const source=p["RootEightPhaseThirtyFiveFiveEightExclusion.lean"], ins=H.inspectLeanSource(source);
 ck("current subject SHA",H.sha256(source)==="54485e0441c7b0b434ba523688e49ebe6aabeea4a9042290911a5049df682fb7");
 ck("current subject bytes",H.utf8(source).length===11676);
 for(const x of rows){ck("full content identity "+x.relative_path,H.sha256(p[x.relative_path])===x.sha256&&H.utf8(p[x.relative_path]).length===x.bytes);}
 const m=JSON.parse(p["manifest.json"]);for(const x of m.files)ck("manifest membership "+x.path,H.sha256(p[x.path])===x.sha256&&H.utf8(p[x.path]).length===x.bytes&&rows.some(r=>r.relative_path===x.path&&r.git_blob===x.git_blob));
 ck("only one exact current import",JSON.stringify(ins.imports)===JSON.stringify(deps.direct_imports));
 ck("three endpoint audits",ins.audits.length===3);
 const registry=JSON.parse(p["registry.json"]);
 ck("registry exact source",registry.source.sha256===H.sha256(source)&&registry.source.bytes===H.utf8(source).length);
 for(const e of registry.endpoints)ck("complete endpoint "+e.name,ins.declarations[e.name]?.header===e.header);
 ck("no proof placeholders or untrusted computation",!/(?:\bsorry\b|\badmit\b|\baxiom\b|native_decide|unsafe)/.test(source));
 for(const a of api.headers){const d=H.inspectLeanSource(p[a.path]).declarations[a.name];ck("full supplier header "+a.name,d?.header===a.header&&H.sha256(a.header)===a.header_sha256);}
 for(const a of api.aliases){ck("exact private alias "+a.name,p[a.path].includes(a.text)&&H.sha256(a.text)===a.sha256&&api.headers.some(h=>h.name===a.target&&h.path===a.target_path));}
 for(const a of api.definitions)ck("full definition "+a.name,p[a.path].includes(a.text)&&H.sha256(a.text)===a.sha256);
 const core=JSON.parse(p[deps.historical_core.path]);ck("historical core548 exact",core.accepted_count===548&&core.pairs.length===548&&H.sha256(p[deps.historical_core.path])===deps.historical_core.sha256);
 for(const x of deps.historical_exact_tuples){const q=core.pairs.find(q=>q.module===x.module);ck("historical source/object/import tuple "+x.module,!!q&&q.source_sha256===x.source_sha256&&q.object_sha256===x.object_sha256&&JSON.stringify(q.imports)===JSON.stringify(x.imports));ck("historical full source matches tuple "+x.module,H.sha256(p[x.path])===x.source_sha256&&H.utf8(p[x.path]).length===x.bytes&&JSON.stringify(H.inspectLeanSource(p[x.path]).imports)===JSON.stringify(x.imports));}
 for(const x of deps.current_originals){
  const r=JSON.parse(p[x.receipt_path]),a=JSON.parse(p[x.result_path]);
  ck("current source pin "+x.tag,H.sha256(p[x.source_path])===x.source_sha256);
  ck("original receipt bytes "+x.tag,H.sha256(p[x.receipt_path])===x.receipt_sha256&&r.module===x.module&&r.source_sha256===x.source_sha256&&r.olean_sha256===x.object_sha256);
  ck("original compile/replay success "+x.tag,r.passed===true&&r.source_unchanged===true&&r.steps.length===2&&r.steps[0].name==="compile"&&r.steps[0].exit_code===0&&r.steps[1].name==="official_kernel_replay"&&r.steps[1].exit_code===0);
  ck("actual in-module audits "+x.tag,r.axiom_audit_passed===true&&JSON.stringify(Object.keys(r.axioms).sort())===JSON.stringify([...x.audits].sort())&&Object.values(r.axioms).every(a=>a.every(q=>["propext","Quot.sound","Classical.choice"].includes(q))));
  ck("original result context "+x.tag,H.sha256(p[x.result_path])===x.result_sha256&&a.source_sha256===x.source_sha256&&a.object_sha256===x.object_sha256&&a.receipt_sha256===x.receipt_sha256&&a.accepted_context.count===x.original_context_count&&a.accepted_context.accepted_core_sha256===x.original_context_core_sha256&&a.accepted_context.accepted_compilations===0&&a.accepted_context.accepted_replays===0);
 }
 ck("adopted complete coupled peer",H.sha256(p["adopted_reviews/coupled_cap_peer.json"])==="8e864192cd5a506347b0a3d5ddd3a8ebbd504a90303d003b014343e462720d89");
 ck("old eleven-field predicate retained",registry.endpoints[2].header.includes("Head12CompleteTrace Q ∧")&&source.includes("refine ⟨hkeep,?_⟩")&&source.includes("have hcopy := hkeep"));
 ck("one physical supplier choice",(source.match(/have hkeep := returning_phase33_head12_complete_coupling Q h/g)||[]).length===1);
 ck("literal phase37 witness identified",source.includes("have hsame : V0=V := (List.cons.inj (h37old.symm.trans h37)).2"));
 ck("actual old following outlet projected",source.includes("rw [hfive] at hk")&&source.includes("simpa only [h39] using h39zero"));
 ck("actual source reverse0 retained",source.includes("hsource : (a+n)/10=0")&&source.includes("let n := exitCarry A.reverse 0"));
 ck("actual aligned tail carry retained",source.includes("let r := exitCarry I.reverse 0")&&source.includes("have hI : bounded I"));
 ck("empty J handled",source.includes("have hbad : (0:Nat)=8"));
 ck("empty S retains terminal4",source.includes("have hbad : (4:Nat)=8+f"));
 ck("phase36 true low1 after10 retained",source.includes("phase36AfterFourteen (10::(16+f)::I)")&&source.includes("(b+(a+1)/10)%10"));
 ck("full phase36 terminal equation retained",source.includes("phase36AfterFourteen (aligned (5::J) 0 1)=(w::S)++[4]"));
 ck("complete phase38 input retained",source.includes("hLword : L=phase8Prefix R 8"));
 ck("output is only the assigned exclusion",registry.endpoints[2].header.includes("((Q 35).tail.headD 0=5 → (Q 35).tail.tail.headD 0≠8)"));
 ck("no constructor witness replacement",source.includes("simpa only [h35,List.tail_cons] using hnew"));
 return {status:"PASS_ALL_INDEPENDENT_TEXT_AND_METADATA_CHECKS",checks,count:checks.length,subject_headers:ins.declarations,audits:ins.audits};
}
