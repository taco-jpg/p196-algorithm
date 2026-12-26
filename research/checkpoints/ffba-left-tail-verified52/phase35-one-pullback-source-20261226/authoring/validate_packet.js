return function validate(docs,input,H) {
 const checks=[];const ck=(n,b)=>{checks.push({name:n,pass:!!b});if(!b)throw Error(n);};
 for(const p of input.files){const t=docs[p.path];ck("SHA "+p.path,H.sha256(t)===p.sha256);ck("bytes "+p.path,H.utf8(t).length===p.bytes);ck("Git "+p.path,H.gitBlobOfText(t,H.utf8)===p.git_blob);}
 const registry=JSON.parse(docs["registry.json"]),src=docs["RootEightPhaseThirtyFiveOnePullback.lean"],si=H.inspectLeanSource(src),dep=JSON.parse(docs["dependency_bindings.json"]),api=JSON.parse(docs["api_contracts.json"]);
 ck("subject source pin",H.sha256(src)===registry.source.sha256);ck("subject two audits",si.audits.length===2);ck("subject eight declarations",Object.keys(si.declarations).length===8);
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
 ck("terminal10 literal",src.includes("phase34AfterCell m M=N++[10]"));
 ck("actual low quotient literal",src.includes("digits M (m/10)++[4+exitCarry M (m/10)]"));
 ck("both original arms retained",src.includes("a=10 ∧ m=1 ∧ exitCarry A.reverse 1=0")&&src.includes("a=14 ∧ m=10 ∧ exitCarry A.reverse 1=1"));
 ck("conditional next-cell bound",src.includes("(a=10 → 2≤N.headD 0)"));
 ck("same literal physical suffixes",src.includes("OneHeadSources (Q 33).tail.tail (Q 34).tail.tail (Q 35).tail.tail"));
 ck("complete old trace retained",src.includes("Head12CompleteTrace Q ∧")&&src.includes("refine ⟨hkeep,?_⟩"));
 ck("no sorry source",!/\bsorry\b/.test(src));
 return {schema:"p196-source-data-api-validation/v1",status:"PASS",execution_context:"CLOUD_V8_TEXT_DATA_ONLY",checks:checks.length,results:checks,compiler_calls:0,checker_calls:0,proof_replays:0,object_reads:0,numerical_census_calls:0};
};