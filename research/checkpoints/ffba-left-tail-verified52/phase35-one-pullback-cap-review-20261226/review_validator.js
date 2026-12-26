function validateJ1(H,p,b,cmp){
 const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const src=p["RootEightPhaseThirtyFiveOnePullback.lean"],i=H.inspectLeanSource(src),own=JSON.parse(p["complete_headers.json"]),dep=JSON.parse(p["dependency_bindings.json"]),api=JSON.parse(p["api_contracts.json"]),core=JSON.parse(p["evidence/accepted548/core548.json"]);
 ck("fixed source",H.sha256(src)==="f363c78be670588b30c859483d93713cadf5b179b9a13c1e45c4321cd60ad301"&&H.utf8(src).length===13110);
 ck("40 author files",Object.keys(p).length===40&&b.files.length===40);
 ck("actual comparison base",cmp.base_commit.sha===b.sole_parent&&cmp.merge_base_commit.sha===b.sole_parent);
 ck("actual exact40 path delta",cmp.files.length===40);
 for(const f of b.files){
  ck(f.path+" full bytes",H.sha256(p[f.path])===f.sha256&&H.utf8(p[f.path]).length===f.bytes);
  const x=cmp.files.find(x=>x.filename===b.prefix+"/"+f.path);
  ck(f.path+" actual immutable path",!!x&&x.sha===f.git_blob&&x.status==="added");
 }
 ck("direct import exact",JSON.stringify(i.imports)===JSON.stringify(dep.direct_imports));
 ck("two full audits",JSON.stringify(i.audits)===JSON.stringify(own.audits)&&i.audits.length===2);
 ck("eight declaration headers",Object.keys(i.declarations).length===8&&Object.keys(own.declarations).length===8);
 for(const [name,text] of Object.entries(own.declarations))ck(name+" exact header",i.declarations[name]?.header===text);
 ck("no admitted proof or foreign execution",!/\b(sorry|admit|unsafe|native_decide|run_cmd)\b/.test(src)&&!src.includes("#eval"));
 ck("exact historical548 core",H.sha256(p["evidence/accepted548/core548.json"])===dep.historical_core.sha256&&core.accepted_count===548);
 for(const t of dep.historical_exact_tuples){
  const x=core.pairs.find(x=>x.module===t.module);
  ck(t.module+" exact source/object/import tuple",!!x&&x.source_sha256===t.source_sha256&&x.object_sha256===t.object_sha256&&JSON.stringify(x.imports)===JSON.stringify(t.imports));
  ck(t.module+" full source text",H.sha256(p[t.path])===t.source_sha256&&H.utf8(p[t.path]).length===t.bytes);
  ck(t.module+" actual source imports",JSON.stringify(H.inspectLeanSource(p[t.path]).imports)===JSON.stringify(t.imports));
 }
 for(const x of dep.current_originals){
  const r=JSON.parse(p[x.receipt_path]),o=JSON.parse(p[x.result_path]);
  ck(x.tag+" exact receipt/result bytes",H.sha256(p[x.receipt_path])===x.receipt_sha256&&H.sha256(p[x.result_path])===x.result_sha256);
  ck(x.tag+" original source/object identity",r.source_sha256===x.source_sha256&&r.olean_sha256===x.object_sha256&&o.source_sha256===x.source_sha256&&o.object_sha256===x.object_sha256);
  ck(x.tag+" exact retained source",H.sha256(p[x.source_path])===x.source_sha256);
  ck(x.tag+" both original steps passed",r.passed===true&&r.source_unchanged===true&&r.steps.length===2&&r.steps.every(s=>s.exit_code===0));
  ck(x.tag+" exact in-module audit names",JSON.stringify(Object.keys(r.axioms).sort())===JSON.stringify(x.audits.slice().sort()));
  ck(x.tag+" allowed original audits",r.axiom_audit_passed===true&&Object.values(r.axioms).flat().every(a=>["propext","Quot.sound","Classical.choice"].includes(a)));
  ck(x.tag+" actual original context",o.accepted_context.count===x.original_context_count&&o.accepted_context.accepted_core_sha256===x.original_context_core_sha256);
 }
 for(const a of api.headers){ck(a.name+" header hash",H.sha256(a.header)===a.header_sha256);ck(a.name+" defining header",H.inspectLeanSource(p[a.path]).declarations[a.name]?.header===a.header);}
 for(const a of api.aliases){ck(a.name+" alias hash",H.sha256(a.text)===a.sha256);ck(a.name+" exact alias source",p[a.path].includes(a.text));ck(a.name+" target header present",!!H.inspectLeanSource(p[a.target_path]).declarations[a.target]);}
 for(const a of api.definitions){ck(a.name+" definition hash",H.sha256(a.text)===a.sha256);ck(a.name+" exact full defining text",p[a.path].includes(a.text));}
 for(const t of [
 "digits M (m/10)++[4+exitCarry M (m/10)]",
 "(a=10 ∧ m=1 ∧ exitCarry A.reverse 1=0 ∧ exitCarry L.reverse 1=0)",
 "(a=14 ∧ m=10 ∧ exitCarry A.reverse 1=1 ∧ exitCarry L.reverse 1=1)",
 "phase34AfterCell m M=N++[10] ∧ N.length=A.length",
 "(a=10 → 2≤N.headD 0)",
 "have hh : ([6] : List Nat)=[10]",
 "have hMword : M=aligned A 1 1",
 "have hAf : exitCarry A 1=1",
 "have hkeep := returning_phase33_head12_complete_coupling Q h",
 "refine ⟨hkeep,?_⟩",
 "OneHeadSources (Q 33).tail.tail (Q 34).tail.tail (Q 35).tail.tail",
 "simpa only [h33,hTb,h34,h35,List.tail_cons] using hraw"
 ])ck("same-word source obligation "+t,src.includes(t));
 ck("eleven saved coupled predicates",api.definitions.find(x=>x.name==="Head12CompleteTrace").text.split("∧").length===11);
 ck("no silent earlier K bound",!own.declarations[i.audits[0]].includes("≤10")&&!own.declarations[i.audits[1]].includes("Q 12"));
 return{schema:"p196-independent-source-data-validation/v1",status:"PASS",check_count:checks.length,checks,compiler_calls:0,checker_calls:0,object_reads:0,proof_replays:0,numerical_census_calls:0};
}
