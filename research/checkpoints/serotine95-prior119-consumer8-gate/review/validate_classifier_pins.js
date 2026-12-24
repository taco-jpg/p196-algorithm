function validateClassifierPins(x,texts,pins,priorResult,scope){
 const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const check=(v,msg)=>{if(!v)throw Error(msg);};
 const j=p=>JSON.parse(texts[p]),binding=p=>({bytes:pins[p].bytes,sha256:pins[p].sha256}),c=x.classifier;
 const mods=["P196.Actual196NongrowthAdjacency.OuterElevenNinePriorClocks","P196.Actual196NongrowthAdjacency.OuterElevenNinePriorCanonical","P196.Direct196Nongrowth.OuterElevenNinePriorFirstHit"];
 check(priorResult.status==="INDEPENDENT_STANDALONE_PRIOR5_ACCEPTANCE_VERIFIED","Original full evidence validation prerequisite");
 check(eq(c.modules.map(m=>m.module),mods),"Classifier order");
 check(c.status==="ACCEPTED_ORIGINAL_STANDALONE_ALL_THREE"&&c.acceptance==="STANDALONE_ACCEPTED_ALL_THREE","Classifier acceptance label");
 check(c.source_commit===priorResult.source_commit&&c.evidence_commit==="d2936d546310b3ce763ed49213694de9a66bf982"&&c.run_id===51680249835,"Source/evidence/run pins");
 check(c.archive.format==="zip"&&c.archive.artifact_id===17807250910&&c.archive.bytes===7740109&&c.archive.uncompressed_bytes===14177143,"Original ZIP metadata");
 check(c.archive.git_blob==="08c9d597f7a98104802aa2eebb56bb0df858ac88"&&c.archive.sha256==="7b229d7646ed2cd23d821ad76d5c0e583d8b7e4c1b6d4a6f96c927ad97533fc2","Original ZIP identity");
 const manifest=j(c.archive.manifest_member);
 check(pins[c.archive.manifest_member].sha256===c.archive.manifest_sha256&&c.archive.member_count===144&&c.archive.pinned_member_count===143,"Original manifest identity/count");
 check(Object.keys(manifest.files).length===143&&eq(Object.keys(pins).sort(),[...Object.keys(manifest.files),c.archive.manifest_member].sort()),"Complete original member set");
 for(const[p,v]of Object.entries(manifest.files))check(eq(binding(p),v),"Manifested original member "+p);
 for(const[field,path]of[["receipt_sha256",c.receipt_member],["context_sha256",c.context_member],["actual_run_sha256",c.actual_run_member]])check(pins[path].sha256===c[field],"Receipt identity "+field);
 const receipt=j(c.receipt_member),context=j(c.context_member),run=j(c.actual_run_member),oldScope=j("controls/scope.json");
 check(receipt.status===c.acceptance&&receipt.source_commit===run.source_commit&&run.source_commit===c.source_commit,"Original cohort identity");
 check(Number(run.github_run_id)===c.run_id&&Number(run.github_run_attempt)===1&&run.full_cohort_acceptance_present===true,"Actual run identity");
 check(receipt.endpoint_count===5&&receipt.explicit_imported_types===5&&receipt.strict_compilations===3&&receipt.official_same_object_replays===3&&receipt.native_processes===9&&receipt.old_source_object_files_unchanged===372,"Original cohort counts");
 for(const k of ["old_module_builds","old_module_replays","new_tool_builds","new_trace_files","new_ledger_entries"])check(receipt[k]===0,"Unexpected original activity "+k);
 check(receipt.canonical_verifier_invoked===false&&receipt.canonical_replay_ledger_used===false&&receipt.dependency_context_sha256===c.context_sha256,"Standalone boundary");
 check(eq(Object.keys(receipt.modules).sort(),[...mods].sort()),"Original module set");
 check(context.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"&&context.head===c.source_commit&&context.old_module_count===186&&context.source_object_files===372,"Original inherited context");
 for(const k of ["old_builds","old_replays","new_tool_builds"])check(context[k]===0,"Old execution count "+k);
 check(context.lake_trace_synthesized===false&&context.ledger_written===false,"Context trace/ledger");
 check(pins["controls/scope.json"].sha256===receipt.scope_sha256&&receipt.scope_sha256===context.scope_sha256,"Original scope identity");
 check(eq(oldScope.targets.map(m=>m.module),mods)&&eq(oldScope.targets.map(m=>m.endpoints.length),[2,2,1]),"Original scope order");
 const stages=new Set();
 for(let n=0;n<c.modules.length;n++){
  const item=c.modules[n],m=j(item.original_standalone_receipt_member),orig=oldScope.targets[n],v=priorResult.modules[n];
  check(item.acceptance==="STANDALONE_ACCEPTED_MODULE"&&item.accepted_source_commit===c.source_commit,"Per-module acceptance fields");
  check(eq(m,receipt.modules[item.module])&&m.status===item.acceptance&&m.source_commit===item.accepted_source_commit,"Original module receipt");
  check(m.source_sha256===item.source_sha256&&m.source_bytes===item.source_bytes&&eq(m.object,{bytes:item.object_bytes,sha256:item.object_sha256}),"Source/object binding");
  check(item.trace===null&&item.canonical_replay_key===null&&m.trace===null&&m.canonical_replay_key===null,"Null traces/keys");
  check(eq(m.endpoints,item.endpoints)&&m.explicit_imported_types===item.endpoints.length,"Endpoint/type inventory");
  check(m.old_module_builds===0&&m.old_module_replays===0&&m.canonical_verifier_invoked===false&&m.ledger_written===false,"Module acceptance mode");
  check(m.dependency_context_sha256===c.context_sha256&&m.checker.sha256===context.toolchain.checker.sha256,"Module context/checker");
  for(const f of ["module","source_sha256","source_bytes","source_git_blob","audit_sha256","audit_bytes","audit_git_blob","imports","endpoints"])check(eq(orig[f],item[f]),"Original frozen field "+f);
  const audit="actual-imported-audits/ImportedAudit"+(n+1)+".lean.txt";
  check(eq(binding(audit),{bytes:item.audit_bytes,sha256:item.audit_sha256})&&(texts[audit].match(/^example\b/gm)||[]).length===item.endpoints.length,"Original full-type audit");
  check(eq(v.source,{bytes:item.source_bytes,sha256:item.source_sha256})&&eq(v.object,m.object)&&eq(v.observed_axioms,m.observed_axioms)&&eq(v.stage_receipts,m.stage_receipts),"Previously verified actual native predicates");
  check(eq(m.stage_receipts.map(s=>s.name),["compile","replay","audit"].map(k=>String(n+1).padStart(2,"0")+"-"+k)),"Stage sequence");
  for(const s of m.stage_receipts){check(s.status==="PASS"&&!stages.has(s.name)&&pins["stages/"+s.name+".json"].sha256===s.sha256,"Original stage binding");stages.add(s.name);}
  for(const role of ["source","object"])check(eq(binding(item["original_"+role+"_member"]),{bytes:item[role+"_bytes"],sha256:item[role+"_sha256"]}),"Actual original "+role);
  const imports=texts[item.original_source_member].split(/\r?\n/).map(l=>l.trim()).filter(l=>l.startsWith("import ")).map(l=>l.slice(7));
  check(eq(imports,item.imports),"Actual source imports");
  check(!Object.keys(pins).some(p=>p.endsWith(item.module.replaceAll(".","/")+".trace")),"Classifier trace must be absent");
 }
 check(stages.size===9,"Complete original stage count");
 const closure=j("controls/StrongEntry_minimal_closure.json"),intake=j("controls/INTAKE.json"),old=[...closure.inherited,...closure.accepted003_targets,intake.prefix];
 check(old.length===186&&eq(old.map(m=>m.module).sort(),Object.keys(context.dependencies).sort()),"Original 186-module context");
 for(const m of old){const d=context.dependencies[m.module];check(eq(d.source,{bytes:m.source_bytes,sha256:m.source_sha256})&&eq(d.object,{bytes:m.object_bytes,sha256:m.object_sha256}),"Original dependency bindings "+m.module);}
 for(const k of ["lean","checker"])check(context.toolchain[k].sha256===closure.toolchain[k].sha256,"Original runtime "+k);
 check(context.checker_source_commit===closure.runtime.checker_commit,"Checker source");
 const graph=Object.fromEntries([...old,...x.known_accepted_modules,...c.modules,...scope.targets].map(m=>[m.module,m])),seen=new Set();
 function visit(m){if(m==="Init"||m==="Std"||seen.has(m))return;check(!!graph[m],"Missing import "+m);seen.add(m);for(const d of graph[m].imports)visit(d);}
 for(const t of scope.targets)visit(t.module);
 check(Object.keys(graph).length===196&&seen.size===196,"Exact 193+3 import graph");
 return {status:"PASS_CLASSIFIER_DATA_PREDICATES",old_original_members:144,old_manifest_pins:143,accepted_modules:3,accepted_endpoints:5,original_stage_receipts:9,original_full_type_examples:5,inherited_context_modules:186,recorded_original_source_object_bindings:372,next_context_old_modules:193,reachable_modules_including_targets:196,trace_and_canonical_key_null:true,python_execution:false,native_calls:0,filesystem_restoration_executed:false,guard_bypass:false,full_require_ready_remains_blocked_until_root_freeze:true};
}
