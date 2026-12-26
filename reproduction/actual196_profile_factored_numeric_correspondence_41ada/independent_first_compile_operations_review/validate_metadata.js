function verify(x,H,C){
 const checks=[],ck=(label,ok)=>{checks.push({label,pass:!!ok});if(!ok)throw Error(label)},eq=(a,b)=>JSON.stringify(C(a))===JSON.stringify(C(b)),B=t=>unescape(encodeURIComponent(t)).length;
 const F=x.F,p=x.plan,m=x.manifest,r=x.requirements,i=x.inventory,b=x.base;
 ck("Immutable source",x.commit.sha==="f6670c8a0b8cc633c38f34c57a1a8e2f8f86bd78"&&x.commit.commit.tree.sha==="848b8732fb33cd978d18ca9c812b74d4369a9ae7");
 ck("Only 78 owned files changed",x.commit.files.length===78&&x.commit.files.every(v=>v.filename.startsWith(p.package+"/")));
 const tree=new Map(x.tree.tree.filter(v=>v.type==="blob").map(v=>[v.path,v]));
 ck("Untruncated 78-file tree",x.tree.truncated===false&&tree.size===78&&m.files.length===77);
 for(const v of m.files){ck("Git identity "+v.path,tree.get(v.path)?.sha===v.git_blob&&tree.get(v.path)?.size===v.bytes);if(F[v.path]!==undefined)ck("Raw identity "+v.path,H(F[v.path])===v.sha256&&B(F[v.path])===v.bytes);}
 let ops=0,subs=0;
 for(const a of x.derivations){let t=a.parent;const d=a.record;ck("Parent "+d.path,H(t)===d.parent.sha256&&B(t)===d.parent.bytes);
  for(const e of d.edits){const old=[];for(let q=0;(q=t.indexOf(e.before,q))>=0;q+=e.before.length)old.push(q);ck("Match "+d.path+":"+e.label,eq(old,e.original_offsets)&&old.length===e.replacements);
   const next=t.split(e.before).join(e.after),pos=old.map((q,j)=>q+j*(e.after.length-e.before.length));ck("Offsets "+d.path+":"+e.label,eq(pos,e.derived_offsets));
   let back=next;for(let j=pos.length-1;j>=0;j--){const q=pos[j];ck("Inverse span "+d.path+":"+e.label+":"+j,back.slice(q,q+e.after.length)===e.after);back=back.slice(0,q)+e.before+back.slice(q+e.after.length);}ck("Inverse "+d.path+":"+e.label,back===t);t=next;ops++;subs+=old.length;
  }ck("Complete derivative "+d.path,t===F[d.path]&&H(t)===d.derived.sha256&&B(t)===d.derived.bytes);
 }
 ck("Seven derivatives 69 operations 105 substitutions",x.derivations.length===7&&ops===69&&subs===105);
 const dest=new Map(r.destinations.map(v=>[v.path,v])),rows=new Map(i.modules.map(v=>[v.module,v]));
 ck("Complete restoration count",dest.size===2363&&r.destinations.length===2363&&Object.keys(r.contents).length===1388);
 ck("All 2340 old destinations retained",b.destinations.length===2340&&b.destinations.every(v=>eq(dest.get(v.path),v)));
 ck("All 1372 old payload descriptors retained",Object.keys(b.contents).length===1372&&Object.entries(b.contents).every(([k,v])=>eq(r.contents[k],v)));
 ck("Old artifact and runtime descriptors",eq(b.artifacts,r.artifacts)&&eq(b.runtime,r.runtime));
 ck("All destination payloads bound",r.destinations.every(v=>v.path.startsWith(x.ROOT+"/")&&!v.path.includes("/../")&&r.contents[v.content_key]?.sha256===v.sha256&&r.contents[v.content_key]?.bytes===v.bytes&&v.content_key===v.sha256));
 ck("87 imports and 88 closure",rows.size===87&&i.modules.length===87&&i.accepted_dependency_modules===87&&i.prospective_total_module_closure===88&&!rows.has(p.module));
 ck("All original 85 import fields retained",x.known.modules.length===85&&x.known.modules.every(v=>Object.entries(v).every(([k,t])=>eq(rows.get(v.module)?.[k],t))));
 ck("Only two ClauseSemantics path aliases changed",x.recovered.modules.every(v=>{const z=JSON.parse(JSON.stringify(v));if(z.module.endsWith(".ClauseSemantics")){z.source="anchored_successor_normalization/native/"+z.source;z.object="anchored_successor_normalization/native/"+z.object;}return eq(rows.get(z.module),z)}));
 const seen=new Set(),todo=[...i.direct_imports];while(todo.length){const n=todo.pop();if(seen.has(n))continue;ck("Closed import "+n,rows.has(n));seen.add(n);todo.push(...rows.get(n).direct_p196_imports)}ck("Exactly 87 reachable imports",seen.size===87);
 ck("Exact import pairs restored",i.modules.every(v=>["source","object"].every(k=>dest.get(x.ROOT+"/"+v[k])?.sha256===v[k+"_sha256"]&&dest.get(x.ROOT+"/"+v[k])?.bytes===v[k+"_bytes"])));
 ck("Full compile protection equals restoration",x.inputs.protected_files.length===2363&&new Set(x.inputs.protected_files.map(v=>v.path)).size===2363&&x.inputs.protected_files.every(v=>dest.get(v.path)?.sha256===v.sha256));
 const t=x.ROOT+"/anchored_successor_normalization/native/lean/"+p.module.replaceAll(".","/");
 ck("No new source or object restored",!dest.has(t+".lean")&&!dest.has(t+".olean"));
 const np={...x.numeric.accepted_module_pins,[x.numeric.modules[0].module]:{source:x.numeric.modules[0].source_sha256,object:x.numeric.modules[0].object_sha256}};
 ck("Accepted Numeric complete closure exact",Object.entries(np).every(([n,v])=>rows.get(n)?.source_sha256===v.source&&rows.get(n)?.object_sha256===v.object));
 ck("All original Numeric protections retained",Object.entries(x.numeric.protected_inputs).every(([n,v])=>dest.get(n.startsWith("/")?n:x.ROOT+"/"+n)?.sha256===v));

 const cl=x.contracts.clause_semantics,pub=JSON.parse(F["actual_dependency_evidence/clause_semantics/published_acceptance.json"]),sel=JSON.parse(F["actual_dependency_evidence/clause_semantics/selector.json"]),report=JSON.parse(F["actual_dependency_evidence/clause_semantics/verification.json"]);
 ck("ClauseSemantics published selector",eq(sel.value,pub.extensions[11])&&sel.source_file.sha256===H(F["actual_dependency_evidence/clause_semantics/published_acceptance.json"]));
 ck("ClauseSemantics actual object custody adopted",cl.accepted_module_key===x.custody.accepted_key&&cl.object_sha256===x.custody.object_sha256&&cl.object_bytes===x.custody.object_bytes&&x.custody.status==="PASS_EXACT_PUBLISHED_OBJECT_AND_ACCEPTED_KEY"&&report.phases.kernel_replay.accepted_module_keys[cl.module]===cl.accepted_module_key);
 ck("ClauseSemantics original kernel result",report.status==="passed"&&report.errors.length===0&&report.phases.kernel_replay.status==="passed"&&report.phases.kernel_replay.incomplete_count===0);
 ck("Original 22 ordered ClauseSemantics endpoints",eq(report.endpoint_audits.NativeCNFClauseCompleteness.requested.slice(0,22),cl.endpoints)&&cl.endpoints.length===22);
 const source=F["compile_source/ProfileFactoredNumericCorrespondence.lean.txt"],ep=JSON.parse(F["compile_source/harness/endpoint_plan.json"]);
 ck("Exact 18475B source and four endpoints",H(source)===p.source_sha256&&B(source)===18475&&eq([...source.matchAll(/^#print axioms (\S+)\s*$/gm)].map(v=>ep.namespace+"."+v[1]),p.endpoints));
 ck("Accepted source API verdict",x.sourcePeer.status==="PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_SOURCE_API"&&H(F["compile_source/independent_source_API_review.json"])===p.source_api_review_sha256);
 for(const[k,v]of Object.entries(x.request.expected_consumer_fields))if(k in p && k!=="status")ck("Consumer "+k,eq(v,p[k]));
 const names={plan_sha256:"plan.json",coordinator_sha256:"run_first_compile.py",source_review_sha256:"compile_source/independent_source_API_review.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",workflow_sha256:"workflow.yml.draft"};
 for(const[k,v]of Object.entries(names))ck("Bound consumer file "+k,x.request.expected_consumer_fields[k]===H(F[v]));
 const run=F["run_first_compile.py"],h=F["compile_source/harness/compile_new_module.py"];
 ck("Both exact postcompile sizes",run.split("plan['source_sha256'], 18475").length-1===2);
 ck("Fresh strict first attempt",h.includes('"-DwarningAsError=true"')&&h.includes('"-j1"')&&run.includes("not ROOT.exists()")&&run.includes("not STAGING.exists()")&&run.includes("GITHUB_RUN_ATTEMPT') == '1'"));
 ck("Strict resource limits",p.hosted_target_compile_limit===1&&p.first_timeout_seconds===60&&p.address_space_limit_bytes===8589934592&&p.stack_kib===262144&&p.old_import_compiles===0&&p.old_proof_replays===0&&p.official_replays===0);
 ck("Future actual identities null",["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"].every(k=>p[k]===null));
 return {schema:"p196-root-factored-first-compile-source-review-checks-v1",status:"PASS",check_count:checks.length,checks,source_only:true,compiler_calls:0,checker_calls:0,original_intakes:0,decoder_calls:0};
}
