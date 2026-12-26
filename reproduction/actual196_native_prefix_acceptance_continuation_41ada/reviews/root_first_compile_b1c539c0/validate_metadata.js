function reviewPrefixCompile(i,H){
 const checks=[];const ck=(name,ok)=>checks.push({name,ok:!!ok});const bytes=s=>unescape(encodeURIComponent(s)).length;
 const canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const raw=i.raw,old=i.old_raw,j=p=>JSON.parse(raw[p]),q=i.request,m=i.manifest,required=q.required_review_fields;
 const tree=Object.fromEntries(i.tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 ck("exact source commit",i.commit.sha===i.subject&&i.commit.tree.sha==="f3f6ab3aeb3a4c900f102c32a601150556b3d405"&&i.commit.parents.length===1&&i.commit.parents[0].sha==="67ddeea7b01af92bb35d07784ea0865c78e406d0");
 ck("exact nontruncated210file scope",i.tree.sha==="666f72e73c3d1350d16aa4bdf92cdd1664272692"&&!i.tree.truncated&&Object.keys(tree).length===210&&m.files.length===208);
 for(const r of m.files)ck("tree:"+r.path,tree[r.path]?.sha===r.git_blob&&tree[r.path]?.size===r.bytes&&tree[r.path]?.mode==="100644");
 ck("request identity",tree["review_request.json"]?.sha==="e729872e10f66bb08b05ef1aa8ffab3de31a55ee"&&H(i.request_raw)==="626d5bc241ca7cd99bbb29aff105ed709fa66d106a090ca56fb845ddc803ec4c");
 ck("manifest identity",tree["source_manifest.json"]?.sha==="85cb389f5a6c2d92adc7b01f2d98e2c30fac4d8e"&&H(i.manifest_raw)===required.source_manifest_sha256);
 for(const[path,s]of Object.entries(raw)){const r=m.files.find(x=>x.path===path);ck("raw:"+path,r&&H(s)===r.sha256&&bytes(s)===r.bytes);}
 const historical=i.old_tree.tree.filter(x=>x.type==="blob");ck("122 retained accepted files",historical.length===122);
 for(const x of historical){const z=tree["history/accepted_constructor_operations_054302d6/"+x.path];ck("retained parent:"+x.path,z?.sha===x.sha&&z?.size===x.size);}
 let ops=0,subs=0;
 for(const item of q.derivations){const d=j(item.record);let f=old[item.path];ck("accepted parent:"+item.path,H(f)===item.parent.sha256&&bytes(f)===item.parent.bytes);ck("current pin:"+item.path,H(raw[item.path])===item.current.sha256&&bytes(raw[item.path])===item.current.bytes);
 for(const op of d.operations){ck("forward count:"+item.path+":"+ops,op.before.length>0&&f.split(op.before).length-1===op.count);f=f.split(op.before).join(op.after);ops++;subs+=op.count;}
 ck("exact forward:"+item.path,f===raw[item.path]);let b=f;
 for(const op of [...d.operations].reverse()){ck("inverse count:"+item.path+":"+op.before,b.split(op.after).length-1===op.count);b=b.split(op.after).join(op.before);}
 ck("exact inverse:"+item.path,b===old[item.path]);}
 ck("seven executable derivatives",q.derivations.length===7&&ops===42&&subs===93);
 function block(s,n){const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_0-9]+)[^\n]*(?:\n|$)/gm)],k=a.findIndex(x=>x[1]===n);if(k<0)return null;let e=k+1<a.length?a[k+1].index:s.length;const z=s.slice(a[k].index,e),h=z.indexOf("\n")+1,b=z.slice(h).search(/^[^\s#].*$/m);if(b>=0)e=a[k].index+h+b;return s.slice(a[k].index,e);}
 const spans=j("validation/unchanged_source_spans.json");ck("34 unchanged program blocks",spans.unchanged.length===34);
 for(const z of spans.unchanged){const a=block(old[z.path],z.name),b=block(raw[z.path],z.name);ck("unchanged block:"+z.path+":"+z.name,b!==null&&a===b&&H(b)===z.current.sha256&&bytes(b)===z.current.bytes&&eq(z.current,z.parent));}
 for(const path of ["helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"])ck("unchanged runtime helper:"+path,raw[path]===old[path]);
 for(const[path,pin]of Object.entries(q.immutable_source_pins)){const s=path==="source_manifest.json"?i.manifest_raw:raw[path];ck("immutable source pin:"+path,typeof s==="string"&&H(s)===pin.sha256&&bytes(s)===pin.bytes);}

 const plan=j("plan.json"),inventory=j("compile_source/harness/import_inventory.json"),inputs=j("compile_source/harness/execution_inputs.json"),endpoints=j("compile_source/harness/endpoint_plan.json"),requirements=j("requirements.json"),api=j("compile_source/independent_source_API_review.json"),sourceInv=j("reference/accepted_source_inventory.json"),contract=j("compile_source/first_compile_contract.json"),accepted=j("accepted_imports.json"),index=j("checkout_payload_index.json"),transport=j("checkout_transport_contract.json");
 ck("exact new Lean source",H(raw["compile_source/PrefixAcceptanceContinuation.lean.txt"])==="63242033ad3fb1ac8ab98c2820a1ed5cca1f1d5395059296f68d221b4748c1e0"&&bytes(raw["compile_source/PrefixAcceptanceContinuation.lean.txt"])===17527);
 ck("Root source API unchanged",H(raw["compile_source/independent_source_API_review.json"])==="00c7b5599c3f9c85eff8dcfee2ec7a0b8c7576bdd9dc64614776b16259a13c95"&&api.reviewed_commit==="e68b1d257faea4c66e647d710580ae0a768dea40"&&api.all_checks_pass===true);
 ck("source and four endpoints bound",plan.source_sha256===api.source_sha256&&plan.source_bytes===17527&&eq(plan.endpoints,api.endpoints)&&eq(endpoints.endpoints,api.endpoints)&&api.endpoint_count===4);
 ck("30 accepted imports and31closure",inventory.modules.length===30&&sourceInv.modules.length===30&&plan.accepted_dependencies===30&&plan.target_closure===31&&sourceInv.pending_import_modules.length===0);
 const priorInv=JSON.parse(old["compile_source/harness/import_inventory.json"]);
 for(const row of inventory.modules){const oldrow=priorInv.modules.find(x=>x.module===row.module);ck("accepted source pair:"+row.module,oldrow&&row.source_sha256===oldrow.source_sha256&&row.object_sha256===oldrow.object_sha256&&row.source_bytes===oldrow.source_bytes&&row.object_bytes===oldrow.object_bytes);}
 ck("Constructor not imported",!inventory.modules.some(x=>x.module.endsWith(".Seed196Constructor"))&&transport.constructor_is_not_an_import===true);
 ck("67 reviewed protected inputs",inputs.protected_files.length===67&&requirements.destinations.length===67&&accepted.protected_files.length===60&&plan.prospective_compile_protection_entries===68);
 const beforeAccepted=JSON.parse(old["accepted_imports.json"]);ck("60 old accepted paths unchanged",eq(accepted.protected_files,beforeAccepted.protected_files));
 for(const row of inputs.protected_files){const d=requirements.destinations.find(x=>x.path===row.path);ck("destination agrees:"+row.path,d&&d.sha256===row.sha256&&d.bytes===row.bytes);const content=d&&requirements.contents[d.content_key];ck("locator content agrees:"+row.path,content&&content.sha256===row.sha256&&content.bytes===row.bytes);}
 ck("no target object in inputs",requirements.new_target_object_in_inputs===false&&inputs.protected_files.every(x=>!x.path.endsWith("/PrefixAcceptanceContinuation.olean")));
 ck("two exact runtime artifacts",eq(requirements.artifacts.map(x=>x.artifact_id).sort(),[17786433755,17789011542])&&requirements.artifacts.length===2);
 ck("37 checkout payloads",index.entries.length===37&&index.entry_count===37&&index.git_tree==="29fb5d0817aa1dc984b1e8742bf36c2ca5703b7b"&&index.total_payload_bytes===5300069);
 for(const row of index.entries){const t=tree["checkout_payloads/"+row.sha256];ck("checkout payload:"+row.sha256,t?.sha===row.git_blob&&t?.size===row.bytes);}
 ck("payload total exact",index.entries.reduce((n,x)=>n+x.bytes,0)===index.total_payload_bytes);
 ck("strict resource limits",plan.first_timeout_seconds===60&&plan.per_attempt_maximum_seconds===1200&&plan.per_attempt_maximum_seconds===JSON.parse(old["plan.json"]).per_attempt_maximum_seconds&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144);
 for(const field of ["old_import_compiles","old_proof_replays","official_replays","fresh_imported_axiom_audits","solver_calls","native_queries"])ck("zero source preparation "+field,plan[field]===0);
 ck("actual execution fields null",plan.first_compile_run_id===null&&plan.first_compile_job_id===null&&plan.actual_compile_receipt===null&&plan.actual_object===null);
 ck("source-only review",q.compiler_calls===0&&q.checker_calls===0&&q.proof_calls===0&&q.original_log_reads===0&&q.archive_reads===0&&q.workflow_activations===0&&q.execution_authorized===false);
 ck("separate Constructor gate retained",q.activation_precondition.external_activation_gate===true&&q.activation_precondition.mathematical_import_dependency===false&&q.activation_precondition.actual_successful_compile_receipt===null&&transport.activation_precondition.external_activation_gate===true);
 ck("genuine Constructor gate now satisfied",i.constructor_strict_acceptance.all_checks_pass&&i.constructor_strict_acceptance.constructor_external_compile_acceptance_gate_satisfied&&i.constructor_strict_acceptance.strict_peer_commit==="68cda57e09a18cf059a3a649c184faecda06989c");

 const hashPaths={plan_sha256:"plan.json",coordinator_sha256:"run_first_compile.py",source_manifest_sha256:null,restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",compile_contract_sha256:"compile_source/first_compile_contract.json",acceptance_contracts_sha256:"acceptance_contracts.json",source_api_review_sha256:"compile_source/independent_source_API_review.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json"};
 const dispatchHashes={};for(const[k,path]of Object.entries(hashPaths)){const sha=H(path===null?i.manifest_raw:raw[path]);dispatchHashes[k]=sha;ck("required hash:"+k,required[k]===sha);}
 const co=raw["run_first_compile.py"],blockMatch=co.match(/    bindings = \{([\s\S]*?)\}\n    for key, value in bindings.items\(\):/);ck("literal dispatch dictionary present",!!blockMatch);
 const named=blockMatch?[...blockMatch[1].matchAll(/'([a-z0-9_]+)'\s*:/g)].map(x=>x[1]):[];
 ck("exact19 actual dispatch hashes",named.length===19&&eq([...named].sort(),Object.keys(hashPaths).sort()));
 const direct=[...new Set([...co.matchAll(/(?<![A-Za-z0-9_])dispatch\['([^']+)'\]/g)].map(x=>x[1]))];
 ck("four direct dispatch fields",eq(direct,["independent_review_sha256","schema","mode","expected_parent"]));
 ck("coordinator frozen plan constant",co.match(/^PLAN_SHA\s*=\s*['"]([^'"]+)['"]/m)?.[1]===H(raw["plan.json"]));
 ck("two17527-byte postcompile guards",co.includes("source_snapshot = checked(stage / 'source.lean.snapshot', plan['source_sha256'], 17527)")&&co.includes("checked(TARGET, plan['source_sha256'], 17527)"));ck("actual first compile60seconds",plan.compiler_command[plan.compiler_command.indexOf("--seconds")+1]==="60");
 const docs={plan,contract,inputs,inventory,requirements,binding:j("dependency_binding.json"),contracts:j("acceptance_contracts.json"),source_review:api,source_inventory:sourceInv,import_receipt:accepted};
 const consumers=[];for(const program of q.derivations.map(x=>x.path)){const seen=new Set();for(const x of raw[program].matchAll(/(?<![A-Za-z0-9_])(plan|contract|inputs|inventory|requirements|binding|contracts|source_review|source_inventory|import_receipt)\['([A-Za-z0-9_]+)'\]/g)){const key=x[1]+"."+x[2];if(seen.has(key))continue;seen.add(key);ck("actual JSON consumer:"+program+":"+key,Object.hasOwn(docs[x[1]],x[2]));consumers.push({source:program,document:x[1],selector:x[2]});}}
 ck("all136 actual JSON selectors",consumers.length===136&&eq(consumers,j("validation/source_derived_consumer_audit.json").named_json_consumers));
 ck("no placeholder Lean declarations",!/(^|\s)(sorry|admit|axiom)\b/m.test(raw["compile_source/PrefixAcceptanceContinuation.lean.txt"]));
 return{schema:"p196-root-prefix-acceptance-operations-review-result-v1",all_checks_pass:checks.every(x=>x.ok),check_count:checks.length,checks,dispatch_hashes:dispatchHashes,actual_named_dispatch_keys:named,direct_dispatch_fields:direct,actual_json_consumers:consumers.length,operations:ops,substitutions:subs,constructor_external_gate_satisfied:i.constructor_strict_acceptance.all_checks_pass,source_only:true,subject_calls:0,compiler_calls:0,checker_calls:0,original_intake_calls:0,P196:"UNRESOLVED"};
}
