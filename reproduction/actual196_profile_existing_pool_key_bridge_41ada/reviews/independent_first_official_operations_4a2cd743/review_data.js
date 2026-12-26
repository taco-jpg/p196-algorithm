function reviewExistingPoolOfficialData(F,H) {
  const failures=[],categories={};
  const check=(category,ok,label)=>{categories[category]=(categories[category]||0)+1;if(!ok)failures.push({category,label});};
  const J=p=>JSON.parse(F[p].raw),eq=(a,b)=>H.json(a)===H.json(b);
  const manifest=J("manifest"),p=J("plan.json"),r=J("requirements.json"),old=J("original_hosted_compile_source/requirements.json"),s=J("expected/plan.json");
  const f=J("frozen_inputs.json"),seed=J("plan_seed.json"),index=J("checkout_payload_index.json"),oldIndex=J("original_hosted_compile_source/checkout_payload_index.json");
  const inv=J("original_hosted_compile_source/compile_source/harness/import_inventory.json"),inputs=J("original_hosted_compile_source/compile_source/harness/execution_inputs.json"),endpoint=J("original_hosted_compile_source/compile_source/harness/endpoint_plan.json");
  const receipt=J("original_compile_evidence/compiler_stage_receipt.json"),report=J("original_compile_evidence/compiled_only_report.json"),actual=J("actual_compile_acceptance.json"),peer=J("original_compile_evidence/independent_strict_review.json");
  const root="/workspace/scratch/41adaf5a294f",d="profile_existing_pool_key_bridge/compile_repair_0001_checkout";
  const mod="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge",group="ProfileExistingPoolKeyBridge",namespace="Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.ExistingPool";
  const source="00408812c7e7188ae5c7e647e807d1832ec5cfb66cd2156473cd580a46505079",object="fbe1a6176d330c5952b6496569240f9df133abf099e298f4469bbcc0b3c9ebbd",short=["existing_pool_map","physical_clause_is_numeric","physical_clause_valid"];
  const current=new Map(r.destinations.map(x=>[x.path,x]));
  check("scope",p.module===mod&&p.module_count===1&&p.endpoint_count===3&&p.accepted_dependencies===86&&p.target_closure===87,"one module3 endpoints86/87");
  check("scope",p.source_sha256===source&&p.source_bytes===12160&&p.object_sha256===object&&p.object_bytes===508408,"exact original source/object");
  check("restoration",old.destinations.length===2356&&Object.keys(old.contents).length===1384&&r.destinations.length===2832&&current.size===2832&&Object.keys(r.contents).length===1590,"old/current boundary");
  for(const row of old.destinations)check("original_destination",eq(row,current.get(row.path)),row.path);
  for(const [key,value]of Object.entries(old.contents))check("original_locator",eq(value,r.contents[key]),key);
  check("runtime",eq(r.runtime,old.runtime)&&eq(r.artifacts,old.artifacts),"original runtime/artifacts unchanged");
  check("runtime",r.new_runtime_destination===root+"/"+d+"/hosted_official_runtime"&&!r.destinations.some(x=>x.path===r.new_runtime_destination||x.path.startsWith(r.new_runtime_destination+"/")),"fresh runtime disjoint");
  let total=0;
  for(const row of r.destinations){const content=r.contents[row.content_key];check("destination",row.path.startsWith(root+"/")&&!row.path.split("/").includes("..")&&!row.path.includes("\\"),row.path);check("destination",content&&row.sha256===row.content_key&&content.sha256===row.sha256&&content.bytes===row.bytes,row.path+" exact content");check("strict_file",eq(s.files[row.path.slice(root.length+1)],{sha256:row.sha256,bytes:row.bytes}),row.path);total+=row.bytes;}
  check("restoration",r.required_paths===2832&&p.protected_paths===2832&&r.distinct_payloads===1590&&p.distinct_payloads===1590&&r.required_bytes===total&&r.unique_bytes===Object.values(r.contents).reduce((n,x)=>n+x.bytes,0),"exact counts and byte sums");
  const oldMap={};
  for(const row of inputs.protected_files){check("compile_input",!Object.hasOwn(oldMap,row.path),row.path+" unique");oldMap[row.path]=row.sha256;}
  check("compile_input",Object.keys(oldMap).length===2356&&!Object.hasOwn(oldMap,root+"/"+s.modules[0].source),"2356 prior inputs exclude target");
  oldMap[root+"/"+s.modules[0].source]=source;
  check("compile_input",eq(oldMap,receipt.protected_inputs_before)&&eq(oldMap,receipt.protected_inputs_after)&&receipt.protected_inputs_unchanged===true&&Object.keys(oldMap).length===2357,"exact accepted before/after2357");
  for(const [path,pin]of Object.entries(oldMap))check("old_compile_protection",s.files[path.slice(root.length+1)]?.sha256===pin,path);
  check("genuine_result",receipt.status==="COMPILER_SUCCESS"&&receipt.returncode===0&&receipt.module===mod&&receipt.source_sha256===source&&receipt.object_sha256===object&&receipt.object_bytes===508408,"genuine compiled object");
  check("genuine_result",receipt.timeout_seconds===60&&receipt.virtual_memory_limit_bytes===8589934592&&receipt.official_replay===false&&receipt.old_import_build===false,"original compile scope");
  check("genuine_result",F["original_compile_evidence/compiler_stage_receipt.json"].id.sha256==="fe843383776608e79935ad67997eb6da7587f7892273b1e99b33525732eea76a"&&F["original_compile_evidence/independent_strict_review.json"].id.sha256==="8a1f3fa9189433fe8b6c99a8d12cadf5683f20b6f2cc9e183da6fd9af9088f02","accepted primary bytes");
  check("provenance",actual.source_commit==="5a7e4e9f2c8b2aa18ce66e47f4820d9a247ef3a5"&&actual.run_id===51897221114&&actual.job_id===160452092340&&actual.attempt===1&&actual.custody_commit==="e5d7b0af4d1a337317db4373c289c45c3505fc20","actual original provider origin");
  check("provenance",actual.new_target_compile_ordinal===2&&actual.changed_source_compile_ordinal===1&&actual.prior_original_compiler_calls===1&&actual.old_failed_source_recompiled===false&&actual.original_log_and_decoder_closed===true&&actual.original_artifact_acquisitions===0,"closed original history separated");
  for(const a of actual.independent_acceptance.assertions){let v=peer;for(const key of a.path){check("acceptance_selector",v!==null&&typeof v==="object"&&Object.hasOwn(v,key),a.path.join("."));v=v?.[key];}check("acceptance_value",eq(v,a.equals),a.path.join("."));}
  check("acceptance_value",actual.independent_acceptance.assertions.length===31&&peer.status==="PASS_PROFILE_EXISTING_POOL_KEY_BRIDGE_ORIGINAL_STRICT_COMPILE"&&peer.full_kernel_acceptance===false,"31 actual strict selectors");
  check("provenance",report.source_commit===actual.source_commit&&report.run_id===actual.run_id&&report.run_attempt===1&&report.source_sha256===source&&report.object_sha256===object&&report.object_bytes===508408&&report.official_replays===0&&report.fresh_imported_axiom_audits===0,"strict report still no official replay");
  for(const field of ["new_target_compile_ordinal","changed_source_compile_ordinal","prior_original_compiler_calls","old_failed_source_recompiled"])check("provenance",report[field]===actual[field],field);
  const pairs=Object.fromEntries(inv.modules.map(x=>[x.module,{source:x.source_sha256,object:x.object_sha256}]));
  check("closure",inv.modules.length===86&&Object.keys(pairs).length===86&&inv.accepted_dependency_modules===86&&inv.prospective_total_module_closure===87&&inv.source_bytes===12160&&inv.source_sha256===source&&!Object.hasOwn(pairs,mod),"86 exact accepted imports");
  const direct=["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause"];
  check("closure",eq(inv.direct_imports,direct)&&eq(inv.direct_p196_imports,direct),"only actual Numeric direct import");
  const sourceText=F["original_hosted_compile_source/compile_source/ProfileExistingPoolKeyBridge.lean.txt"].raw;
  const actualDirect=sourceText.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).split(/\s+/).filter(y=>y.startsWith("P196.")));
  check("closure",eq(actualDirect,direct)&&H.identity(sourceText).sha256===source&&H.identity(sourceText).bytes===12160,"exact target source import text");
  const graph=Object.fromEntries(inv.modules.map(x=>[x.module,x])),seen=new Set(),todo=direct.slice();
  while(todo.length){const name=todo.pop();if(seen.has(name))continue;check("closure_graph",!!graph[name],name);if(!graph[name])break;seen.add(name);todo.push(...graph[name].direct_p196_imports);if(seen.size>86)throw Error("Finite import graph exceeded");}
  check("closure_graph",seen.size===86&&Object.keys(graph).every(k=>seen.has(k)),"full exact transitive graph");
  const closure={...pairs,[mod]:{source,object}};
  check("closure",eq(s.accepted_module_pins,pairs)&&eq(s.closures,{[group]:closure})&&eq(report.complete_closure,closure),"same full87 closure");
  const full=Object.fromEntries(Object.entries(s.files).map(([path,pin])=>[path,pin.sha256]));
  for(const row of inv.modules)for(const key of ["source","object"]){check("import_protection",eq(s.files[row[key]],{sha256:row[key+"_sha256"],bytes:row[key+"_bytes"]}),row.module+" "+key);full[root+"/"+row[key]]=row[key+"_sha256"];}
  const restoration=J("reference/accepted_import_restoration.json");
  for(const row of restoration.protected_files)check("common_restoration",eq(s.files[row.path.slice(root.length+1)],{sha256:row.sha256,bytes:row.bytes}),row.path);
  check("common_restoration",restoration.status==="PASS_42_SOURCE_BOUND_CANONICAL_IMPORTS"&&restoration.module_count===42&&restoration.compile_calls===0&&restoration.kernel_replays===0&&restoration.ledger_writes===0,"accepted common metadata unchanged");
  check("protection_count",Object.keys(s.files).length===2832&&Object.keys(full).length===3004&&p.actual_official_expected_protection_entries===3004,"2832 plus172 aliases");
  check("endpoint",eq(endpoint.endpoints,short.map(x=>namespace+"."+x))&&eq(p.endpoints,endpoint.endpoints)&&endpoint.namespace===s.modules[0].namespace&&eq(s.modules[0].endpoints,short)&&endpoint.endpoint_count===3,"three original qualified endpoint names");
  const template=F["run_first_replay.py.template"].raw,helper=F["replay_owned_module.py"].raw;
  const ns=template.match(/helper\.NS = '([^']+)'/),suffix=template.match(/helper\.TARGETS = \{args\.name: \('([^']+)'/);
  const generatedNames=suffix?short.map(x=>"Agent104.DFASafety."+suffix[1]+"."+x):[];
  check("helper_name",ns&&ns[1]+group===mod,"exact helper module");
  check("helper_name",eq(generatedNames,endpoint.endpoints)&&eq(generatedNames,p.endpoints),"exact helper-qualified ordered audits");
  check("helper_name",helper.includes("names=['Agent104.DFASafety.'+space+'.'+e for e in eps]"),"actual helper expression");
  check("helper_name",eq(J("validation/helper_audit_name_check.json").helper_constructed_endpoints,generatedNames),"author name check independently agrees");
  const files={};for(const row of f.files){check("frozen_inventory",!Object.hasOwn(files,row.path)&&Object.keys(row).sort().join(",")==="bytes,path,sha256",row.path);files[row.path]={sha256:row.sha256,bytes:row.bytes};}
  check("frozen_inventory",f.files.length===2830&&eq(f.self_descriptor_files,["freeze_actual_plan.py","frozen_inputs.json"])&&Object.keys(seed.files).length===0,"2830 explicit plus2 self descriptors");
  for(const name of ["freeze_actual_plan.py","frozen_inputs.json"])files[d+"/official_gate/"+name]={sha256:F[name].id.sha256,bytes:F[name].id.bytes};
  const rendered={...seed,files:Object.fromEntries(Object.keys(files).sort().map(k=>[k,files[k]]))};
  check("source_render",JSON.stringify(rendered,null,2)+"\n"===F["expected/plan.json"].raw,"exact expected plan source-derived bytes");
  check("source_render",template.split("__ACTUAL_PLAN_SHA__").length===2&&template.replace("__ACTUAL_PLAN_SHA__",F["expected/plan.json"].id.sha256)===F["expected/run_first_replay.py"].raw,"exact one-literal wrapper");
  check("source_render",template.split(F["source_scope.py.inc"].raw).length===2,"one exact source-scope block");
  const ready=root+"/"+d+"/hosted_runtime/NATIVE_RUNTIME_READY.json",readySHA="af6cca1aff7d60ab099a578d2c3ce0fc910ade282995570a296dc2b692be2020";
  check("original_ready",current.get(ready)?.sha256===readySHA&&current.get(ready)?.bytes===4173&&F["original_compile_evidence/native_runtime_ready.json"].id.sha256===readySHA,"original READY unchanged");
  const required={},available=Object.fromEntries(index.entries.map(x=>[x.sha256,x]));
  function include(row){const expected={sha256:row.sha256,git_blob:row.blob,bytes:row.bytes};check("checkout_descriptor",row.repository==="taco-jpg/p196-algorithm"&&/^[0-9a-f]{40}$/.test(row.blob),"same repository");if(required[row.sha256])check("checkout_descriptor",eq(expected,required[row.sha256]),row.sha256+" repeated");required[row.sha256]=expected;}
  for(const row of Object.values(r.contents)){if(row.kind==="git_blob")include(row);else if(["gzip_decode","zip_member","base64_zip_member"].includes(row.kind))include(row.carrier);else check("payload_kind",["artifact_member","runtime_manifest_field"].includes(row.kind),row.kind);}
  check("checkout",eq(required,available)&&index.entries.length===1477&&Object.keys(available).length===1477,"all exact1477 checkout payloads/carriers");
  for(const row of oldIndex.entries)check("original_checkout",eq(row,available[row.sha256]),row.sha256);
  check("checkout",oldIndex.entries.length===1271&&index.total_payload_bytes===118619528&&index.maximum_payload_bytes===5361593&&index.entries.reduce((n,x)=>n+x.bytes,0)===118619528&&Math.max(...index.entries.map(x=>x.bytes))===5361593,"exact checkout size limits");
  check("checkout",index.origin_requirements.sha256===F["requirements.json"].id.sha256&&index.origin_requirements.bytes===F["requirements.json"].id.bytes,"current requirements pin");
  const manifestRows=new Map(manifest.files.map(x=>[x.path,x])),tree=J("tree"),treeRows=new Map(tree.tree.map(x=>[x.path,x]));
  for(const row of index.entries){const path="checkout_payloads/"+row.sha256,entry=treeRows.get(path),m=manifestRows.get(path);check("checkout_tree",entry?.sha===row.git_blob&&entry?.size===row.bytes&&entry?.mode==="100644"&&m?.git_blob===row.git_blob&&m?.sha256===row.sha256&&m?.bytes===row.bytes,path);}
  check("checkout_tree",treeRows.get("checkout_payloads")?.sha===index.git_tree,"exact checkout tree");
  const oldPrefix=d+"/original_hosted_compile_source/";
  for(const row of J("history/parent_source_inventory.json").files.filter(x=>!x.path.startsWith("checkout_payloads/"))){const alias=manifestRows.get("original_hosted_compile_source/"+row.path);check("parent_alias",alias?.git_blob===row.git_blob&&alias?.sha256===row.sha256&&alias?.bytes===row.bytes,row.path);check("parent_protection",eq(s.files[oldPrefix+row.path],{sha256:row.sha256,bytes:row.bytes}),row.path);}
  for(const field of ["actual_freezer_receipt","actual_official_run","actual_official_job","actual_official_artifact","actual_official_receipt"])check("future_unbound",p[field]===null,field);
  check("bounded_scope",p.source_recompiles===0&&p.old_import_compiles===0&&p.old_proof_replays===0&&p.per_stage_timeout_seconds===1200&&p.official_wrapper_outer_timeout_seconds===2460&&p.address_space_limit_bytes===8589934592&&p.lean_threads===1,"fixed no-recompile scope and limits");
  check("semantic_scope",p.invariant_existence_asserted===false&&p.full_native_cnf_equivalence_claimed===false&&p.native_enablement_bound===false&&p.native_pool_binding===null&&p.P196==="UNRESOLVED","conditional semantic claim preserved");
  return {schema:"p196-independent-existing-pool-official-data-checks-v1",checks:Object.values(categories).reduce((n,x)=>n+x,0),categories,failures,actual_helper_names:generatedNames,expected_protection_keys:Object.keys(full).length,source_only:true,subject_calls:0,freezer_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,original_intake_calls:0};
}
return reviewExistingPoolOfficialData;