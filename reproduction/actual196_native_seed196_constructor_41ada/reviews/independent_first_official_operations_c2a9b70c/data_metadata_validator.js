function reviewConstructorOfficialData(F,H,I) {
  const failures=[],categories={},notes=[];
  const check=(cat,ok,label)=>{categories[cat]=(categories[cat]||0)+1;if(!ok)failures.push({category:cat,label});};
  const J=p=>JSON.parse(F[p].raw),eq=(a,b)=>H.json(a)===H.json(b);
  const p=J("plan.json"),r=J("requirements.json"),old=J("original_hosted_compile_source/requirements.json"),s=J("expected/plan.json");
  const frozen=J("frozen_inputs.json"),seed=J("plan_seed.json"),idx=J("checkout_payload_index.json"),oldidx=J("original_hosted_compile_source/checkout_payload_index.json");
  const O="original_hosted_compile_source/",inv=J(O+"compile_source/harness/import_inventory.json"),inputs=J(O+"compile_source/harness/execution_inputs.json"),ep=J(O+"compile_source/harness/endpoint_plan.json");
  const receipt=J("original_compile_evidence/compiler_stage_receipt.json"),report=J("original_compile_evidence/compiled_only_report.json"),bind=J("actual_compile_acceptance.json"),peer=J("original_compile_evidence/independent_strict_review.json");
  const manifest=J("manifest"),mr=new Map(manifest.files.map(x=>[x.path,x])),tree=J("tree"),tr=new Map(tree.tree.map(x=>[x.path,x]));
  const root="/workspace/scratch/41adaf5a294f",d="native_seed196_constructor/first_compile",mod="P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor",group="Seed196Constructor";
  const source="557f1c62e12dbb2dc7413dd61cdc141b9b6fcc34d63812436bb2447731b1a2e2",object="b60dd4eed29c794064a5e8d1e9a32a08c3db8dfff4cd80b81c4ee570a704b994";
  const ns="Agent104.DFASafety.NativeCNF.Seed196Constructor",eps=["constructor196_facts_sound","constructor196_rules_checked","constructor196_relabel","constructor196_same_assignment"];
  const dest=new Map(r.destinations.map(x=>[x.path,x]));
  check("scope",p.module===mod&&p.module_count===1&&p.endpoint_count===4&&p.accepted_dependencies===30&&p.target_closure===31,"one module four endpoints 30/31");
  check("scope",p.source_sha256===source&&p.source_bytes===14445&&p.object_sha256===object&&p.object_bytes===1417416,"original strict target identity");
  check("restoration",old.destinations.length===71&&Object.keys(old.contents).length===71&&r.destinations.length===352&&dest.size===352&&Object.keys(r.contents).length===228,"71 originals become352 paths/228 payloads");
  for(const x of old.destinations)check("original_destination",eq(x,dest.get(x.path)),x.path);
  for(const [key,x]of Object.entries(old.contents))check("original_locator",eq(x,r.contents[key]),key);
  check("runtime",eq(r.runtime,old.runtime)&&eq(r.artifacts,old.artifacts)&&eq(r.artifacts.map(x=>x.artifact_id),[17786433755,17789011542]),"accepted runtime and common-import carriers unchanged");
  check("runtime",r.new_runtime_destination===root+"/"+d+"/hosted_official_runtime"&&r.destinations.every(x=>x.path!==r.new_runtime_destination&&!x.path.startsWith(r.new_runtime_destination+"/")),"fresh official runtime disjoint");
  let total=0;
  for(const x of r.destinations){
    const content=r.contents[x.content_key];
    check("destination",x.path.startsWith(root+"/")&&!x.path.split("/").includes("..")&&!x.path.includes("\\"),x.path);
    check("content",content&&x.content_key===x.sha256&&content.sha256===x.sha256&&content.bytes===x.bytes,x.path);
    check("plan_protection",eq(s.files[x.path.slice(root.length+1)],{sha256:x.sha256,bytes:x.bytes}),x.path);
    total+=x.bytes;
  }
  check("sums",r.required_paths===352&&p.protected_paths===352&&r.distinct_payloads===228&&p.distinct_payloads===228&&r.required_bytes===total&&r.unique_bytes===Object.values(r.contents).reduce((n,x)=>n+x.bytes,0),"exact cardinalities and byte sums");
  const original={};
  for(const x of inputs.protected_files){check("compile_input",!Object.hasOwn(original,x.path),x.path+" unique");original[x.path]=x.sha256;}
  check("compile_input",Object.keys(original).length===71&&!Object.hasOwn(original,root+"/"+s.modules[0].source),"71 preexisting inputs exclude target");
  original[root+"/"+s.modules[0].source]=source;
  check("compile_protection",eq(original,receipt.protected_inputs_before)&&eq(original,receipt.protected_inputs_after)&&receipt.protected_inputs_unchanged===true&&Object.keys(original).length===72,"exact72 original maps unchanged");
  for(const [name,pin]of Object.entries(original))check("old_protection",s.files[name.slice(root.length+1)]?.sha256===pin,name);
  check("receipt",receipt.schema==="p196-owned-new-module-local-compile-v2"&&receipt.status==="COMPILER_SUCCESS"&&receipt.returncode===0&&receipt.module===mod&&receipt.source_sha256===source&&receipt.object_sha256===object&&receipt.object_bytes===1417416,"actual strict object");
  check("receipt",receipt.timeout_seconds===60&&receipt.virtual_memory_limit_bytes===8589934592&&receipt.official_replay===false&&receipt.old_import_build===false,"original strict scope/limits");
  check("receipt",F["original_compile_evidence/compiler_stage_receipt.json"].id.sha256==="f222bf8a450a572b77d5115c9c5ab1077a0eab23f882a32af873f045952182ca"&&F["original_compile_evidence/independent_strict_review.json"].id.sha256==="8ac7f31898073619b5d6ad7d33028e4de73181cf5dd4a529d187f90bdbeedc75","already accepted original evidence identity");
  check("origin",bind.source_commit==="4853e202ae3f6c05238de9e9cc5ee96bd4e77937"&&bind.run_id===51903072892&&bind.job_id===160470853999&&bind.attempt===1&&bind.custody_commit==="54de1ef18738b822787901ea534d5f91b95a77c7","actual original provider/source");
  check("origin",bind.original_log_and_decoder_closed===true&&bind.original_artifact_acquisitions===0&&bind.current_source_compiler_invocations===1&&bind.global_constructor_compiler_invocations===2,"closed original and changed-source ordinal");
  for(const a of bind.independent_acceptance.assertions){let v=peer;for(const key of a.path){check("strict_acceptance_selector",v!==null&&typeof v==="object"&&Object.hasOwn(v,key),a.path.join("."));v=v?.[key];}check("strict_acceptance_value",eq(v,a.equals),a.path.join("."));}
  check("strict_acceptance",bind.independent_acceptance.assertions.length===36&&peer.status==="PASS_NATIVE_SEED196_CONSTRUCTOR_ORIGINAL_STRICT_COMPILE"&&peer.full_kernel_acceptance===false,"36 genuine strict selectors");
  check("origin",report.source_commit===bind.source_commit&&report.run_id===bind.run_id&&report.run_attempt===1&&report.source_sha256===source&&report.object_sha256===object&&report.object_bytes===1417416&&report.official_replays===0&&report.fresh_imported_axiom_audits===0,"original report remains compiled-only");
  const pairs=Object.fromEntries(inv.modules.map(x=>[x.module,{source:x.source_sha256,object:x.object_sha256}]));
  check("imports",inv.modules.length===30&&Object.keys(pairs).length===30&&inv.accepted_dependency_modules===30&&inv.prospective_total_module_closure===31&&inv.source_sha256===source&&inv.source_bytes===14445&&!Object.hasOwn(pairs,mod),"30 actual accepted pairs");
  const direct=["P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules"];
  const lean=F["original_compile_evidence/compiler_stage_source_snapshot.lean"].raw;
  const actualDirect=lean.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).split(/\s+/).filter(y=>y.startsWith("P196.")));
  check("imports",eq(inv.direct_p196_imports,direct)&&eq(actualDirect,direct)&&H.identity(lean).sha256===source&&H.identity(lean).bytes===14445,"exact sole direct ClauseRules import");
  const graph=Object.fromEntries(inv.modules.map(x=>[x.module,x])),seen=new Set(),todo=direct.slice();
  while(todo.length){const name=todo.pop();if(seen.has(name))continue;check("graph",!!graph[name],name);if(!graph[name])break;seen.add(name);todo.push(...graph[name].direct_p196_imports);if(seen.size>30)throw Error("Import graph bounds");}
  check("graph",seen.size===30&&Object.keys(graph).every(k=>seen.has(k)),"all and only actual transitive imports");
  const closure={...pairs,[mod]:{source,object}};
  check("closure",eq(s.accepted_module_pins,pairs)&&eq(s.closures,{[group]:closure})&&eq(report.complete_closure,closure),"same original31-module closure");
  const full=Object.fromEntries(Object.entries(s.files).map(([k,v])=>[k,v.sha256]));
  for(const x of inv.modules)for(const role of ["source","object"]){check("import_file",eq(s.files[x[role]],{sha256:x[role+"_sha256"],bytes:x[role+"_bytes"]}),x.module+" "+role);full[root+"/"+x[role]]=x[role+"_sha256"];}
  check("full_protections",Object.keys(s.files).length===352&&Object.keys(full).length===412&&p.actual_official_expected_protection_entries===412,"352 relative plus60 consistent imported aliases");
  check("names",eq(ep.endpoints,eps.map(x=>ns+"."+x))&&eq(p.endpoints,ep.endpoints)&&s.modules[0].namespace===ns&&eq(s.modules[0].endpoints,eps)&&ep.endpoint_count===4,"four original qualified names");
  const template=F["run_first_replay.py.template"].raw,helper=F["replay_owned_module.py"].raw;
  const prefix=template.match(/helper\.NS = '([^']+)'/),suffix=template.match(/helper\.TARGETS = \{args\.name: \('([^']+)'/);
  const generated=suffix?eps.map(x=>"Agent104.DFASafety."+suffix[1]+"."+x):[];
  check("helper_names",prefix&&prefix[1]+group===mod&&eq(generated,ep.endpoints)&&eq(generated,p.endpoints),"actual helper module and exact ordered names");
  check("helper_names",helper.includes("names=['Agent104.DFASafety.'+space+'.'+e for e in eps]")&&helper.includes("m=NS+name;before=closure(m)"),"retained helper name expressions");
  check("helper_names",eq(J("validation/helper_audit_name_check.json").ordered_audit_names,generated),"independently reconstructed author name check");
  check("closure_overlay",!template.includes("accepted_imports_restoration.json")&&template.includes("need(allowed == expected_closure")&&template.includes("need(expected_closure == plan['closures'][args.name]"),"unrelated42 overlay removed, exact closure equality retained");
  const files={};
  for(const x of frozen.files){check("frozen_input",!Object.hasOwn(files,x.path)&&Object.keys(x).sort().join(",")==="bytes,path,sha256",x.path);files[x.path]={sha256:x.sha256,bytes:x.bytes};}
  check("frozen_input",frozen.files.length===350&&Object.keys(seed.files).length===0,"350 fixed rows plus two self descriptors");
  for(const name of ["freeze_actual_plan.py","frozen_inputs.json"]){check("frozen_input",!Object.hasOwn(files,d+"/official_gate/"+name),name+" no collision");files[d+"/official_gate/"+name]={sha256:F[name].id.sha256,bytes:F[name].id.bytes};}
  const rendered={...seed,files:Object.fromEntries(Object.keys(files).sort().map(k=>[k,files[k]]))};
  check("metadata_render",JSON.stringify(rendered,null,2)+"\n"===F["expected/plan.json"].raw,"independent exact JSON plan reconstruction");
  check("metadata_render",template.split("__ACTUAL_PLAN_SHA__").length===2&&template.replace("__ACTUAL_PLAN_SHA__",F["expected/plan.json"].id.sha256)===F["expected/run_first_replay.py"].raw,"one-literal wrapper construction");
  check("metadata_render",template.split(F["source_scope.py.inc"].raw).length===2,"exact embedded source scope");
  const ready=root+"/"+d+"/hosted_runtime/NATIVE_RUNTIME_READY.json",readySHA="1e463a758d621b897e4aa5ccbfef639e639b76424458bc856a086a2064a9d0a0";
  check("ready",dest.get(ready)?.sha256===readySHA&&dest.get(ready)?.bytes===3963&&F["original_compile_evidence/native_runtime_ready.json"].id.sha256===readySHA,"original READY preserved");
  const required={},available=Object.fromEntries(idx.entries.map(x=>[x.sha256,x]));
  for(const x of Object.values(r.contents)){
    if(x.kind==="git_blob"){check("checkout_source",x.repository==="taco-jpg/p196-algorithm"&&/^[0-9a-f]{40}$/.test(x.blob),"same repository "+x.sha256);required[x.sha256]={sha256:x.sha256,git_blob:x.blob,bytes:x.bytes};}
    else check("old_locator_kind",["artifact_member","runtime_manifest_field"].includes(x.kind),x.kind);
  }
  check("checkout",eq(required,available)&&idx.entries.length===198&&Object.keys(available).length===198,"all198 exact checkout bodies");
  for(const x of oldidx.entries)check("old_checkout",eq(x,available[x.sha256]),x.sha256);
  check("checkout",oldidx.entries.length===41&&idx.total_payload_bytes===8909180&&idx.maximum_payload_bytes===3154488&&idx.entries.reduce((n,x)=>n+x.bytes,0)===8909180&&Math.max(...idx.entries.map(x=>x.bytes))===3154488,"198 payload size/bounds");
  check("checkout",idx.origin_requirements.sha256===F[O+"requirements.json"].id.sha256&&idx.origin_requirements.bytes===F[O+"requirements.json"].id.bytes,"original requirements origin retained");
  for(const x of idx.entries){const name="checkout_payloads/"+x.sha256,m=mr.get(name),t=tr.get(name);check("checkout_tree",t?.sha===x.git_blob&&t?.mode==="100644"&&t?.size===x.bytes&&m?.sha256===x.sha256&&m?.git_blob===x.git_blob&&m?.bytes===x.bytes,name);}
  check("checkout_tree",tr.get("checkout_payloads")?.sha===idx.git_tree&&idx.git_tree===p.checkout_payload_tree,"exact immutable payload subtree");
  const pi=J("history/parent_source_inventory.json"),om=J(O+"source_manifest.json");
  for(const x of pi.files){const a=mr.get(O+x.path);check("original_source_alias",a?.git_blob===x.git_blob&&a?.sha256===x.sha256&&a?.bytes===x.bytes,x.path);if(!x.path.startsWith("checkout_payloads/"))check("original_source_protection",eq(s.files[d+"/"+O+x.path],{sha256:x.sha256,bytes:x.bytes}),x.path);}
  check("original_source_alias",pi.files.length===268&&pi.files.filter(x=>!x.path.startsWith("checkout_payloads/")).length===227,"all268 source identities,227 restored aliases plus41 existing payloads");
  for(const x of om.files){const a=mr.get(O+x.path);check("original_manifest_alias",a?.git_blob===x.git_blob&&a?.sha256===x.sha256&&a?.bytes===x.bytes,x.path);}
  for(const [path,x]of Object.entries(s.files)){
    const absolute=root+"/"+path,content=r.contents[dest.get(absolute)?.content_key];
    if(content?.kind==="git_blob")check("protected_raw_locator",content.blob===available[x.sha256]?.git_blob&&content.bytes===x.bytes,path);
  }
  const frozenSource=F["freeze_actual_plan.py"].raw;
  check("freezer_scope",frozenSource.includes("INPUT_COUNT = 350")&&frozenSource.includes("len(old) == 72")&&frozenSource.includes("source.stat().st_size == 14445")&&frozenSource.includes("len(rows) == len(pairs) == 30"),"literal input/source/count guards");
  check("no_recompile",!frozenSource.includes("subprocess")&&F["run_first_official.py"].raw.includes("'target_source_compilations': 0")&&!F["run_first_official.py"].raw.includes("compile_new_module.py'),"),"freezer metadata-only, coordinator no compile stage");
  for(const name of ["actual_freezer_receipt","actual_official_run","actual_official_job","actual_official_artifact","actual_official_receipt"])check("future_unbound",p[name]===null,name);
  check("resources",p.source_recompiles===0&&p.old_import_compiles===0&&p.old_proof_replays===0&&p.per_stage_timeout_seconds===1200&&p.official_wrapper_outer_timeout_seconds===2460&&p.address_space_limit_bytes===8589934592&&p.lean_threads===1,"same-object first official resource gates");
  check("semantic_scope",p.invariant_existence_asserted===false&&p.full_native_cnf_equivalence_claimed===false&&p.native_enablement_bound===false&&p.P196==="UNRESOLVED"&&s.exact_initial_learner_blocks_only===true,"initial7 constructor blocks only");
  const basePlan=JSON.parse(I.base.files["plan.json"].raw),baseCoord=I.base.files["run_first_official.py"].raw,childDelta=J("derivations/decoder_peer_binding.json");
  const updated={...basePlan,diagnostic_decoder_peer_commit:"844d4c0655666009cc63d67fd7d101994c09030c",diagnostic_decoder_peer_sha256:"e5f77e80e2b6132710d1b6fd9716c97cad54e7bb9ad7bd6e76c3145d214d5cf4"};
  check("peer_binding",eq(updated,p)&&basePlan.diagnostic_decoder_peer_commit===null&&basePlan.diagnostic_decoder_peer_sha256===null,"only two plan peer slots changed");
  check("peer_binding",baseCoord.replace(I.base.files["plan.json"].id.sha256,F["plan.json"].id.sha256)===F["run_first_official.py"].raw,"only dependent coordinator literal");
  check("peer_binding",F["independent_decoder_source_review.json"].id.sha256===p.diagnostic_decoder_peer_sha256&&J("independent_decoder_source_review.json").reviewed_commit===p.diagnostic_decoder_source_commit,"exact independently reviewed decoder");
  check("peer_binding",I.current.parents.length===1&&I.current.parents[0].sha===I.base.config.commit&&I.current.sha==="c2a9b70cc879e2e88c0d33a84514db81b15567c6","exact inert successor parent");
  const baseManifest=JSON.parse(I.base.files["source_manifest.json"].raw);
  const immutable=["requirements.json","restore_inputs.py","expected/plan.json","expected/run_first_replay.py","run_first_replay.py.template","freeze_actual_plan.py","frozen_inputs.json","plan_seed.json","source_scope.py.inc","workflow_draft.yml","print_retained_diagnostics.py"];
  for(const name of immutable)check("binding_unchanged",eq(F[name].id,I.base.files[name].id),name);
  for(const name of ["plan.json","run_first_official.py","review_request.json","source_manifest.json","derivations/run_first_official.py.json","metadata/source_fixture_contract.json","metadata/source_checks.json"]){
    const before=name==="source_manifest.json"?I.base.files[name].id:baseManifest.files.find(x=>x.path===name);
    const kept=mr.get("history/decoder_peer_binding_0001/"+name);
    check("binding_history",kept?.git_blob===before.git_blob&&kept?.sha256===before.sha256&&kept?.bytes===before.bytes,name);
  }
  for(const row of baseManifest.files.filter(x=>x.path.startsWith("original_compile_evidence/"))){const now=mr.get(row.path);check("raw_evidence_unchanged",now?.git_blob===row.git_blob&&now?.sha256===row.sha256&&now?.bytes===row.bytes,row.path);}
  notes.push({kind:"non_executable_inherited_diagnostic_caption",source:"run_first_official.py",text:"All original2760 protected bytes remain unchanged",actual_checked_count:71,changes_execution:false});
  return {schema:"p196-independent-native-constructor-first-official-data-review-v1",checks:Object.values(categories).reduce((n,x)=>n+x,0),categories,failures,notes,actual_helper_names:generated,raw_protection_keys:Object.keys(full).length,normalized_protection_keys:Object.keys(s.files).length,source_only:true,subject_calls:0,freezer_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,decoder_calls:0,original_intake_calls:0};
}
return reviewConstructorOfficialData;