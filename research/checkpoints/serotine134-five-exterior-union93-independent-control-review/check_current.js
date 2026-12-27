function checkFiveIndependent(I,F,B,H){
 const checks=[],models=[],ck=(name,ok,detail)=>checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const json=p=>JSON.parse(F[p]),pin=b=>H(b),samePin=(p,q)=>p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob===(q.git_blob||q.git_blob_sha1);
 const input=name=>{const m=json("preparation/"+name+"_INPUTS_MANIFEST.json"),body=m.parts.map(p=>{ck(name+" input part "+p.path,samePin(pin(F[p.path]),p));return F[p.path];}).join("");ck(name+" complete joined input",samePin(pin(body),m.input_pin));return JSON.parse(body);};
 const S=input("SOURCE"),R=input("RUNTIME"),scope=json("scope.json"),targets=json("TARGETS.json"),D=json("CONTROL_DELTA.json"),fn=json("FUNCTION_BINDINGS.json"),contract=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"]);
 const base=JSON.parse(S.baseline.scope),coreManifest=json("CURRENT_FILE_PINS.json"),leaves=new Map(I.subtree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 ck("actual current core and sole data parent",I.core_metadata.sha===I.reviewed_commit&&eq(I.core_metadata.parents.map(x=>x.sha),[I.data_metadata.sha]));
 ck("actual current source tree path",I.core_path.chain[0].parent_tree_sha===I.core_metadata.tree.sha&&I.core_path.chain.at(-1).sha===I.subtree.sha);
 ck("exact23 source-core additions",I.actual_deltas.core.length===23&&I.actual_deltas.core.every(x=>x.status==="added"&&x.path.startsWith(I.prefix+"/")));
 ck("exact8 additions2 documentary binding modifications",I.actual_deltas.binding.length===10&&I.actual_deltas.binding.filter(x=>x.status==="added").length===8&&eq(I.actual_deltas.binding.filter(x=>x.status==="modified").map(x=>x.path.split("/").at(-1)).sort(),["CONTROL_REVIEW_CONTRACT.json","READINESS.json"]));
 ck("actual author final is receipt-only child",I.author_final_metadata.parents[0].sha===I.binding_metadata.sha&&I.actual_deltas.final.length===1&&I.actual_deltas.final[0].status==="added"&&I.actual_deltas.final[0].path===I.prefix+"/PUBLICATION_READBACK.json");
 for(const p of [...coreManifest.text_files,{path:"CURRENT_FILE_PINS.json",...I.core_manifest_pin}]){
  const e=leaves.get(p.path);
  ck("complete actual current text "+p.path,typeof F[p.path]==="string"&&samePin(pin(F[p.path]),p)&&e?.mode==="100644"&&e.sha===p.git_blob&&e.size===p.bytes);
 }
 ck("all118 current core texts",coreManifest.text_files.length===117&&Object.keys(F).length===118);
 ck("current binding names actual core",contract.reviewed_commit===I.reviewed_commit&&contract.source_identity_binding_pending===false&&I.binding_metadata.parents[0].sha===I.reviewed_commit);
 ck("exact current24 roles",Object.keys(contract.roles).length===24&&contract.new_module_count===5&&contract.new_endpoint_count===5&&contract.old_module_count===93&&contract.new_native_stages===15);
 for(const [role,p]of Object.entries(contract.roles)){const name=p.path.slice(I.prefix.length+1);ck("actual24-role pin "+role,p.path.startsWith(I.prefix+"/")&&samePin(pin(F[name]),p)&&leaves.get(name)?.sha===p.git_blob);}


 ck("inactive core has no borrowed approval",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ck("fixed five targets and exact fifteen stages",scope.new_module_count===5&&scope.new_endpoint_count===5&&scope.new_native_stages===15&&scope.old_module_count===93&&scope.provider_union_count===93&&scope.legacy_module_count===6&&scope.legacy_graft_count===111&&targets.length===5&&eq(scope.targets,targets));
 ck("no accepted replay or original intake in gate",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 ck("owned branch remains exact",scope.activation_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224");
 ck("current target descriptor exact",pin(JSON.stringify(targets)).sha256===contract.target_descriptor_sha256||pin(JSON.stringify(targets,null,2)+"\n").sha256===contract.target_descriptor_sha256||pin(JSON.stringify(stable(targets))).sha256===contract.target_descriptor_sha256);
 const controller=F["prepare_five_union93_gate.py"],workflow=F["research-serotine95-five-exterior-union93.yml.txt"],reader=F["git_origin_cache.py"];
 ck("baseline controller is previously reviewed literal body",samePin(pin(R.baseline.controller),I.baseline_review.controller));
 ck("baseline workflow is previously reviewed literal body",samePin(pin(R.baseline.workflow),I.baseline_review.workflow));
 ck("baseline reader is previously reviewed literal body",samePin(pin(R.baseline.reader),I.baseline_review.origin_cache_adapter));
 for(const [name,before,after]of [["prepare_five_union93_gate.py",R.baseline.controller,controller],["research-serotine95-five-exterior-union93.yml.txt",R.baseline.workflow,workflow]]){
  const frames=D.frames.filter(x=>x.file===name);let out=before,inv=after;
  for(const q of frames){ck("unique forward frame "+q.id,out.split(q.before).length===2);out=out.replace(q.before,q.after);}
  for(const q of [...frames].reverse()){ck("unique inverse frame "+q.id,inv.split(q.after).length===2);inv=inv.replace(q.after,q.before);}
  ck("complete forward and inverse "+name,out===after&&inv===before);
 }
 ck("exact18 controller/workflow frames",D.frames.length===18);
 let r=R.baseline.reader,ri=reader;
 for(const q of D.reader_frames){ck("unique reader global",r.split(q.before).length===2);r=r.replace(q.before,q.after);}
 for(const q of [...D.reader_frames].reverse())ri=ri.replace(q.after,q.before);
 ck("reader only two exact globals",D.reader_frames.length===2&&r===reader&&ri===R.baseline.reader&&reader.includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 200, 48, 16"));
 const blocks=s=>{const a=[...s.matchAll(/^(?:def|class) (\w+)[^\n]*\n/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length)]));};
 const oldBlocks=blocks(R.baseline.controller),newBlocks=blocks(controller),changed=[];
 for(const n of Object.keys(oldBlocks)){const q=fn.callables.find(x=>x.name===n);if(oldBlocks[n]!==newBlocks[n])changed.push(n);ck("complete callable "+n,!!q&&samePin(pin(oldBlocks[n]),q.before)&&samePin(pin(newBlocks[n]),q.after)&&q.changed===(oldBlocks[n]!==newBlocks[n]));}
 ck("exact four changed and24 unchanged controller blocks",Object.keys(newBlocks).length===28&&eq(changed,["load_scope","bind_control_review","preflight","NativeGate"])&&eq(changed,fn.changed_controller_callables)&&fn.unchanged_controller_callables.length===24);
 ck("prepare whole body remains exact",newBlocks.prepare===oldBlocks.prepare&&fn.prepare_whole_body_unchanged===true);
 const methods=s=>{const a=[...s.matchAll(/^    def (\w+)[^\n]*\n/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length)]));},om=methods(oldBlocks.NativeGate),nm=methods(newBlocks.NativeGate);
 const methodChanges=Object.keys(om).filter(k=>om[k]!==nm[k]);
 ck("strict native stage methods retained",methodChanges.length===1&&methodChanges[0]==="execute"&&fn.strict_native_stage_body_unchanged===true,{changed_methods:methodChanges});
 ck("qualified exact endpoint print resolution retained",fn.source_qualified_print_guard_unchanged===true&&D.resource_and_checker_guards_unchanged===true);


 for(const [name,body]of Object.entries(S.baseline.support))ck("unchanged accepted restoration/support "+name,F[name]===body);
 const project=json("PROJECT_CLOSURE.json"),union=json("PROVIDER_UNION93.json"),base91=json("PROVIDER_UNION.json"),types=json("FULL_PUBLIC_TYPES.json"),inventory=json("FULL_TYPE_INVENTORY.json"),allow=json("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 ck("exact93 providers and98-node DAG",union.provider_count===93&&union.order.length===93&&new Set(union.order).size===93&&project.project_order.length===98&&new Set(project.project_order).size===98&&project.old_module_count===93&&project.new_module_count===5&&project.new_native_stages===15&&project.native_reexecution_of_old===0);
 ck("base91 plus exact two imported objects",base91.provider_count===91&&union.order.slice(0,91).every((x,i)=>x===base91.order[i])&&union.extra_existing_git_provider_count===2&&union.original_artifact_requests===0&&union.accepted_proof_processes===0);
 const position=new Map(project.project_order.map((x,i)=>[x,i]));
 for(const [name,deps]of Object.entries(project.project_edges))ck("acyclic actual import row "+name,Array.isArray(deps)&&deps.every(d=>d==="Std"||(position.has(d)&&position.get(d)<position.get(name))));
 const excluded=base.targets.slice(0,3).map(t=>t.module);
 ck("three accepted EIGHT targets absent from new scope and93 restore",excluded.every(m=>!targets.some(t=>t.module===m)&&!union.order.includes(m)&&targets.every(t=>!t.imports.includes(m))));
 ck("complete five full public types",Object.keys(types).length===5&&inventory.modules.length===5&&inventory.full_endpoint_count===5);
 const compact=s=>s.replace(/\s+/g," ").trim();
 for(let i=0;i<5;i++){
  const t=targets[i],name=t.module.split(".").at(-1),source=F[t.source_path.slice(I.prefix.length+1)],audit=F[t.audit_path.slice(I.prefix.length+1)],reviewBody=F[t.original_source_review.local_file],review=JSON.parse(reviewBody),sr=S.records["source:"+i],ar=S.records["audit:"+i],rr=S.records["review:"+i],v=inventory.modules[i];
  ck("complete selected source "+name,source===sr.text&&(i===0?samePin(pin(source),sr):sr.current_leaf?.size===pin(source).bytes&&sr.current_leaf?.sha===pin(source).git_blob)&&pin(source).bytes===t.source_bytes&&pin(source).sha256===t.source_sha256&&pin(source).git_blob===t.source_git_blob&&sr.original_commit===t.source_origin_commit&&sr.original_path===t.source_origin_path);
  ck("complete selected audit "+name,audit===ar.text&&(i===0?samePin(pin(audit),ar):ar.current_leaf?.size===pin(audit).bytes&&ar.current_leaf?.sha===pin(audit).git_blob)&&pin(audit).bytes===t.audit_bytes&&pin(audit).sha256===t.audit_sha256&&pin(audit).git_blob===t.audit_git_blob&&ar.original_commit===t.audit_origin_commit&&ar.original_path===t.audit_origin_path);
  ck("complete selected genuine report "+name,reviewBody===rr.text&&samePin(pin(reviewBody),t.original_source_review)&&review.schema===t.source_review_schema&&allow.allowed.includes(review.schema)&&review.checks_failed===0);
  ck("literal complete public type and callers "+name,eq(v.endpoints,t.endpoints)&&v.explicit_argument_counts[t.endpoints[0]]===[7,7,7,7,14][i]&&v.full_public_types[t.endpoints[0]]===types[t.endpoints[0]]&&compact(source).includes(compact(types[t.endpoints[0]]))&&compact(audit).includes(compact(types[t.endpoints[0]])));
  ck("selected direct import list "+name,eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1].trim()),t.imports)&&eq(v.imports,t.imports)&&t.explicit_imported_types===1);
  ck("source audit axiom command coverage "+name,t.source_axiom_resolved_endpoints.length===1&&t.source_axiom_resolved_endpoints[0]===t.endpoints[0]&&t.audit_axiom_commands.length===1&&audit.includes("#print axioms")&&source.includes("#print axioms")&&!/\b(?:sorry|admit)\b/.test(source));
  if(i>0)ck("unrevised original EIGHT target "+name,eq(t,{...base.targets[i+3],source_path:t.source_path,audit_path:t.audit_path}));
 }
 const s0=F[targets[0].source_path.slice(I.prefix.length+1)],old0=S.baseline.first_source,before="    simp only [hl0,hl1,hl2]",after="    simp only [hl0,hl1,hl2,a]";
 ck("measured1439 exact2-byte inverse only",old0.split(before).length===2&&s0.split(after).length===2&&old0.replace(before,after)===s0&&s0.replace(after,before)===old0&&pin(s0).bytes===pin(old0).bytes+2);
 ck("measured1439 current genuine and audit authorities retained",targets[0].source_origin_commit==="8cdb3b2e7c83a1af4ce06647e95ac1a825d817bd"&&targets[0].audit_origin_commit===targets[0].source_origin_commit&&targets[0].original_source_review.commit==="63b906390ec575ff72c1b0bc6c6b76513a2765b3");
 ck("workflow exact selected controller and shallowcheckout",workflow.includes("prepare_five_union93_gate.py")&&workflow.includes("fetch-depth: 2")&&workflow.includes(scope.activation_branch)&&workflow.includes("cancel-in-progress: false"));
 ck("workflow bounded resources and retained stage flow",["8388608","65536","1200","taskset","timeout","always()"].every(x=>workflow.includes(x))&&newBlocks.prepare===oldBlocks.prepare);


 const cm=json("GIT_ORIGIN_CACHE_MANIFEST.json"),oldcm=JSON.parse(S.baseline.cache_manifest),key=x=>x.original_commit+":"+x.original_path,cacheMap=new Map(cm.entries.map(x=>[key(x),x]));
 ck("exact200 unique addresses48 origins16 opaque",cm.entries.length===200&&cacheMap.size===200&&Object.keys(cm.original_api_commits).length===48&&cm.scope.opaque_binary_entries===16&&cm.scope.utf8_entries===184);
 ck("corrected current cache summaries",cm.scope.target_source_audit===36&&cm.scope.target_reviews===18&&cm.scope.complete_text_hash_checks===168&&cm.scope.current_selected_modules===5&&cm.scope.current_source_audit_review_addresses===15);
 for(const e of cm.entries){
  const leaf=leaves.get(e.cache_path.slice(I.prefix.length+1)),chain=e.original_path_chain,meta=cm.original_api_commits[e.original_commit];let root=meta?.tree?.sha,valid=meta?.sha===e.original_commit&&root===e.original_root_tree;
  for(let i=0;i<chain.length;i++){const q=chain[i];valid=valid&&q.parent_tree_sha===root&&q.path===e.original_path.split("/")[i]&&(i===chain.length-1?q.type==="blob"&&q.mode==="100644":q.type==="tree"&&q.mode==="040000");root=q.sha;}
  ck("actual cache and original authority "+key(e),valid&&chain.length===e.original_path.split("/").length&&root===e.original_leaf.sha&&e.original_leaf.sha===e.expected.git_blob_sha1&&e.original_leaf.size===e.expected.bytes&&leaf?.mode==="100644"&&leaf?.sha===e.expected.git_blob_sha1&&leaf?.size===e.expected.bytes&&e.cache_path===I.prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path);
 }
 const oldKeys=new Set(oldcm.entries.map(key));
 ck("all197 old addresses literal after prefix relocation",oldcm.entries.length===197&&oldcm.entries.every(e=>eq({...e,cache_path:e.cache_path.replace(oldcm.cache_prefix,cm.cache_prefix)},cacheMap.get(key(e)))));
 const added=cm.entries.filter(e=>!oldKeys.has(key(e)));
 ck("only3 measured repair addresses added",added.length===3&&added.every(e=>I.new_origin_paths.some(x=>x.original_commit===e.original_commit&&x.original_path===e.original_path&&eq(x.chain,e.original_path_chain)&&x.leaf.sha===e.expected.git_blob_sha1)));
 for(const e of json("ORIGINAL_GIT_BINDINGS.json").grafts){const leaf=leaves.get(e.path);ck("actual unchanged legacy graft "+e.path,leaf?.mode==="100644"&&leaf?.sha===e.git_blob&&leaf?.size===e.bytes);}
 ck("exact111 legacy graft records",json("ORIGINAL_GIT_BINDINGS.json").grafts.length===111);
 ck("author complete reproduction separate",I.author_reproduction.result.checks_failed===0&&I.author_reproduction.result.source_checks===215&&I.author_reproduction.result.current_runtime_checks===407&&I.binding_reproduction.result.binding_checks===13&&I.binding_reproduction.result.checks_failed===0);
 ck("author receipt whole pin and actual source",samePin(pin(I.author_receipt_body),I.author_receipt_pin)&&I.author_final_metadata.sha===I.author_final&&I.author_final_metadata.parents.length===1);
 for(const q of I.binding_locations)ck("complete bound documentary text "+q.relative_path,samePin(pin(B[q.relative_path]),q));
 ck("Root current report is actual linear parent",I.root_metadata.sha===I.parent_commit&&I.root_metadata.parents.length===1&&I.root_metadata.parents[0].sha===I.author_final&&I.root_report.reviewed_commit===I.reviewed_commit&&I.root_report.checks_failed===0&&I.root_report.checks_passed===70);
 for(const [role,p]of Object.entries(contract.roles))ck("Root and current independent role identity "+role,eq(I.root_report[role],p));
 ck("same runtime contract freeze fields",eq(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 const model=(name,value,want)=>{const passed=value===want;models.push({name,passed,actual:value,expected:want});ck("boundary model "+name,passed);};
 const countGuard=q=>q.new_module_count===5&&q.new_endpoint_count===5&&q.new_native_stages===15&&q.old_module_count===93&&q.legacy_module_count===6&&q.legacy_graft_count===111;
 model("current five accepted by fixed count predicate",countGuard(scope),true);
 for(const [k,v]of [["new_module_count",8],["new_endpoint_count",8],["new_native_stages",24],["old_module_count",91],["legacy_module_count",7],["legacy_graft_count",110]])model("reject changed "+k,countGuard({...scope,[k]:v}),false);
 const addr=a=>new Set(a.map(key)).size===a.length;
 model("current cache unique",addr(cm.entries),true);model("duplicate original address rejected",addr([...cm.entries,cm.entries[0]]),false);
 const orderOK=(m,dep)=>position.has(dep)&&position.get(dep)<position.get(m);
 model("selected final supplier precedes consumer",orderOK(targets[4].module,targets[3].module),true);
 model("future selected supplier rejected",orderOK(targets[3].module,targets[4].module),false);
 const failed=checks.filter(x=>!x.passed);
 return {schema:"p196-five-independent-current-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,models,reviewed_commit:I.reviewed_commit,counts:{modules:5,endpoints:5,providers:93,stages:15,source_object_files:186,dag_nodes:98},authority:{historical_implementation_checks_repeated:false,author_checks_counted_as_independent:false,python_execution:false,lean_execution:false,original_or_archive_or_object_body_reads:0,ref_actions:0}};
}
