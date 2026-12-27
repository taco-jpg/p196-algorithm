function rootThirteenControlReview(I,H,L,PY){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const canon=x=>JSON.stringify(x===undefined?null:sort(x));
 function sort(x){if(Array.isArray(x))return x.map(sort);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]));return x;}
 const eq=(a,b)=>canon(a)===canon(b),F=I.files,G=I.gate;
 const j=p=>JSON.parse(F[p]),scope=j("scope.json"),project=j("PROJECT_CLOSURE.json"),types=j("FULL_TYPE_INVENTORY.json"),preparation=j("PREPARATION_MANIFEST.json"),contract=j("CONTROL_REVIEW_CONTRACT.json");
 const oldScope=I.baseline.frozen_scope,oldProject=I.baseline.project;
 const modules=scope.targets.map(t=>t.module),endpoints=scope.targets.flatMap(t=>t.endpoints);
 const core="32772e912f4900c5b3c3b96860ffa14792f24269";
 add("actual core identity",I.core.sha===core&&I.core.tree.sha==="b52949a3abab5613591582979e927594bf8a0e09");
 add("actual ordered core parents",eq(I.core.parents.map(p=>p.sha),["d0603f5ed4aad0fa47b44000ab9c0a44d3f680ca"]));
 add("actual binding identity",I.binding.sha==="ae1d609f9548b235b1df1182d3d05b61249c20fc"&&I.binding.tree.sha==="8620d5a97aaacd12c68ec55a14066b56f653c070"&&eq(I.binding.parents.map(p=>p.sha),[core]));
 add("actual final identity",/^[0-9a-f]{40}$/.test(I.final.sha)&&/^[0-9a-f]{40}$/.test(I.final.tree.sha)&&eq(I.final.parents.map(p=>p.sha),[I.binding.sha]));
 add("fixed explicit module order",eq(modules,I.expected_modules)&&modules.length===13&&new Set(modules).size===13);
 add("fixed full14 endpoints",endpoints.length===14&&new Set(endpoints).size===14&&scope.targets[3].endpoints.length===2&&scope.targets.filter(t=>t.endpoints.length===2).length===1);
 add("fixed13 full14 stages39 old6",scope.new_module_count===13&&scope.new_endpoint_count===14&&scope.new_native_stages===39&&scope.old_module_count===6);
 add("inactive actual-core scope",scope.status==="UNFROZEN"&&scope.source_commit===core&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 add("exact branch and native mode",scope.activation_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&scope.mode==="standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit");
 add("old native and canonical actions zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 add("source receipts and dependency qualifications",scope.target_sources_unchanged===true&&scope.authentic_original_receipt_binding===true&&eq(scope.pending119_dependencies,[]));
 add("actual140-path core delta",I.core_delta.changes.length===140&&I.core_delta.changes.filter(x=>!x.old).length===98&&I.core_delta.changes.filter(x=>x.old&&x.current).length===33&&I.core_delta.changes.filter(x=>!x.current).length===9&&I.core_delta.changes.every(x=>x.path.startsWith(G+"/")));
 add("exact accepted active removals",eq(I.core_delta.changes.filter(x=>!x.current).map(x=>x.path.slice(G.length+1)).sort(),I.manifest.removed_active_paths.slice().sort()));
 add("exact six binding modifications",I.binding_delta.changes.length===6&&I.binding_delta.changes.every(x=>x.old&&x.current));
 add("exact one final receipt modification",I.final_delta.changes.length===1&&I.final_delta.changes[0].path===G+"/PUBLICATION_READBACK.json"&&!!I.final_delta.changes[0].old);
 add("four frames six identity leaves",I.binding_leaves.length===6&&I.binding_leaves.every(x=>x.before===null&&x.after===core)&&new Set(I.binding_leaves.map(x=>x.file)).size===4);
 for(const [path,s]of Object.entries(F)){const p=H(s),want=I.effective_pins[path];add("complete current file "+path,!!want&&p.bytes===want.bytes&&p.sha256===want.sha256&&p.git_blob===want.git_blob);}
 for(const e of I.manifest.entries){const p=I.current_paths[G+"/"+e.path];add("actual core tree path "+e.path,p?.root===I.core.tree.sha&&p.entry.type==="blob"&&p.entry.sha===e.git_blob&&p.bytes===e.bytes&&p.sha256===e.sha256);}
 add("165-file core manifest bound",I.manifest.complete_current_text_files_including_manifest===165&&I.manifest.entries.length===164&&I.current_paths[G+"/"+I.manifest.self_path]?.entry.sha==="82bf33e06488a669c2eb6a59d493f967223b95bb");
 for(const path of ["lean","tools",".github/workflows",G+"/original-members"]){const p=I.current_paths[path];add("protected tree unchanged "+path,p?.unchanged_from==="d0603f5ed4aad0fa47b44000ab9c0a44d3f680ca"&&p.entry.type==="tree");}
 add("original111-member subtree exact",I.current_paths[G+"/original-members"].entry.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 for(const m of I.expected_metadata){const a=I.actual_metadata[m.sha];add("actual immutable metadata "+m.sha,!!a&&a.sha===m.sha&&a.tree.sha===m.tree.sha&&eq(a.parents.map(p=>p.sha),m.parents.map(p=>p.sha)));}
 for(const [target,path]of Object.entries(I.ancestry)){add("actual required ancestry "+target,path[0]===core&&path.at(-1)===target&&path.every((sha,k)=>k===path.length-1||I.actual_metadata[sha]?.parents.some(p=>p.sha===path[k+1])));}
 add("all39 required ancestry obligations",Object.keys(I.ancestry).length===39);

 const delta=j("CONTROL_DELTA.json"),binding=j("FUNCTION_BINDINGS.json"),controller=F["prepare_affine_nine_consumers_gate.py"],workflow=F["research-serotine95-affine-nine-consumers.yml.txt"];
 function replaceFrames(text,frames,inverse){let s=text;for(const f of (inverse?frames.slice().reverse():frames)){const a=inverse?f.after:f.before,b=inverse?f.before:f.after;add("unique "+(inverse?"inverse ":"forward ")+f.reason,s.split(a).length===2);s=s.replace(a,b);}return s;}
 add("controller exact baseline and current",delta.controller.complete_before===I.baseline.controller&&delta.controller.complete_after===controller&&eq(H(controller),delta.controller.after)&&eq(H(I.baseline.controller),delta.controller.before));
 add("18 explicit controller substitutions",delta.controller.literal_substitutions.length===18&&delta.controller.substitution_count===18);
 add("controller exact forward",replaceFrames(I.baseline.controller,delta.controller.literal_substitutions,false)===controller);
 add("controller exact inverse",replaceFrames(controller,delta.controller.literal_substitutions,true)===I.baseline.controller);
 add("workflow exact baseline and current",delta.workflow.complete_before===I.baseline.workflow&&delta.workflow.complete_after===workflow&&eq(H(workflow),delta.workflow.after));
 add("three workflow labels only",delta.workflow.substitutions.length===3&&delta.workflow.substitutions.every(x=>x.reason==="workflow title"||x.reason==="preflight label"||x.reason==="native-stage label"));
 add("workflow exact forward",replaceFrames(I.baseline.workflow,delta.workflow.substitutions,false)===workflow);
 add("workflow exact inverse",replaceFrames(workflow,delta.workflow.substitutions,true)===I.baseline.workflow);
 const beforeRegions=PY(I.baseline.controller),afterRegions=PY(controller),changed=[];
 add("all35 Python regions preserved",beforeRegions.length===35&&afterRegions.length===35&&eq(beforeRegions.map(x=>[x.name,x.kind]),afterRegions.map(x=>[x.name,x.kind])));
 for(const old of beforeRegions){const now=afterRegions.find(x=>x.name===old.name&&x.kind===old.kind),record=binding.controller.regions.find(x=>x.name===old.name);add("complete Python region "+old.name,!!now&&!!record&&eq(H(old.body),record.before)&&eq(H(now.body),record.after)&&record.unchanged===(old.body===now.body));if(old.kind==="def"&&old.body!==now.body)changed.push(old.name);}
 add("exact four changed callables",eq(changed,["load_scope","bind_control_review","preflight","NativeGate.execute"]));
 add("28 of32 whole callables unchanged",binding.controller.whole_callables===32&&binding.controller.unchanged_whole_callables===28);
 add("both nested process closures unchanged",binding.controller.nested_closures===2&&binding.controller.unchanged_nested_closures===2);
 for(const frame of delta.controller.changed_complete_functions){const a=beforeRegions.find(x=>x.name===frame.name),b=afterRegions.find(x=>x.name===frame.name);add("whole changed callable frame "+frame.name,a?.body===frame.complete_before&&b?.body===frame.complete_after&&eq(H(a.body),frame.before_pin)&&eq(H(b.body),frame.after_pin));}
 add("closed thirteen review slots",controller.includes("assert index in (0,1,2,3,4,5,6,7,8,9,10,11,12)")&&eq(binding.closed_fixed_review_index_guard.after,Array.from({length:13},(_,i)=>i)));
 add("runtime fixed13 full14 count guards",controller.includes('assert scope["new_module_count"]==13 and scope["new_endpoint_count"]==14')&&controller.includes('assert scope["old_module_count"]==6 and scope["new_native_stages"]==39'));
 add("complete source reports retained in preflight",controller.includes('assert reviewed["native_acceptance"] is False')&&controller.includes('assert reviewed["full_public_types"]==public')&&controller.includes("assert public==expanded"));
 add("exact same-object three-stage order",controller.includes('compiled=self.stage(index,"compile",target)')&&controller.includes('self.stage(index,"replay",target)')&&controller.includes('audited=self.stage(index,"audit",target)')&&controller.includes("assert audit_axioms==compile_axioms"));
 add("complete native terminal counts",controller.includes("assert len(self.receipts)==39 and len(self.accepted)==13")&&controller.includes('"endpoint_count":14,"explicit_imported_types":14')&&controller.includes('"strict_compilations":13,"official_same_object_replays":13,"native_processes":39'));
 add("workflow resources and original single attempt preserved",workflow.includes("timeout-minutes: 40")&&workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -t 1200")&&workflow.includes("taskset -c")&&controller.includes('assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"'));
 add("current review contract binds core",contract.reviewed_commit===core&&contract.source_snapshot===core&&contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 add("current contract exact counts",contract.new_module_count===13&&contract.new_endpoint_count===14&&contract.new_native_stages===39&&contract.old_module_count===6&&contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&eq(contract.blockers,[]));
 for(const[role,pin]of Object.entries(contract.roles)){const path=pin.path.slice(G.length+1),p=H(F[path]);add("complete control role "+role,pin.path===G+"/"+path&&eq(p,{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}));}

 const allTypes=[],api=j("SOURCE_API_BINDINGS.json");
 for(let i=0;i<scope.targets.length;i++){
   const t=scope.targets[i],tag=t.module,sp=t.source_path.slice(G.length+1),ap=t.audit_path.slice(G.length+1),s=F[sp],a=F[ap],rp=t.original_source_review.local_file,r=j(rp),ds=L.declarations(s).filter(d=>!d.private),examples=L.auditExamples(a),tm=types.modules[i];
   const st=H(s),at=H(a);
   add(tag+" exact source pin",st.bytes===t.source_bytes&&st.sha256===t.source_sha256&&st.git_blob===t.source_git_blob);
   add(tag+" exact audit pin",at.bytes===t.audit_bytes&&at.sha256===t.audit_sha256&&at.git_blob===t.audit_git_blob);
   const sourceNames=ds.map(d=>tag+"."+d.name),rawPublic=Object.fromEntries(ds.map(d=>[tag+"."+d.name,d.raw_type])),fullPublic=Object.fromEntries(ds.map(d=>[tag+"."+d.name,d.raw_type.trim()]));
   const rawAudit=Object.fromEntries(examples.map((d,n)=>[t.endpoints[n],d.raw_type])),fullAudit=Object.fromEntries(examples.map((d,n)=>[t.endpoints[n],d.raw_type.trim()]));
   add(tag+" full public endpoint inventory",eq(sourceNames,t.endpoints)&&examples.length===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
   add(tag+" complete expanded audit types",eq(fullPublic,fullAudit));
   add(tag+" exact full type inventory",tm.module===tag&&eq(tm.endpoints,t.endpoints)&&eq(tm.raw_public_types,rawPublic)&&eq(tm.raw_expanded_types,rawAudit)&&eq(tm.full_public_types,fullPublic)&&eq(tm.full_expanded_types,fullAudit));
   const imp=s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),aimp=a.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
   add(tag+" exact direct imports",eq(imp,t.imports)&&eq(aimp,[tag]));
   add(tag+" accepted or earlier selected imports",imp.every(x=>x==="Std"||oldProject.old_modules.some(n=>n.module===x)||modules.slice(0,i).includes(x)));
   const commands=s.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),auditCommands=a.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14));
   add(tag+" exact source axiom commands",eq(commands,t.source_axiom_commands)&&eq(commands.map(x=>x.includes(".")?x:tag+"."+x),t.endpoints));
   add(tag+" exact audit axiom commands",eq(auditCommands,t.endpoints)&&eq(auditCommands,t.audit_axiom_commands));
   add(tag+" full importer audit scope",a.includes("open DecimalDigits FoldedDecimal Lychrel196")&&a.includes("set_option autoImplicit false")&&a.includes("set_option Elab.async false"));
   add(tag+" genuine report state",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===t.source_origin_commit&&r.module===tag&&eq(r.endpoints,t.endpoints)&&r.checks_failed===0&&eq(r.blockers,[])&&r.native_acceptance===false);
   add(tag+" genuine report full type agreement",r.full_expanded_audit_matches_public_type_byte_for_byte===true&&eq(r.full_public_types,fullPublic)&&eq(r.full_expanded_types,fullAudit));
   for(const role of ["source","audit"]){const e=r[role];add(tag+" genuine "+role+" origin agreement",e.commit===t[role+"_origin_commit"]&&e.path===t[role+"_origin_path"]&&e.bytes===t[role+"_bytes"]&&e.sha256===t[role+"_sha256"]&&e.git_blob_sha1===t[role+"_git_blob"]);}
   const rr=H(F[rp]),pin=t.original_source_review;
   add(tag+" genuine review original bytes",rr.bytes===pin.bytes&&rr.sha256===pin.sha256&&rr.git_blob===pin.git_blob);
   const ar=api.targets[i];
   add(tag+" API inventory mirrors actual full types",ar.module===tag&&eq(ar.endpoints,t.endpoints)&&eq(ar.imports,t.imports)&&eq(ar.full_public_types,fullPublic)&&eq(ar.full_expanded_types,fullAudit));
   add(tag+" preparer did not edit source or audit",t.source_or_audit_edited===false);
   allTypes.push(...sourceNames);
 }
 add("global full14 audit coverage",types.new_module_count===13&&types.new_endpoint_count===14&&types.modules.length===13&&allTypes.length===14&&eq(allTypes,endpoints));
 for(const b of I.origin_bindings){
   const meta=I.actual_metadata[b.commit],parts=b.path.split("/");
   add("actual original source/report path "+b.id,meta?.tree.sha===b.root&&b.entry.type==="blob"&&b.entry.sha===b.expected&&b.chain.length===parts.length&&b.chain.every((e,n)=>e.path===parts[n]&&(n===0?e.tree===b.root:e.tree===b.chain[n-1].sha))&&b.chain.at(-1).sha===b.expected);
 }
 add("all83 origin paths",I.origin_bindings.length===83);
 add("old six project context exact",eq(project.old_modules,oldProject.old_modules)&&project.old_module_count===6);
 add("project exact13 and39 scope",project.new_module_count===13&&project.new_endpoint_count===14&&project.new_native_stages===39&&eq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 add("exact project topological order",eq(project.project_order,project.old_modules.map(n=>n.module).concat(modules)));
 const seen=new Set(["Std"]);let edgeCount=0;
 for(const node of project.old_modules.concat(project.new_modules)){const deps=node.imports.filter(x=>x.startsWith("P196."));add("project closed imports "+node.module,deps.every(x=>seen.has(x))&&eq(project.project_edges[node.module],deps));if(modules.includes(node.module))edgeCount+=deps.filter(x=>modules.includes(x)).length;seen.add(node.module);}
 add("exact six selected internal dependency edges",edgeCount===6);
 add("unselected dependencies and old reruns absent",eq(project.unselected_dependencies,[])&&project.native_reexecution_of_old===0);
 for(const node of project.old_modules){const pin=I.old_objects[node.module];add("retained original object "+node.module,pin?.bytes===node.object_bytes&&pin?.sha256===node.object_sha256&&node.new_native_calls===0);}
 for(const[name,pin]of Object.entries(I.baseline.fixed_pins))add("unchanged original provider/input "+name,eq(H(F[name]),pin));
 add("all111 original graft bindings retained",j("ORIGINAL_GIT_BINDINGS.json").grafts.length===111&&j("ORIGINAL_GIT_BINDINGS.json").original_payload_downloads===0);
 const excluded=preparation.known_accepted_targets_excluded;
 add("exact60 accepted exclusions",excluded.length===60&&new Set(excluded).size===60&&eq(excluded.slice().sort(),I.baseline.excluded.concat(I.accepted_latest).sort()));
 add("accepted2 excluded from target and source copies",I.accepted_latest.every(x=>excluded.includes(x)&&!modules.includes(x))&&modules.every(x=>!excluded.includes(x)));
 add("preparation scope and inactive state exact",eq(preparation.counts,{new_modules:13,new_endpoints:14,new_stages:39,old_imports:6,old_grafts:111,accepted_exclusions:60})&&preparation.activation_allowed===false&&preparation.expected_native_head===null&&preparation.original196_status==="UNDECIDED");
 add("actual target descriptor",H(canon(scope.targets)).sha256===contract.target_descriptor_sha256&&contract.target_descriptor_sha256==="44a0a00861b86d431c5cbf9dc0b6445c8fed683293ebb2f3d35e50a4a6fa79ff");
 add("488 author checks reproduced separately",I.preparer_reproduction.checks_passed===488&&I.preparer_reproduction.checks_failed===0&&I.preparer_reproduction.generated_files===93&&I.preparer_reproduction.native_invocations===0);
 const latest=["P196.Actual196NongrowthAdjacency.ThirteenSevenZeroIncomingProfile","P196.Actual196NongrowthAdjacency.SixThirteenNineIncomingProfile"];
 add("exact accepted two excluded",eq(I.accepted_latest,latest)&&latest.every(x=>excluded.includes(x)&&!modules.includes(x)));
 const defer=j("DEFERRED_ACCEPTED_PROVIDER_CONSUMER.json");
 add("dependent selected6139 wrapper remains outside targets",!modules.includes("P196.Actual196NongrowthAdjacency.SixThirteenNineSelectedNongrowthProfile")&&!!defer);
 add("1912 first and repaired31614 second",modules[0]==="P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile"&&modules[1]==="P196.Actual196NongrowthAdjacency.ThreeSixFourteenIncomingObstruction"&&scope.targets[1].source_git_blob==="8f7877c2fad6a8de6db9889b0ac805348220a981"&&scope.targets[1].original_source_review.git_blob==="5ebd0f962b53a19bfb678ad786f3d077bf2a3921");
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-r95-affine-nine-consumers-control-review-v1",status:failed.length?"CONTROL_SOURCE_BLOCKED":"CONTROL_SOURCE_PASS_NATIVE_PENDING",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed.map(x=>x.name),reviewed_commit:core,source_snapshot:core,new_module_count:13,new_endpoint_count:14,new_native_stages:39,old_module_count:6,target_descriptor_sha256:contract.target_descriptor_sha256,source_api_reviews_preserved:failed.length===0,source_audit_changed:false,reviewer:"Root95",preparer:"IncomingRepairGate",independence:"Root control review; existing independent mathematical source reviews are reused without reproof.",current_core:I.core.sha,documentary_binding:I.binding.sha,current_preparer_final:I.final.sha,complete_core_versions:165,complete_binding_versions:6,complete_final_versions:1,complete_versions:172,author_preparation_checks_attributed:I.preparer_reproduction,native_runs:0,original_endpoint_requests:0,accepted_proof_replays:0,scalar_census:0,native_status:"NOT_RUN",scope_status:scope.status,original196_status:"UNDECIDED",...contract.roles};
}
