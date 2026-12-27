function rootOneControlReview(I,H,L,PY){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 function sort(x){if(Array.isArray(x))return x.map(sort);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]));return x;}
 const canon=x=>JSON.stringify(x===undefined?null:sort(x)),eq=(a,b)=>canon(a)===canon(b),F=I.files,G=I.gate,j=p=>JSON.parse(F[p]);
 const core="a1a3d569d13c22b2861a0c7f23513ea7db8bcfb7",scope=j("scope.json"),project=j("PROJECT_CLOSURE.json"),types=j("FULL_TYPE_INVENTORY.json"),preparation=j("PREPARATION_MANIFEST.json"),contract=j("CONTROL_REVIEW_CONTRACT.json");
 const oldScope=I.baseline.frozen_scope,oldProject=I.baseline.project,modules=scope.targets.map(t=>t.module),endpoints=scope.targets.flatMap(t=>t.endpoints);
 add("actual immutable core",I.core.sha===core&&I.core.tree.sha==="1438e2e601f2c83942333d49831f1fe0be9043ca"&&eq(I.core.parents.map(p=>p.sha),["604905d7b243453a7d6174cbfd16bb9a2747d3b8"]));
 add("actual documentary binding",I.binding.sha==="e56b7c67376044c7fab93ea6087c87236eb07b0c"&&I.binding.tree.sha==="e34c29971b3fc26d064cd25ed486c638dcba7626"&&eq(I.binding.parents.map(p=>p.sha),[core]));
 add("actual documentary final",I.final.sha==="b09b2b9debf9fbc476371a993c2403e8a44c58ac"&&I.final.tree.sha==="3eec648113d55a5d92afc75b3883e6bd9bc10473"&&eq(I.final.parents.map(p=>p.sha),[I.binding.sha]));
 add("isolated repaired module",eq(modules,["P196.Actual196NongrowthAdjacency.FourElevenEvenThirdIncomingProfile"])&&endpoints.length===1);
 add("fixed one module full one endpoint three stages old six",scope.new_module_count===1&&scope.new_endpoint_count===1&&scope.new_native_stages===3&&scope.old_module_count===6);
 add("unarmed exact source binding",scope.status==="UNFROZEN"&&scope.source_commit===core&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 add("exact branch and native mode",scope.activation_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&scope.mode==="standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit");
 add("old native and canonical actions zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 add("source receipts and dependency qualifications",scope.target_sources_unchanged===true&&scope.authentic_original_receipt_binding===true&&eq(scope.pending119_dependencies,[]));
 add("exact150 path core delta",I.core_delta.changes.length===150&&I.core_delta.changes.filter(x=>!x.old).length===93&&I.core_delta.changes.filter(x=>x.old&&x.current).length===21&&I.core_delta.changes.filter(x=>!x.current).length===36&&I.core_delta.changes.every(x=>x.path.startsWith(G+"/")));
 add("accepted active source audit and review removals exact",eq(I.core_delta.changes.filter(x=>!x.current).map(x=>x.path.slice(G.length+1)).sort(),I.manifest.removed_active_paths.slice().sort()));
 add("six binding modifications only",I.binding_delta.changes.length===6&&I.binding_delta.changes.every(x=>x.old&&x.current));
 add("one final receipt replacement only",I.final_delta.changes.length===1&&I.final_delta.changes[0].path===G+"/PUBLICATION_READBACK.json"&&!!I.final_delta.changes[0].old);
 add("four documentary frames six identity leaves",I.binding_leaves.length===6&&I.binding_leaves.every(x=>x.before===null&&x.after===core)&&new Set(I.binding_leaves.map(x=>x.file)).size===4);
 for(const e of I.manifest.entries){add("complete core text "+e.path,eq(H(I.core_files[e.path]),{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob}));const p=I.core_paths[e.path];add("actual core tree path "+e.path,p?.type==="blob"&&p.sha===e.git_blob&&p.size===e.bytes);}
 add("124 exact complete core texts",Object.keys(I.core_files).length===124&&I.manifest.entries.length===123&&I.manifest.complete_current_text_files_including_manifest===124&&H(I.core_files["CURRENT_CORE_FILE_MANIFEST.json"]).git_blob==="59450aaca0e392c795f999f0fc326ea7f59be02f");
 for(const p of Object.keys(I.bound_pins))add("complete bound text "+p,eq(H(F[p]),I.bound_pins[p]));
 for(const [p,v]of Object.entries(I.protected_paths))add("protected tree unchanged "+p,v.parent?.sha===v.core?.sha&&v.core?.type==="tree");
 add("111 original member subtree retained",I.protected_paths[G+"/original-members"].core.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 for(const m of I.expected_metadata){const a=I.actual_metadata[m.sha];add("actual source and custody metadata "+m.sha,a?.sha===m.sha&&a.tree.sha===m.tree.sha&&eq(a.parents.map(p=>p.sha),m.parents.map(p=>p.sha)));}
 for(const a of I.ancestry)add("actual required ancestry "+a.required_ancestor,a.path[0]===I.core.parents[0].sha&&a.path.at(-1)===a.required_ancestor&&a.path.every((s,i)=>i===a.path.length-1||I.actual_metadata[s]?.parents.some(p=>p.sha===a.path[i+1])));
 for(const r of I.origin_bindings){const m=I.actual_metadata[r.commit];add("actual original source report path "+r.id,m?.tree.sha===r.root&&r.entry?.type==="blob"&&r.entry.sha===r.pin.git_blob);}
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
 add("closed single review slot",controller.includes("assert index in (0,)")&&eq(binding.closed_fixed_review_index_guard.after,[0]));
 add("runtime fixed1 full1 count guards",controller.includes('assert scope["new_module_count"]==1 and scope["new_endpoint_count"]==1')&&controller.includes('assert scope["old_module_count"]==6 and scope["new_native_stages"]==3'));
 add("complete source reports retained in preflight",controller.includes('assert reviewed["native_acceptance"] is False')&&controller.includes('assert reviewed["full_public_types"]==public')&&controller.includes("assert public==expanded"));
 add("exact same-object three-stage order",controller.includes('compiled=self.stage(index,"compile",target)')&&controller.includes('self.stage(index,"replay",target)')&&controller.includes('audited=self.stage(index,"audit",target)')&&controller.includes("assert audit_axioms==compile_axioms"));
 add("complete native terminal counts",controller.includes("assert len(self.receipts)==3 and len(self.accepted)==1")&&controller.includes('"endpoint_count":1,"explicit_imported_types":1')&&controller.includes('"strict_compilations":1,"official_same_object_replays":1,"native_processes":3'));
 add("workflow resources and original single attempt preserved",workflow.includes("timeout-minutes: 40")&&workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -t 1200")&&workflow.includes("taskset -c")&&controller.includes('assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"'));
 add("current review contract binds core",contract.reviewed_commit===core&&contract.source_snapshot===core&&contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 add("current contract exact counts",contract.new_module_count===1&&contract.new_endpoint_count===1&&contract.new_native_stages===3&&contract.old_module_count===6&&contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&eq(contract.blockers,[]));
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
 add("global full1 audit coverage",types.new_module_count===1&&types.new_endpoint_count===1&&types.modules.length===1&&allTypes.length===1&&eq(allTypes,endpoints));
 add("old six project context exact",eq(project.old_modules,oldProject.old_modules)&&project.old_module_count===6);
 add("project exact1 and3 scope",project.new_module_count===1&&project.new_endpoint_count===1&&project.new_native_stages===3&&eq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 add("exact project topological order",eq(project.project_order,project.old_modules.map(n=>n.module).concat(modules)));
 const seen=new Set(["Std"]);let edgeCount=0;
 for(const node of project.old_modules.concat(project.new_modules)){const deps=node.imports.filter(x=>x.startsWith("P196."));add("project closed imports "+node.module,deps.every(x=>seen.has(x))&&eq(project.project_edges[node.module],deps));if(modules.includes(node.module))edgeCount+=deps.filter(x=>modules.includes(x)).length;seen.add(node.module);}
 add("no selected internal dependency edges",edgeCount===0);
 add("unselected dependencies and old reruns absent",eq(project.unselected_dependencies,[])&&project.native_reexecution_of_old===0);
 for(const node of project.old_modules){const pin=I.old_objects[node.module];add("retained original object "+node.module,pin?.bytes===node.object_bytes&&pin?.sha256===node.object_sha256&&node.new_native_calls===0);}
 for(const[name,pin]of Object.entries(I.baseline.fixed_pins))add("unchanged original provider/input "+name,eq(H(F[name]),pin));
 add("all111 original graft bindings retained",j("ORIGINAL_GIT_BINDINGS.json").grafts.length===111&&j("ORIGINAL_GIT_BINDINGS.json").original_payload_downloads===0);

 const excluded=preparation.known_accepted_targets_excluded;
 add("exact72 measured accepted exclusions",excluded.length===72&&new Set(excluded).size===72&&eq(excluded.slice().sort(),I.baseline.excluded.concat(I.accepted_latest).sort())&&modules.every(m=>!excluded.includes(m)));
 add("accepted12 are all excluded",I.accepted_latest.length===12&&I.accepted_latest.every(m=>excluded.includes(m)&&!modules.includes(m)));
 add("saved original result bound without parser rerun",I.saved_result.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&I.saved_result.checks_passed===1277&&I.saved_result.checks_failed===0&&I.saved_result.accepted_module_count===12&&I.saved_result.accepted_endpoint_count===13&&eq(I.saved_result.partition.accepted,I.accepted_latest)&&eq(I.saved_result.partition.failed,modules));
 add("saved terminal and parser closed",I.saved_latch.terminal.state==="CLOSED"&&I.saved_latch.terminal.count===1&&I.saved_latch.parser.state==="CLOSED"&&I.saved_latch.parser.count===1);
 add("preparation exact current scope",eq(preparation.counts,{new_modules:1,new_endpoints:1,new_stages:3,old_imports:6,old_grafts:111,accepted_exclusions:72})&&preparation.activation_allowed===false&&preparation.expected_native_head===null&&preparation.original196_status==="UNDECIDED");
 add("exact current target descriptor",H(canon(scope.targets)).sha256==="a9c4d3d2ea33d081542221a7f293b561ed6bb0fde96407afedde2c91c7ce3e05"&&contract.target_descriptor_sha256==="a9c4d3d2ea33d081542221a7f293b561ed6bb0fde96407afedde2c91c7ce3e05");
 add("saved preparer execution attributed separately",I.preparer_reproduction.checks_passed===172&&I.preparer_reproduction.checks_failed===0&&I.preparer_reproduction.generated_files===56&&I.preparer_reproduction.exact===true&&I.saved_runner.status==="EXACT_SAVED_INPUT_REPRODUCTION"&&I.saved_runner.checks_passed===172&&I.saved_runner.checks_failed===0);
 const repair=j("SOURCE_STRUCTURED_REPAIR_BINDINGS.json"),oldDs=L.declarations(repair.complete_before),newDs=L.declarations(repair.complete_after);
 add("exact actual failed and repaired source bodies",repair.complete_before===I.old_source&&repair.complete_after===F["sources/FourElevenEvenThirdIncomingProfile.lean.txt"]&&eq(H(repair.complete_before),{bytes:repair.failed_source.bytes,sha256:repair.failed_source.sha256,git_blob:repair.failed_source.git_blob})&&eq(H(repair.complete_after),{bytes:repair.current_source.bytes,sha256:repair.current_source.sha256,git_blob:repair.current_source.git_blob}));
 add("only private structural body changed",oldDs.length===17&&newDs.length===17&&eq(oldDs.map(d=>[d.name,d.kind,d.private,d.raw_type]),newDs.map(d=>[d.name,d.kind,d.private,d.raw_type]))&&eq(oldDs.filter((d,i)=>d.whole!==newDs[i].whole).map(d=>d.name),["growing_four_even_third"])&&oldDs.find(d=>d.name==="growing_four_even_third").private===true);
 add("literal imported audit preserved",F["sources/ImportedAudit1.lean.txt"]===I.old_audit&&H(I.old_audit).git_blob==="c3ec913f781262975aee59c6d45ff577f34aa550");
 add("full13 caller endpoint retained",H(types.modules[0].raw_public_types[endpoints[0]]).bytes===2911&&L.explicitArguments(types.modules[0].raw_public_types[endpoints[0]]).length===13);
 add("no runtime limit changes in source",eq(repair.complete_before.split("\n").filter(s=>s.startsWith("set_option ")),repair.complete_after.split("\n").filter(s=>s.startsWith("set_option "))));
 add("future nine is outside native target",!preparation.counts.additional_85_import_closure_included&&modules.length===1&&project.old_modules.length===6);
 const failures=checks.filter(c=>!c.pass);
 return{schema:"p196-r95-affine-nine-consumers-control-review-v1",status:failures.length?"CONTROL_SOURCE_BLOCKED":"CONTROL_SOURCE_PASS_NATIVE_PENDING",reviewer:"Root95",preparer:"IncomingRepairGate",reviewed_commit:core,source_snapshot:core,new_module_count:1,new_endpoint_count:1,new_native_stages:3,old_module_count:6,target_descriptor_sha256:contract.target_descriptor_sha256,source_api_reviews_preserved:failures.length===0,source_audit_changed:false,checks,checks_passed:checks.length-failures.length,checks_failed:failures.length,blockers:failures.map(f=>f.name),current_core:core,current_preparer_final:I.final.sha,documentary_binding:I.binding.sha,complete_core_versions:124,complete_binding_versions:6,complete_final_versions:1,complete_versions:131,author_preparation_checks_attributed:I.preparer_reproduction,saved_runner_reproduction:I.saved_runner,native_runs:0,original_endpoint_requests:0,accepted_proof_replays:0,original_parser_reruns:0,scalar_census:0,native_status:"NOT_RUN",scope_status:scope.status,original196_status:"UNDECIDED",...contract.roles};
}
