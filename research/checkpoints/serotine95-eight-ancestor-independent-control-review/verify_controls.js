function eightReviewHelpers(input,pin){
 const checks=[],add=(name,ok,detail=null)=>checks.push({name,status:ok?"PASS":"FAIL",detail});
 const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),c=input.config,f=input.files;
 const raw=k=>{if(typeof f[k]?.content!=="string")throw Error("Missing full text "+k);return f[k].content;},js=k=>JSON.parse(raw(k));
 const pinEq=(p,q)=>p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob===(q.git_blob||q.git_blob_sha1);
 const corePaths=input.core_git_delta.files.map(x=>x.filename),finalPaths=input.final_git_delta.files.map(x=>x.filename);
 const current=n=>f["core:"+n]?raw("core:"+n):raw("baseline:"+n);
 const counts=o=>o.new_module_count===1&&o.new_endpoint_count===4&&o.new_native_stages===3&&o.old_module_count===2;
 const asciiJson=v=>JSON.stringify(sort(v)).replace(/[\u007f-\uffff]/g,x=>"\\u"+x.charCodeAt(0).toString(16).padStart(4,"0"));
 return {checks,add,sort,eq,c,f,raw,js,pinEq,corePaths,finalPaths,current,counts,asciiJson};
}

function verifyEightControlDelta(input,pin,helpers){
 const h=helpers(input,pin),{checks,add,eq,c,f,raw,js,pinEq,corePaths,finalPaths,current}=h;
 for(const [key,file]of Object.entries(f)){const p=pin(file.content);add("full_input_git_blob_"+key,p.git_blob===file.sha,p);}
 const cn="prepare_head749_filter_arithmetic_gate.py",wn="research-serotine95-head749-filter-arithmetic.yml.txt";
 const bc=raw("baseline:"+cn),nc=raw("core:"+cn),bw=raw("baseline:"+wn),nw=raw("core:"+wn),old=js("baseline:CONTROL_REVIEW_CONTRACT.json"),now=js("core:CONTROL_REVIEW_CONTRACT.json"),peer=js("baseline:genuine_peer"),root=js("baseline:root_review");
 add("genuine_historical_peer_exact_bytes",pinEq(pin(raw("baseline:genuine_peer")),{bytes:49039,git_blob:"5e88284be9ca450e36366c266d6fa1c7c7111239",sha256:"301bd77a4a6753b3efb1f9b66a8ec4c45c898e91e276d260e02fdf43b475271f"}));
 add("genuine_historical_root_exact_bytes",pinEq(pin(raw("baseline:root_review")),{bytes:8522,git_blob:"a0b0375e8d9851c4b4367c694f35aef6f07b3ac2",sha256:"f69333712d8c4c2e59473273e312dfdf25f956a3c5a28dd6c1780a8aa470a6e2"}));
 for(const [label,r,n]of [["peer",peer,170],["root",root,66]])add("historical_"+label+"_actual_success",r.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&r.reviewed_commit==="8ddca414d879fedfc0ad65ab42eb423a1cc0ba78"&&r.checks_passed===n&&r.checks_failed===0&&eq(r.blockers,[]));
 const roles=["controller","adapter","workflow","project_closure","original_import_bindings","seven_intake_slot","original_graft_bindings"];
 add("seven_current_role_names",eq(Object.keys(now.roles).sort(),roles.slice().sort()));
 for(const role of roles){const a=old.roles[role],b=now.roles[role],name=a.path.slice(c.prefix.length+1);add("historical_authenticated_role_"+role,a.path===b.path&&pinEq(pin(raw("baseline:"+name)),a)&&pinEq(pin(raw("baseline:"+name)),peer[role])&&pinEq(pin(raw("baseline:"+name)),root[role]));add("current_actual_role_"+role,pinEq(pin(current(name)),b));if(!["controller","workflow","project_closure"].includes(role))add("unchanged_inherited_role_"+role,eq(a,b)&&!corePaths.includes(a.path)&&!finalPaths.includes(a.path));}
 add("core_exact_commit_parent_tree",input.core_git.sha===c.reviewed&&input.core_git.tree.sha===c.core_tree&&eq(input.core_git.parents.map(x=>x.sha),[c.baseline]));
 const gd=input.core_git_delta;add("core_actual_compare_complete",gd.status==="ahead"&&gd.ahead_by===1&&gd.behind_by===0&&gd.total_commits===1&&gd.files.length===19&&gd.files.filter(x=>x.status==="modified").length===7&&gd.files.filter(x=>x.status==="added").length===12);
 add("core_only_inactive_packet_paths",corePaths.every(p=>p.startsWith(c.prefix+"/")));
 const delta=js("core:EIGHT_HISTORY_CONTROL_DELTA.json");
 add("delta_exact_retired_baseline",delta.baseline_commit===c.baseline);
 add("delta_controller_actual_pins",pinEq(pin(bc),delta.baseline_controller)&&pinEq(pin(nc),delta.revised_controller));
 add("delta_workflow_actual_pins",pinEq(pin(bw),delta.baseline_workflow)&&pinEq(pin(nw),delta.revised_workflow));
 const patchNames=["module_docstring","activation_branch","single_module_four_endpoints","target_descriptor_sha","current_metadata_input_pins","exact_control_and_input_paths","scope_schema","scope_counts","unfrozen_scope_message","control_review_schema","control_review_counts","project_schema_counts","single_target_review_index","exact_accepted_module_stage_counts","four_endpoint_receipt","single_full_audit_collect"];
 add("exact_sixteen_controller_patch_names",eq(delta.controller_patches.map(x=>x.name),patchNames));
 add("exact_five_workflow_patch_names",eq(delta.workflow_patches.map(x=>x.name),["workflow_title","branch","concurrency","preflight_label","native_label"]));
 function invert(label,before,after,ps){let x=before;for(const p of ps){const count=x.split(p.before).length-1;add(label+"_forward_unique_"+p.name,count===1);if(count===1)x=x.replace(p.before,p.after);}add(label+"_whole_forward",x===after);for(const p of ps.slice().reverse()){const count=x.split(p.after).length-1;add(label+"_reverse_unique_"+p.name,count===1);if(count===1)x=x.replace(p.after,p.before);}add(label+"_whole_inverse",x===before);}
 invert("controller",bc,nc,delta.controller_patches);invert("workflow",bw,nw,delta.workflow_patches);
 function regions(text){const lines=text.split(/(?<=\n)/),marks=[];let pos=0,cls=null;for(const line of lines){const cm=/^class ([A-Za-z_]\w*)/.exec(line);if(cm){cls=cm[1];marks.push({pos,indent:0});}const fm=/^( *)def ([A-Za-z_]\w*)\(/.exec(line);if(fm&&(fm[1].length===0||fm[1].length===4))marks.push({pos,indent:fm[1].length,name:fm[1].length===4?cls+"."+fm[2]:fm[2]});if(/^if __name__==/.test(line))marks.push({pos,indent:0});pos+=line.length;}const out={};for(let i=0;i<marks.length;i++){const a=marks[i];if(!a.name)continue;let end=text.length;for(let j=i+1;j<marks.length;j++)if(marks[j].indent<=a.indent){end=marks[j].pos;break;}if(Object.hasOwn(out,a.name))throw Error("Duplicate "+a.name);out[a.name]=text.slice(a.pos,end);}return out;}
 const br=regions(bc),nr=regions(nc),fm=js("core:EIGHT_HISTORY_FUNCTION_BINDINGS.json");
 add("exact_thirty_three_callable_inventory",Object.keys(br).length===33&&eq(Object.keys(br).sort(),Object.keys(nr).sort()));
 const changed=Object.keys(br).filter(n=>br[n]!==nr[n]),unchanged=Object.keys(br).filter(n=>br[n]===nr[n]);
 add("exact_five_changed_callables",eq(changed,["load_scope","bind_control_review","preflight","NativeGate.execute","collect"]));
 add("exact_twenty_eight_unchanged_callables",unchanged.length===28&&eq(unchanged,fm.unchanged_callables)&&eq(changed,fm.changed_callables));
 for(const name of Object.keys(br)){const r=fm.bindings.find(x=>x.name===name);add("independent_callable_binding_"+name,!!r&&pinEq(pin(br[name]),r.before)&&pinEq(pin(nr[name]),r.after)&&r.unchanged===(br[name]===nr[name]));}
 for(const name of ["prepare","restore_original_imports","seven_reader_module","provider_module","native_limits","child_limits","observed_axioms","NativeGate.__init__","NativeGate.sources","NativeGate.objects","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage","execute","main"])add("protected_complete_body_"+name,br[name]===nr[name]);
 add("two_stage_nested_closures_exact",br["NativeGate.stage"]===nr["NativeGate.stage"]&&eq([...nr["NativeGate.stage"].matchAll(/^        def (\w+)\(/gm)].map(x=>x[1]),["kill_group","interrupt"]));
 let ex=br["NativeGate.execute"];for(const p of delta.controller_patches.filter(x=>["exact_accepted_module_stage_counts","four_endpoint_receipt"].includes(x.name)))ex=ex.replace(p.before,p.after);
 add("native_execute_only_two_cardinality_substitutions",ex===nr["NativeGate.execute"]);
 add("collect_only_single_audit_range_change",br.collect.replace("for index in range(1,3):","for index in range(1,2):")===nr.collect);
 add("native_strict_flags_exact",nc.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 add("native_caps_unchanged",nc.includes("CAP=8*1024**3\nBUDGET=1200\n")&&nw.includes("ulimit -v 8388608")&&nw.includes("ulimit -s 65536")&&nw.includes("ulimit -t 1200")&&nw.includes("timeout --signal=TERM --kill-after=10s 1200")&&nw.includes('LEAN_NUM_THREADS: "1"'));
 add("same_object_and_axiom_checks_retained",nr["NativeGate.stage"].includes('command=[self.checker,"-v",module]')&&nr["NativeGate.stage"].includes('assert after_object==before_object, "same-object replay/audit changed an object"')&&nr["NativeGate.execute"].includes("assert audit_axioms==compile_axioms")&&nc.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}'));
 let we=bw.slice(bw.indexOf("permissions:"));for(const p of delta.workflow_patches.slice(2))we=we.replace(p.before,p.after);
 add("workflow_all_resource_and_command_bytes_retained",we===nw.slice(nw.indexOf("permissions:")));
 const md=js("core:EIGHT_HISTORY_METADATA_DELTA.json");add("exact_five_metadata_replacements",md.baseline_commit===c.baseline&&eq(md.whole_file_replacements.map(x=>x.path),["scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json"]));
 for(const p of md.whole_file_replacements)add("metadata_whole_forward_inverse_"+p.path,p.before===raw("baseline:"+p.path)&&p.after===raw("core:"+p.path)&&pinEq(pin(p.before),p.before_pin)&&pinEq(pin(p.after),p.after_pin));
 return {checks,changed_callables:changed,unchanged_callables:unchanged,roles:now.roles};
}

function verifyEightInputBindings(input,pin,helpers){
 const h=helpers(input,pin),{checks,add,eq,c,f,raw,js,pinEq,corePaths,finalPaths,current,counts,asciiJson}=h;
 const scope=js("core:scope.json"),fs=js("final:scope.json"),co=js("core:CONTROL_REVIEW_CONTRACT.json"),fc=js("final:CONTROL_REVIEW_CONTRACT.json"),nc=raw("core:prepare_head749_filter_arithmetic_gate.py");
 add("fixed_core_and_final_scope_counts",counts(scope)&&counts(fs)&&scope.targets.length===1&&fs.targets.length===1);
 add("core_and_final_unfrozen",scope.status==="UNFROZEN"&&fs.status==="UNFROZEN"&&["activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null&&fs[k]===null)&&scope.source_commit===null&&fs.source_commit===c.reviewed);
 add("final_contract_schema_and_required_snapshot",fc.required_schema==="p196-r126-eight-ancestor-control-review-v1"&&fc.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&fc.reviewed_commit===c.reviewed&&fc.source_snapshot===c.reviewed&&counts(fc)&&eq(co.roles,fc.roles));
 add("control_contract_required_booleans",fc.source_api_reviews_preserved===true&&fc.source_audit_changed===false&&eq(fc.blockers,[]));
 add("descriptor_actual_canonical_target_bytes",pin(asciiJson(scope.targets)).sha256===c.descriptor&&co.target_descriptor_sha256===c.descriptor&&fc.target_descriptor_sha256===c.descriptor&&nc.includes('TARGET_DESCRIPTOR_SHA="'+c.descriptor+'"')&&eq(scope.targets,fs.targets));
 const t=scope.targets[0],source=raw("core:sources/EightAncestorEighteenResidueZeroWitness.lean.txt"),audit=raw("core:sources/EightAncestorImportedAudit.lean.txt"),peerRaw=raw("core:reviews/EightAncestor.COMBINED_REVIEW.json"),peer=JSON.parse(peerRaw);
 add("current_source_and_audit_both_6302",t.source_origin_commit===c.source_pair&&t.audit_origin_commit===c.source_pair);
 add("actual_source_copy_exact_reviewed_pair",source===raw("origin:source")&&pinEq(pin(source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
 add("actual_full_audit_copy_exact_reviewed_pair",audit===raw("origin:audit")&&pinEq(pin(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
 add("genuine_current_source_peer_copy_exact",peerRaw===raw("origin:source_peer")&&pinEq(pin(peerRaw),t.original_source_review)&&t.original_source_review.commit===c.source_peer_commit&&t.original_source_review.path===c.source_peer_path);
 add("source_peer_standard_success_native_pending",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===c.source_pair&&peer.native_acceptance===false&&peer.checks_failed===0&&eq(peer.blockers,[])&&peer.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const role of ["source","audit"])add("source_peer_exact_"+role+"_origin",peer[role].commit===t[role+"_origin_commit"]&&peer[role].path===t[role+"_origin_path"]&&pinEq(pin(role==="source"?source:audit),peer[role]));
 const publicTypes={},expandedTypes={},rawTypes={};
 for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const n=t.module+"."+m[1],start=m.index+m[0].length,end=source.indexOf(":=",start);if(end<0||Object.hasOwn(publicTypes,n))throw Error("public declaration parse");rawTypes[n]=source.slice(start,end);publicTypes[n]=rawTypes[n].trim();}
 const examples=[...audit.matchAll(/^example\b/gm)];for(let i=0;i<examples.length;i++){const m=examples[i],start=m.index+m[0].length;expandedTypes[t.endpoints[i]]=audit.slice(start,audit.indexOf(":=",start)).trim();}
 add("four_full_colon_preserving_types_exact",eq(Object.keys(publicTypes),t.endpoints)&&examples.length===4&&eq(publicTypes,expandedTypes)&&eq(publicTypes,peer.full_public_types)&&eq(expandedTypes,peer.full_expanded_types)&&Object.values(publicTypes).every(x=>x.startsWith(":")));
 add("exact_module_four_endpoints_selection",peer.module===t.module&&eq(peer.endpoints,t.endpoints)&&t.explicit_imported_types===4&&t.source_or_audit_edited===false);
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),prints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 add("exact_accepted_import_and_new_module_audit",eq(imports(source),["P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness"])&&eq(imports(source),t.imports)&&eq(imports(audit),[t.module]));
 add("full_four_source_and_audit_axiom_commands",eq(prints(source),t.source_axiom_commands)&&eq(prints(audit),t.audit_axiom_commands)&&eq(t.source_axiom_commands,t.endpoints)&&eq(t.audit_axiom_commands,t.endpoints)&&eq(t.source_axiom_resolved_endpoints,t.endpoints));
 const api=js("core:EIGHT_HISTORY_SOURCE_API_BINDINGS.json"),inv=js("core:FULL_TYPE_INVENTORY.json");
 add("metadata_complete_type_maps_exact",eq(api.full_public_types,publicTypes)&&eq(api.full_expanded_types,expandedTypes)&&inv.modules.length===1&&eq(inv.modules[0].full_public_types,publicTypes)&&eq(inv.modules[0].full_expanded_types,expandedTypes)&&inv.new_module_count===1&&inv.new_endpoint_count===4&&inv.all_complete_types_match===true);
 for(const p of api.type_pins)add("actual_raw_and_trimmed_type_pin_"+p.endpoint,pinEq(pin(rawTypes[p.endpoint]),p.raw_type)&&pinEq(pin(publicTypes[p.endpoint]),p.canonical_type));
 const project=js("core:PROJECT_CLOSURE.json"),oldProject=js("baseline:PROJECT_CLOSURE.json"),sel=js("core:EIGHT_HISTORY_DEPENDENCY_SELECTION.json");
 const oldModules=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness"];
 add("fixed_project_counts_and_topology",counts(project)&&project.schema==="p196-r126-eight-ancestor-project-closure-v1"&&eq(project.project_order,[...oldModules,t.module])&&eq(project.new_modules,[{module:t.module,imports:t.imports,endpoints:t.endpoints}]));
 add("exact_original_foundation_and_seven_descriptors",eq(project.old_modules,oldProject.old_modules)&&eq(project.old_modules.map(x=>x.module),oldModules));
 add("three_node_closed_dependency_graph",eq(project.project_edges,{[oldModules[0]]:[],[oldModules[1]]:[oldModules[0]],[t.module]:[oldModules[1]]})&&eq(project.unselected_dependencies,[])&&project.native_reexecution_of_old===0);
 add("fixed_original_objects",project.old_modules[0].object_bytes===13922984&&project.old_modules[0].object_sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"&&project.old_modules[1].object_bytes===1325736&&project.old_modules[1].object_sha256==="abddd9ff421e8b36dbb9f9fe1f2971c8ee0ac8d2ed71b371eb85a0a281a9e676");
 add("standalone_seven_null_trace_and_key",project.old_modules[1].original_trace_sha256===null&&project.old_modules[1].canonical_replay_key===null&&eq(project.standalone_null_trace_modules,[oldModules[1]]));
 add("finite_copy_and_family_unselected",sel.finite_copy_selected===false&&sel.unbounded_family_selected===false&&eq(project.unselected_new_history_modules,["P196.Actual196NongrowthAdjacency.FiniteSeparatedCopy","P196.Actual196NongrowthAdjacency.SevenAncestorUnboundedCentralFamily"]));
 add("dependency_selection_exact",eq(sel.restore_only_modules,project.old_modules)&&eq(sel.project_order,project.project_order)&&eq(sel.project_edges,project.project_edges)&&eq(sel.new_modules,[t.module])&&eq(sel.new_endpoints,t.endpoints)&&sel.accepted_module_native_calls===0);
 add("scope_zero_old_native_and_new_tool_work",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false&&eq(scope.pending119_dependencies,[])&&scope.target_sources_unchanged===true&&scope.authentic_original_receipt_binding===true&&scope.seven_ancestor_original_bytes_ready===true);
 const m=/^INPUT_PINS=(\{[\s\S]*?\n\})\nCONTROL_PATHS=/m.exec(nc);if(!m)throw Error("INPUT_PINS parse");const pins=JSON.parse(m[1]);
 add("six_fixed_metadata_pins",Object.keys(pins).length===6);
 for(const [name,p]of Object.entries(pins)){const x=pin(current(name));add("actual_controller_input_pin_"+name,x.bytes===p.bytes&&x.sha256===p.sha256);}
 const manifest=js("final:EIGHT_HISTORY_INPUT_MANIFEST.json"),prep=js("final:EIGHT_HISTORY_PREPARATION_MANIFEST.json");
 const parseList=name=>{const m=new RegExp("^"+name+"=(\\[[\\s\\S]*?\\n\\])","m").exec(nc);if(!m)throw Error(name+" parse");return JSON.parse(m[1]);};
 const execNames=parseList("EXECUTABLE_INPUT_FILES"),controlNames=parseList("CONTROL_FILES");
 add("fourteen_executable_inputs_exact",execNames.length===14&&eq(execNames.map(n=>c.prefix+"/"+n),manifest.executable_input_files.map(x=>x.path)));
 add("twenty_one_evidence_control_inputs",controlNames.length===21&&controlNames.includes("reviews/EightAncestor.COMBINED_REVIEW.json")&&!controlNames.some(x=>/reviews\/(Finite|Unbounded)/.test(x)));
 for(const p of manifest.executable_input_files){const n=p.path.slice(c.prefix.length+1),file=f["core:"+n]||f["baseline:"+n];if(file)add("executable_manifest_full_text_pin_"+n,pinEq(pin(file.content),p));else{const d=input.baseline_directory.find(x=>x.path===p.path);add("executable_manifest_inherited_git_pin_"+n,!!d&&d.sha===p.git_blob&&d.size===p.bytes&&p.full_text_read===false&&p.sha256===null&&!corePaths.includes(p.path)&&!finalPaths.includes(p.path));}}
 for(const p of manifest.inherited_original_files){const d=input.baseline_directory.find(x=>x.path===p.path);add("original_custody_unchanged_"+p.path.slice(c.prefix.length+1),!!d&&d.sha===p.git_blob_or_tree&&d.size===p.bytes&&!corePaths.some(x=>x===p.path||x.startsWith(p.path+"/"))&&!finalPaths.some(x=>x===p.path||x.startsWith(p.path+"/"))&&p.unchanged_by_complete_compare===true);}
 add("final_manifests_core_and_roles",manifest.source_snapshot===c.reviewed&&eq(manifest.roles,co.roles)&&eq(manifest.selected_target,t)&&prep.source_snapshot===c.reviewed&&prep.source_tree===c.core_tree&&counts(prep)&&eq(prep.roles,co.roles)&&prep.target_descriptor_sha256===c.descriptor);
 add("final_preparation_inactive",prep.scope_status==="UNFROZEN"&&prep.root_control_review===null&&prep.independent_control_review===null&&prep.activation_base===null&&eq(prep.blockers,[]));
 return {checks,full_public_types:publicTypes,type_lengths:Object.fromEntries(Object.entries(publicTypes).map(([k,v])=>[k,pin(v).bytes]))};
}

function verifyEightFinalBindings(input,pin,helpers){
 const {checks,add,eq,c,f,raw,js,pinEq,corePaths,finalPaths}=helpers(input,pin);
 add("final_exact_commit_parent_tree",input.final_git.sha===c.final&&input.final_git.tree.sha===c.final_tree&&eq(input.final_git.parents.map(x=>x.sha),[c.binding]));
 const git=input.final_git_delta;
 add("final_actual_compare_complete",git.ahead_by===2&&git.behind_by===0&&git.total_commits===2&&eq(git.commits.map(x=>x.sha),[c.binding,c.final]));
 const mod=["scope.json","CONTROL_REVIEW_CONTRACT.json"].map(n=>c.prefix+"/"+n),added=["EIGHT_HISTORY_FINAL_BINDING_DELTA.json","EIGHT_HISTORY_INPUT_MANIFEST.json","EIGHT_HISTORY_PREPARATION_MANIFEST.json","EIGHT_HISTORY_SOURCE_READBACK_RECEIPT.json","EIGHT_HISTORY_PUBLICATION_READBACK.json"].map(n=>c.prefix+"/"+n);
 add("final_only_documentary_paths",eq(git.files.filter(x=>x.status==="modified").map(x=>x.filename).sort(),mod.sort())&&eq(git.files.filter(x=>x.status==="added").map(x=>x.filename).sort(),added.sort()));
 const delta=js("final:EIGHT_HISTORY_FINAL_BINDING_DELTA.json");
 add("exact_three_final_binding_leaves",delta.source_snapshot===c.reviewed&&eq(delta.field_changes,[{file:"scope.json",path:["source_commit"],before:null,after:c.reviewed},{file:"CONTROL_REVIEW_CONTRACT.json",path:["reviewed_commit"],before:null,after:c.reviewed},{file:"CONTROL_REVIEW_CONTRACT.json",path:["source_snapshot"],before:null,after:c.reviewed}]));
 add("exact_two_final_whole_replacements",eq(delta.whole_file_replacements.map(x=>x.path),["scope.json","CONTROL_REVIEW_CONTRACT.json"]));
 for(const p of delta.whole_file_replacements){const a=JSON.parse(p.before),b=JSON.parse(p.after);for(const q of delta.field_changes.filter(x=>x.file===p.path)){add("final_binding_prior_"+p.path+"_"+q.path[0],eq(a[q.path[0]],q.before));a[q.path[0]]=q.after;b[q.path[0]]=q.before;}add("final_binding_full_forward_inverse_"+p.path,p.before===raw("core:"+p.path)&&p.after===raw("final:"+p.path)&&pinEq(pin(p.before),p.before_pin)&&pinEq(pin(p.after),p.after_pin)&&eq(a,JSON.parse(p.after))&&eq(b,JSON.parse(p.before)));}
 const sr=js("final:EIGHT_HISTORY_SOURCE_READBACK_RECEIPT.json"),rr=js("final:EIGHT_HISTORY_PUBLICATION_READBACK.json");
 add("author_core_receipt_nineteen_exact_versions",sr.source_snapshot===c.reviewed&&sr.readbacks.length===19&&sr.complete_readbacks===19&&sr.exact_readbacks===19);
 add("author_final_receipt_twenty_five_prior_versions",rr.source_snapshot===c.reviewed&&rr.documentary_commit===c.binding&&rr.source_readbacks.length===19&&rr.documentary_readbacks.length===6&&rr.complete_file_version_readbacks===25&&rr.exact_readbacks===25);
 add("author_core_and_final_readbacks_agree",eq(sr.readbacks,rr.source_readbacks));
 for(const [phase,rows]of [["core",rr.source_readbacks],["final",rr.documentary_readbacks]])for(const row of rows){const n=row.path.slice(c.prefix.length+1),file=f[phase+":"+n];add("author_readback_authenticated_"+phase+"_"+n,!!file&&pinEq(pin(file.content),row)&&file.sha===row.returned_git_blob&&row.exact===true&&row.commit===(phase==="core"?c.reviewed:c.binding));}
 add("actual_core_paths_equal_author_receipt",eq(corePaths.slice().sort(),rr.source_delta_paths.slice().sort()));
 add("actual_binding_paths_equal_author_receipt",eq(finalPaths.filter(x=>!x.endsWith("/EIGHT_HISTORY_PUBLICATION_READBACK.json")).sort(),rr.documentary_delta_paths.slice().sort()));
 add("final_receipt_actual_full_hash",pinEq(pin(raw("final:EIGHT_HISTORY_PUBLICATION_READBACK.json")),{bytes:18125,git_blob:"ae0cb56cae509041f5d04d4bc65c2252b5b9c3b5",sha256:"43f95a7fcaca75d3a9314e74aaec30c065002e3106c7c764359c208901e8506a"}));
 const changed=new Map([...input.core_git_delta.files,...input.final_git_delta.files].map(x=>[x.filename,x]));
 for(const [key,file]of Object.entries(f)){
  if(!key.startsWith("core:")&&!key.startsWith("final:"))continue;
  const phase=key.slice(0,key.indexOf(":")),name=key.slice(key.indexOf(":")+1),path=c.prefix+"/"+name;
  const actual=(phase==="core"?input.core_git_delta.files:input.final_git_delta.files).find(x=>x.filename===path);
  if(actual)add("actual_git_compare_blob_"+key,actual.sha===file.sha);
 }
 return {checks};
}

export function verifyEightNativeControls(input,pin){
 const results=[verifyEightControlDelta(input,pin,eightReviewHelpers),verifyEightInputBindings(input,pin,eightReviewHelpers),verifyEightFinalBindings(input,pin,eightReviewHelpers)];
 const checks=results.flatMap(x=>x.checks),failures=checks.filter(x=>x.status!=="PASS");
 return {schema:"p196-eight-ancestor-independent-control-verification-v1",status:failures.length?"FAIL":"PASS",reviewed_commit:input.config.reviewed,complete_preparation_commit:input.config.final,checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,changed_callables:results[0].changed_callables,unchanged_callables:results[0].unchanged_callables,roles:results[0].roles,type_lengths:results[1].type_lengths};
}
