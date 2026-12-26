function verifyRemainingSixControls(I,H,pythonRegions){
  const checks=[],typeBindings=[];
  const ck=(group,name,pass,detail)=>checks.push({group,name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
  const canon=x=>JSON.stringify(norm(x)).replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  const eq=(a,b)=>canon(a)===canon(b);
  const txt=k=>I.files[k].content,js=k=>JSON.parse(txt(k));
  const pinok=(body,p)=>{const q=H.pin(body);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob_sha1===(p.git_blob_sha1||p.git_blob);};
  const occur=(s,t)=>s.split(t).length-1;
  const patch=(body,subs,reverse=false)=>{for(const s of reverse?[...subs].reverse():subs){const a=reverse?s.after:s.before,b=reverse?s.before:s.after;if(occur(body,a)!==1)throw Error("Non-unique patch "+s.label);body=body.replace(a,b);}return body;};
  const leafdiff=(a,b,path="")=>{if(eq(a,b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){return [...new Set([...Object.keys(a),...Object.keys(b)])].sort().flatMap(k=>leafdiff(a[k],b[k],path+"/"+k.replace(/~/g,"~0").replace(/\//g,"~1")));}return[{path,before:a,after:b}];};
  const roles={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"};
  for(const [k,f] of Object.entries(I.files))ck("authenticated_text",k,pinok(f.content,f));
  const scope=js("scope.json"),finalScope=js("final:scope.json"),contract=js("final:CONTROL_REVIEW_CONTRACT.json"),basePeer=js("baseline_peer"),delta=js("CONTROL_DELTA.json"),baseBindings=js("BASELINE_BINDINGS.json"),lineage=js("NATIVE_ATTEMPT_LINEAGE.json"),failure=js("saved_failure");
  ck("authority","fixed_reviewed_core",I.core==="6268906b87101f310c42e3c0a05b3d94b17aea33"&&contract.reviewed_commit===I.core&&contract.source_snapshot===I.core);
  ck("authority","exact_final",I.final==="e1a3319a3fbf9fd16c32b54d72669e9984a63404"&&I.binding==="64fbe1cf473c507283c6e84aae869e303a9f9f50");
  ck("authority","genuine_baseline_status",basePeer.schema===contract.required_schema&&basePeer.status===contract.required_status&&basePeer.reviewed_commit===I.baseline_core&&basePeer.checks_failed===0&&eq(basePeer.blockers,[]));
  ck("authority","genuine_baseline_identity",pinok(txt("baseline_peer"),baseBindings.genuine_control_baseline)&&I.files.baseline_peer.commit===baseBindings.genuine_control_baseline.commit&&I.files.baseline_peer.path===baseBindings.genuine_control_baseline.path);
  ck("authority","baseline_controller_origin",I.files.baseline_controller.commit===I.baseline_core&&pinok(txt("baseline_controller"),basePeer.controller));
  ck("authority","baseline_workflow_origin",I.files.baseline_workflow.commit===I.baseline_core&&pinok(txt("baseline_workflow"),basePeer.workflow));
  ck("authority","core_tree",I.metadata.core_commit.sha===I.core&&I.metadata.core_commit.tree.sha==="5a274261c33ac227d0d882489e7fbaf30d3b834f");
  for(const [r,k] of Object.entries(roles)){
    ck("eight_roles",r,pinok(txt(k),contract.roles[r])&&contract.roles[r].path===I.prefix+"/"+k&&I.files[k].commit===I.core);
    if(!["controller","project_closure","workflow"].includes(r))ck("protected_original_controls",r,eq(contract.roles[r],basePeer[r]));
  }
  ck("eight_roles","exact_roles",eq(Object.keys(contract.roles).sort(),Object.keys(roles).sort()));
  ck("exact_delta","fourteen_and_three",delta.controller.substitutions.length===14&&delta.workflow.substitutions.length===3&&delta.baseline_core===I.baseline_core&&delta.baseline_final===I.baseline_final);
  ck("exact_delta","controller_pins",pinok(txt("baseline_controller"),delta.controller.before)&&pinok(txt(roles.controller),delta.controller.after));
  ck("exact_delta","whole_controller_forward",patch(txt("baseline_controller"),delta.controller.substitutions)===txt(roles.controller));
  ck("exact_delta","whole_controller_inverse",patch(txt(roles.controller),delta.controller.substitutions,true)===txt("baseline_controller"));
  ck("exact_delta","workflow_whole_forward",patch(txt("baseline_workflow"),delta.workflow.substitutions)===txt(roles.workflow)&&pinok(txt("baseline_workflow"),delta.workflow.before)&&pinok(txt(roles.workflow),delta.workflow.after));
  ck("exact_delta","workflow_whole_inverse",patch(txt(roles.workflow),delta.workflow.substitutions,true)===txt("baseline_workflow"));
  const regs=pythonRegions(txt(roles.controller)),oldregs=pythonRegions(txt("baseline_controller")),fb=js("FUNCTION_BINDINGS.json");
  ck("whole_regions","cardinality",regs.length===35&&oldregs.length===35&&fb.regions.length===35&&fb.non_nested_callables===32&&fb.exact_nested_closures===2&&fb.unchanged_non_nested_callables===27);
  for(let i=0;i<regs.length;i++){
    const a=regs[i],b=oldregs[i],p=fb.regions[i];
    const changed=a.body!==b.body,allowed=["load_scope","bind_control_review","preflight","NativeGate","NativeGate.execute","collect"];
    const localSubs=delta.controller.substitutions.filter(x=>occur(b.body,x.before)===1);
    ck("whole_regions",a.name,a.name===b.name&&a.kind===b.kind&&a.body===patch(b.body,localSubs)&&(!changed||allowed.includes(a.name)));
    ck("region_pin",a.name,p.name===a.name&&p.kind===a.kind&&pinok(b.body,p.before)&&pinok(a.body,p.after)&&p.byte_identical===!changed);
  }
  const body=txt(roles.controller),region=n=>regs.find(x=>x.name===n).body;
  const constant=n=>{const r=new RegExp("^"+n+"=(\\[[\\s\\S]*?\\n\\]|\\{[\\s\\S]*?\\n\\}|\"[^\"\\n]*\")","m").exec(body);if(!r)throw Error("Missing constant "+n);return JSON.parse(r[1]);};
  const expectedModules=constant("EXPECTED_MODULES"),expectedEndpoints=constant("EXPECTED_ENDPOINTS"),expectedOld=constant("EXPECTED_OLD_MODULES"),inputPins=constant("INPUT_PINS");
  const shortOrder=["ElevenFourteenTenIncomingObstruction","FifteenTwoSevenAffineIncomingProfile","TwoFourSevenAffineIncomingProfile","ThreeFourFourIncomingObstruction","TenTwelveElevenNineIncomingProfile","FourElevenThirteenAffineIncomingProfile"];
  const expectedOrder=shortOrder.map(x=>"P196.Actual196NongrowthAdjacency."+x);
  ck("selection","exact_order",eq(expectedModules,expectedOrder)&&eq(scope.targets.map(x=>x.module),expectedOrder));
  ck("selection","complete_endpoint_order",eq(expectedEndpoints,scope.targets.flatMap(x=>x.endpoints))&&expectedEndpoints.length===11&&new Set(expectedEndpoints).size===11);
  ck("selection","descriptor",H.pin(canon(scope.targets)).sha256===contract.target_descriptor_sha256&&constant("TARGET_DESCRIPTOR_SHA")===contract.target_descriptor_sha256);
  ck("selection","fixed_counts",[scope,finalScope,contract,js("PROJECT_CLOSURE.json")].every(x=>x.new_module_count===6&&x.new_endpoint_count===11&&x.new_native_stages===18&&x.old_module_count===5));
  for(const [k,p] of Object.entries(inputPins))ck("input_pins",k,H.pin(txt(k)).bytes===p.bytes&&H.pin(txt(k)).sha256===p.sha256);
  ck("inactive","core_unfrozen",scope.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
  ck("inactive","final_unfrozen",finalScope.status==="UNFROZEN"&&finalScope.source_commit===I.core&&["activation_base","root_control_review","independent_control_review"].every(k=>finalScope[k]===null));
  ck("inactive","no_active_native_workflow",!I.metadata.workflow_directory.some(x=>x.name==="research-serotine95-affine-nine-consumers.yml"));
  ck("inactive","five_freeze_fields",/FREEZE_FIELDS=\{"status","source_commit","activation_base","root_control_review","independent_control_review"\}/.test(body));
  ck("runtime","fixed_caps",/CAP=8\*1024\*\*3/.test(body)&&/BUDGET=1200/.test(body));
  ck("runtime","single_cpu_threads",region("native_limits").includes("len(os.sched_getaffinity(0))==1")&&region("native_limits").includes('os.environ.get("LEAN_NUM_THREADS")=="1"')&&region("native_limits").includes('os.environ.get("KERNEL_REPLAY_JOBS")=="1"'));
  ck("runtime","strict_compiler",["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"].every(s=>body.includes(s)));
  ck("runtime","sequential_three_stages",/compiled=self\.stage\(index,"compile",target\)[\s\S]*self\.stage\(index,"replay",target\)[\s\S]*audited=self\.stage\(index,"audit",target\)/.test(region("NativeGate.execute")));
  ck("runtime","exact_receipt_counts",['len(self.receipts)==18 and len(self.accepted)==6','"endpoint_count":11,"explicit_imported_types":11','"strict_compilations":6,"official_same_object_replays":6,"native_processes":18','"old_source_object_files_unchanged":10,"old_module_builds":0,"old_module_replays":0'].every(s=>region("NativeGate.execute").includes(s)));
  ck("runtime","same_object_and_axiom_guards_inherited",["NativeGate.stage","NativeGate.require_integrity","observed_axioms","restore_original_imports","prepare"].every(n=>region(n)===oldregs.find(x=>x.name===n).body));
  const inv=js("FULL_TYPE_INVENTORY.json"),api=js("SOURCE_API_BINDINGS.json");
  ck("source_reviews","inventory_counts",inv.new_module_count===6&&inv.new_endpoint_count===11&&inv.modules.length===6&&api.targets.length===6);
  const fullPublic={},fullExpanded={};
  for(let i=0;i<scope.targets.length;i++){
    const t=scope.targets[i],short=t.module.split(".").pop(),src=txt(short+":source"),audit=txt(short+":audit"),review=js(short+":review"),it=inv.modules[i],at=api.targets[i];
    ck("target_binding",short+":source",pinok(src,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&I.files[short+":source"].path===t.source_path);
    ck("target_binding",short+":audit",pinok(audit,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob})&&I.files[short+":audit"].path===t.audit_path);
    ck("target_binding",short+":peer_pin",pinok(txt(short+":review"),t.original_source_review)&&eq(t.original_source_review,at.genuine_source_review));
    ck("source_reviews",short+":standard_status",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&eq(review.blockers,[])&&review.native_acceptance===false&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
    ck("source_reviews",short+":exact_scope",review.reviewed_commit===t.source_origin_commit&&review.module===t.module&&eq(review.endpoints,t.endpoints)&&eq(it.endpoints,t.endpoints)&&it.module===t.module&&at.module===t.module);
    for(const r of ["source","audit"]){
      const p=review[r];
      ck("source_reviews",short+":"+r+"_origin",p.commit===t[r+"_origin_commit"]&&p.path===t[r+"_origin_path"]&&p.bytes===t[r+"_bytes"]&&p.sha256===t[r+"_sha256"]&&p.git_blob_sha1===t[r+"_git_blob"]&&eq(at[r],{commit:p.commit,path:p.path,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1}));
    }
    const imports=Array.from(src.matchAll(/^import (.+)$/gm),m=>m[1].trim()),aimports=Array.from(audit.matchAll(/^import (.+)$/gm),m=>m[1].trim());
    ck("source_parser",short+":imports",eq(imports,t.imports)&&eq(aimports,[t.module]));
    const commands=Array.from(src.matchAll(/^#print axioms (.+)$/gm)),ac=Array.from(audit.matchAll(/^#print axioms (.+)$/gm),m=>m[1]);
    const ns=src.indexOf("namespace "+t.module+"\n"),end=src.lastIndexOf("end "+t.module);
    ck("source_parser",short+":namespace_prints",eq(Array.from(src.matchAll(/^namespace (.+)$/gm),m=>m[1]),[t.module])&&eq(Array.from(src.matchAll(/^end (.+)$/gm),m=>m[1]),[t.module])&&commands.every(m=>ns<m.index&&m.index<end));
    const resolved=commands.map(m=>m[1].includes(".")?m[1]:t.module+"."+m[1]);
    ck("source_parser",short+":ordered_axiom_coverage",eq(commands.map(m=>m[1]),t.source_axiom_commands)&&eq(resolved,t.endpoints)&&eq(ac,t.endpoints)&&t.explicit_imported_types===t.endpoints.length);
    const pub={},rawPub={},exp={},rawExp={};
    for(const m of src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const name=t.module+"."+m[1],start=m.index+m[0].length;rawPub[name]=src.slice(start,src.indexOf(":=",start));pub[name]=rawPub[name].trim();}
    const examples=Array.from(audit.matchAll(/^example\b/gm));
    ck("source_parser",short+":complete_examples",examples.length===t.endpoints.length&&eq(Object.keys(pub),t.endpoints));
    examples.forEach((m,j)=>{const start=m.index+m[0].length;rawExp[t.endpoints[j]]=audit.slice(start,audit.indexOf(":=",start));exp[t.endpoints[j]]=rawExp[t.endpoints[j]].trim();});
    ck("source_parser",short+":full_maps",eq(pub,review.full_public_types)&&eq(exp,review.full_expanded_types)&&eq(pub,exp)&&eq(pub,it.full_public_types)&&eq(exp,it.full_expanded_types));
    ck("source_parser",short+":raw_inventory",eq(rawPub,it.raw_public_types)&&eq(rawExp,it.raw_expanded_types));
    for(const e of t.endpoints){typeBindings.push({endpoint:e,bytes:H.pin(pub[e]).bytes,sha256:H.pin(pub[e]).sha256,raw_public:H.pin(rawPub[e]),raw_expanded:H.pin(rawExp[e]),raw_equal:rawPub[e]===rawExp[e],trimmed_equal:pub[e]===exp[e]});fullPublic[e]=pub[e];fullExpanded[e]=exp[e];}
    const genuine=I.files["origin-review:"+t.module];
    ck("genuine_upstream_reports",short,txt(short+":review")===genuine.content&&genuine.commit===t.original_source_review.commit&&genuine.path===t.original_source_review.path&&pinok(genuine.content,t.original_source_review));
    ck("new_target_partition",short,!failure.partition.accepted.includes(t.module));
  }
  const p=js("PROJECT_CLOSURE.json"),bp=js("before_metadata:PROJECT_CLOSURE.json");
  ck("dependency_topology","old_five_exact",eq(p.old_modules,bp.old_modules)&&eq(p.old_modules.map(x=>x.module),expectedOld)&&expectedOld.length===5);
  ck("dependency_topology","project_order",eq(p.project_order,expectedOld.concat(expectedModules))&&eq(p.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
  const seen=new Set();for(const n of p.old_modules.concat(p.new_modules)){const deps=n.imports.filter(x=>x.startsWith("P196."));ck("dependency_topology",n.module,eq(p.project_edges[n.module],deps)&&deps.every(x=>seen.has(x)));seen.add(n.module);}
  ck("dependency_topology","old_import_only",p.native_reexecution_of_old===0&&p.old_modules.every(x=>x.new_native_calls===0)&&eq(p.unselected_dependencies,[])&&["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0));
  const currdir=I.metadata.current_directory,bd=I.metadata.baseline_directory;
  const entry=(arr,n)=>arr.find(x=>x.name===n);
  ck("original_custody","same_original_member_tree",entry(currdir,"original-members")?.sha==="7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4"&&entry(currdir,"original-members")?.sha===entry(bd,"original-members")?.sha);
  const oldZip=bd.filter(x=>x.sha==="1f70556031ef5f7113c9a85e8c8b6829f9af1c4f");
  ck("original_custody","same_original_archive_metadata",oldZip.length===1&&currdir.some(x=>x.name===oldZip[0].name&&x.sha===oldZip[0].sha&&x.size===5577941));
  ck("original_custody","eighty_pinned_grafts",js("ORIGINAL_GIT_BINDINGS.json").grafts.length===80&&js("ORIGINAL_GIT_BINDINGS.json").original_payload_downloads===0);
  ck("original_custody","additional_import_only",js("ADDITIONAL_ORIGINAL_IMPORTS.json").new_original_acquisitions===0&&js("ADDITIONAL_ORIGINAL_IMPORTS.json").new_intake_invocations===0&&js("ADDITIONAL_ORIGINAL_IMPORTS.json").new_proof_commands===0);
  ck("saved_partial_lineage","exact_authority",pinok(txt("saved_failure"),baseBindings.latest_original_result)&&I.files.saved_failure.commit==="eea1a0467886834dac78506cb7c320afca3bbe0f"&&txt("baseline-original-eleven-partial.json")===txt("saved_failure"));
  ck("saved_partial_lineage","actual_identity",failure.identity.run_id===51961438920&&failure.identity.job_id===160655405263&&failure.identity.run_attempt===1&&failure.identity.head==="4df62814ad327a5ac9cbd5839b0b340d4d49ed96");
  ck("saved_partial_lineage","accepted_eleven_zero_one_only",failure.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&failure.accepted_module_count===2&&failure.accepted_endpoint_count===4&&eq(failure.partition.accepted,["P196.Actual196NongrowthAdjacency.ElevenFourteenZeroIncomingObstruction","P196.Actual196NongrowthAdjacency.ElevenFourteenOneIncomingObstruction"]));
  ck("saved_partial_lineage","failed_fifteen_three_four_unattempted",eq(failure.partition.failed,["P196.Actual196NongrowthAdjacency.FifteenTwoSevenAffineIncomingProfile"])&&eq(failure.partition.unattempted,["P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction"]));
  const failed=failure.stages.find(x=>x.name==="03-compile");
  ck("saved_partial_lineage","failed_compile_no_object",failure.stages.length===7&&failed.returncode===1&&failed.object_hashes_after[failed.module]===null);
  ck("saved_partial_lineage","exact_documentary_partition",eq(lineage.prior.partition,failure.partition)&&eq(lineage.prior.identity,failure.identity)&&lineage.prior.checks_passed===268&&lineage.prior.checks_failed===0);
  ck("saved_partial_lineage","accepted_targets_excluded",lineage.successor.known_accepted_targets_excluded.every(x=>!expectedModules.includes(x))&&failure.partition.accepted.every(x=>!expectedModules.includes(x)));
  ck("saved_partial_lineage","previous_pending_selected",eq(lineage.successor.prior_incomplete_targets_selected,failure.partition.failed.concat(failure.partition.unattempted))&&lineage.successor.prior_incomplete_targets_selected.every(x=>expectedModules.includes(x))&&eq(lineage.successor.prior_incomplete_targets_not_selected,[]));
  ck("saved_partial_lineage","no_reexecution",lineage.successor.accepted_native_reexecutions===0&&lineage.successor.new_native_actions===0&&lineage.successor.original_endpoint_requests===0);
  ck("actual_tree_delta","parent_and_core",I.metadata.core_commit.parents[0].sha===baseBindings.base_commit&&baseBindings.base_commit==="eea1a0467886834dac78506cb7c320afca3bbe0f");
  ck("actual_tree_delta","gate_only_no_old_byte_change",I.metadata.parent_to_core.files.length===33&&I.metadata.parent_to_core.files.every(x=>x.filename.startsWith(I.prefix+"/")&&!x.filename.includes("/original-members/")&&!x.filename.endsWith(".zip")&&!x.filename.endsWith(".olean")&&!x.filename.includes(".github/workflows/")));
  ck("actual_tree_delta","authentic_copied_baseline",txt("remaining-six-baseline/COMBINED_CONTROL_REVIEW.json")===txt("baseline_peer")&&txt("remaining-six-baseline/prepare_affine_nine_consumers_gate.py")===txt("baseline_controller")&&txt("remaining-six-baseline/research-serotine95-affine-nine-consumers.yml.txt")===txt("baseline_workflow"));
  const md=js("METADATA_DELTA.json");
  ck("metadata_frames","five_complete_frames",md.frames.length===5&&md.baseline_metadata_commit==="eea1a0467886834dac78506cb7c320afca3bbe0f");
  for(const f of md.frames){ck("metadata_frames",f.path+":forward_inverse",f.before===txt("before_metadata:"+f.path)&&f.after===txt(f.path)&&pinok(f.before,f.before_pin)&&pinok(f.after,f.after_pin));}
  const fd=js("final:FINAL_BINDING_DELTA.json");
  ck("final_binding","four_frames_fifteen_leaves",fd.core_commit===I.core&&fd.frames.length===4&&fd.changed_json_leaves===15&&fd.executable_source_audit_changes===0);
  let actualLeaves=0;
  for(const f of fd.frames){
    ck("final_binding",f.path+":complete_raw_frames",f.before===txt(f.path)&&f.after===txt("final:"+f.path)&&pinok(f.before,f.before_pin)&&pinok(f.after,f.after_pin));
    const diffs=leafdiff(JSON.parse(f.before),JSON.parse(f.after));actualLeaves+=diffs.length;
    ck("final_binding",f.path+":declared_leaves",eq(diffs.sort((a,b)=>a.path.localeCompare(b.path)),f.leaf_patches.map(p=>({...p,path:p.path.length?"/"+p.path.map(k=>k.split("~").join("~0").split("/").join("~1")).join("/"):""})).sort((a,b)=>a.path.localeCompare(b.path))));
  }
  ck("final_binding","actual_fifteen_leaves",actualLeaves===15);
  const cb=I.metadata.core_to_binding,bf=I.metadata.binding_to_final;
  const expectedDocs=["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PREPARATION_MANIFEST.json","READINESS.json","scope.json"].map(x=>I.prefix+"/"+x).sort();
  ck("final_binding","actual_six_documentary_modifications",cb.base_commit.sha===I.core&&cb.commits.length===1&&cb.commits[0].sha===I.binding&&eq(cb.files.map(x=>x.filename).sort(),expectedDocs)&&cb.files.every(x=>x.status==="modified"));
  ck("final_binding","receipt_only_final",bf.base_commit.sha===I.binding&&bf.commits.length===1&&bf.commits[0].sha===I.final&&bf.files.length===1&&bf.files[0].filename===I.prefix+"/PUBLICATION_READBACK.json"&&bf.files[0].status==="modified");
  const stripped=x=>Object.fromEntries(Object.entries(x).filter(([k])=>!["status","source_commit","activation_base","root_control_review","independent_control_review"].includes(k)));
  ck("final_binding","outside_five_freeze_fields_exact",eq(stripped(scope),stripped(finalScope)));
  ck("final_binding","strict_contract_current",contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&eq(contract.blockers,[]));
  const groupCounts={};for(const c of checks){groupCounts[c.group]??={passed:0,failed:0};groupCounts[c.group][c.pass?"passed":"failed"]++;}
  return{schema:"p196-r126-remaining-six-executed-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,groups:groupCounts,checks,complete_type_bindings:typeBindings,full_public_types:fullPublic,full_expanded_types:fullExpanded,operations:{native:0,original_endpoints:0,binary_bodies:0,proof_replays:0,ref_mutations:0}};
}
