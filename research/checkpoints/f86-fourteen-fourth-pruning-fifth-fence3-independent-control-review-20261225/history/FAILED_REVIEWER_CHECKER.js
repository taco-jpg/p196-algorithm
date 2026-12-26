function verifyFence3Independent(files,E,H){
 const checks=[],failed=[],ids=new Set(),cache={};
 const ck=(id,v)=>{if(ids.has(id))throw Error(id);ids.add(id);checks.push({id,passed:!!v});if(!v)failed.push(id);};
 const eq=(a,b)=>H.canon(a)===H.canon(b),J=p=>JSON.parse(files[p]),old=p=>"history/fence2_reviewed/"+p;
 const P=p=>cache[p]||(cache[p]=(()=>{const r=H.fingerprint(files[p]);return{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1};})());
 const clone=x=>JSON.parse(JSON.stringify(x)),text=x=>JSON.stringify(x,null,2)+"\n";
 const claim={taskId:"p196-r64-fourteen-fourth-pruning-fifth-native-51-3-3",agentNumber:64,owner:"bowen",fence:3,expiresAt:1798320124690,status:"active",resultEventId:null,updatedAt:1798319224690};
 const pairs=[['claim["fence"] == 2','claim["fence"] == 3'],['pins["native_task_fence"] == 2','pins["native_task_fence"] == 3']];
 const forward=s=>pairs.reduce((s,[a,b])=>s.replace(a,b),s),inverse=s=>pairs.reduce((s,[a,b])=>s.replace(b,a),s);
 const modifications=["ACTUAL_NATIVE_CLAIM.json","AUTHOR_BASELINE_BINDINGS.json","AUTHOR_DATA_CHECKER.js","AUTHOR_DATA_INPUT_RECIPE.json","BODY_BINDINGS.json","BUILD_INPUT_LOCATORS.json","CHANGE_INVENTORY.json","CONFIG_DELTA.json","CONTROLLER_DELTA.json","CONTROL_REVIEW_REQUIREMENTS.json","DATA_REPRODUCTION.md","PIN_EXPORT_DATA_MODEL.json","PREFLIGHT_ADAPTER.py.txt","READINESS.json","SOURCE_MANIFEST.json","gate_pins.json","run_gate.py"].sort();
 try{
 const A=J("FENCE3_AUTHORITY_AMENDMENT.json"),p=J("gate_pins.json"),op=J(old("gate_pins.json")),req=J("CONTROL_REVIEW_REQUIREMENTS.json");
 const complete=(name,oldView)=>J(name).rows.concat(["BODY_BINDINGS.json","SOURCE_MANIFEST.json","gate_pins.json"].map(path=>({path,mode:"100644",...P(oldView?old(path):path)})));
 const rows=complete("BODY_BINDINGS.json",false),before=complete(old("BODY_BINDINGS.json"),true);
 const C=Object.fromEntries(rows.map(r=>[r.path,r])),B=Object.fromEntries(before.map(r=>[r.path,r])),G=Object.fromEntries(E.actual_rows.map(r=>[r.path,r]));
 ck("candidate",E.candidate.commit==="f487785ca322247a5619571dd81078dc2d433a60"&&E.raw.sha===E.candidate.commit&&E.raw.tree.sha==="f4f39812a809460168af1350dc96f5bee1a054d9");
 ck("sole_genuine_readback_parent",E.raw.parents.length===1&&E.raw.parents[0].sha==="0dc901bbc3e85e8d01856fe4c41c8acd3c8ea341");
 ck("current_tree",E.packet.truncated===false&&E.packet.sha==="c95691f1a2fef6ce550c3151e210b06108e3a0fc"&&H.buildGitTree(rows,H).sha===E.packet.sha);
 ck("old_tree",H.buildGitTree(before,H).sha==="e4b44b64c0c1923f293f27ebd8eb4fa1c156de8d");
 ck("counts",rows.length===2392&&Object.keys(C).length===2392&&E.actual_rows.length===2392&&before.length===2364&&Object.keys(B).length===2364);
 for(const r of rows){ck("git:"+r.path,eq({path:r.path,mode:r.mode,type:"blob",bytes:r.bytes,git_blob_sha1:r.git_blob_sha1},G[r.path]));if(r.path!=="gate_pins.json")ck("sha_pin:"+r.path,/^[0-9a-f]{64}$/.test(r.sha256)&&p.files[r.path]===r.sha256);}
 const changed=before.filter(r=>!eq(r,C[r.path])).map(r=>r.path).sort(),added=rows.filter(r=>!B[r.path]).map(r=>r.path).sort();
 ck("exact17_modifications",eq(changed,modifications)&&eq(A.modified_paths,modifications));
 ck("exact28_additions_no_deletion",added.length===28&&before.every(r=>C[r.path]));
 for(const r of before){if(modifications.includes(r.path)){ck("whole_original:"+r.path,eq(P(old(r.path)),{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1}));ck("archived_row:"+r.path,eq(C[old(r.path)],{...r,path:old(r.path)}));}else ck("old_unchanged:"+r.path,eq(r,C[r.path]));}
 const reversed=rows.filter(r=>B[r.path]).map(r=>modifications.includes(r.path)?{...C[old(r.path)],path:r.path}:r);
 ck("complete_inverse",reversed.length===2364&&H.buildGitTree(reversed,H).sha==="e4b44b64c0c1923f293f27ebd8eb4fa1c156de8d");
 ck("actual45_path_delta",E.normal.files.length===45&&eq(E.normal.files.map(r=>r.filename.slice(E.candidate.root.length+1)).sort(),modifications.concat(added).sort()));
 ck("actual_statuses",E.normal.files.every(r=>r.filename.startsWith(E.candidate.root+"/")&&r.status===(B[r.filename.slice(E.candidate.root.length+1)]?"modified":"added")));
 for(const a of E.ancestors){const proj=t=>t.tree.filter(r=>r.path!==a.selected).map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((x,y)=>x.path<y.path?-1:x.path>y.path?1:0);ck("ancestor_before:"+a.level,!a.before.truncated&&H.hashEntries(a.before.tree,H)===a.before.sha);ck("ancestor_after:"+a.level,!a.after.truncated&&H.hashEntries(a.after.tree,H)===a.after.sha);ck("outside:"+a.level,eq(proj(a.before),proj(a.after)));}ck("all_three_ancestors",E.ancestors.length===3);

 ck("claim_exact",eq(J("ACTUAL_NATIVE_CLAIM.json"),{task:claim})&&eq(A.claim,claim)&&eq(req.current_claim,claim));
 ck("claim_interval",claim.expiresAt-claim.updatedAt===900000);
 const oldClaim=J(old("ACTUAL_NATIVE_CLAIM.json")).task;ck("old_claim_preserved",oldClaim.fence===2&&oldClaim.updatedAt===1798316961220&&oldClaim.taskId===claim.taskId&&oldClaim.owner===claim.owner&&oldClaim.agentNumber===claim.agentNumber);
 ck("inactive_scope",p.enabled===false&&p.native_task_fence===3&&eq(p.new_scope,{accepted_inputs:51,new_modules:3,new_endpoints:3,native_stages:9}));
 const np=clone(p),bp=clone(op);delete np.files;delete bp.files;bp.native_task_fence=3;ck("only_nonfile_pin_fence",eq(np,bp));
 for(const path of ["run_gate.py","PREFLIGHT_ADAPTER.py.txt"]){for(const [a,b] of pairs){ck("literal_old:"+path+":"+a,files[old(path)].split(a).length===2);ck("literal_new:"+path+":"+b,files[path].split(b).length===2);}ck("executable_forward:"+path,forward(files[old(path)])===files[path]);ck("executable_inverse:"+path,inverse(files[path])===files[old(path)]);}
 const authorPairs=[["claim.fence===2","claim.fence===3"],["pins.native_task_fence===2","pins.native_task_fence===3"],...pairs];let ach=files[old("AUTHOR_DATA_CHECKER.js")];for(const [a,b] of authorPairs){ck("author_selector:"+a,ach.split(a).length===2);ach=ach.replace(a,b);}ck("author_four_selectors_only",ach===files["AUTHOR_DATA_CHECKER.js"]);
 for(const path of ["AUTHOR_BASELINE_BINDINGS.json","BUILD_INPUT_LOCATORS.json"]){const x=clone(J(old(path)));x.config.task_fence=3;x.claim={task:claim};ck("exact_metadata:"+path,text(x)===files[path]);}
 const cd=clone(J(old("CONTROLLER_DELTA.json")));cd.after=P("run_gate.py");for(const g of cd.groups)g.after=forward(g.after);ck("controller_delta_eight_exact",cd.groups.length===8&&text(cd)===files["CONTROLLER_DELTA.json"]);
 const co=clone(J(old("CONFIG_DELTA.json")));for(const g of co.groups)if(g.key==="native_task_fence")g.after=3;ck("config_delta_sixteen_exact",co.groups.length===16&&text(co)===files["CONFIG_DELTA.json"]);
 const rr=clone(J(old("CONTROL_REVIEW_REQUIREMENTS.json")));rr.current_file_count=2392;rr.pin_count=2391;rr.immutable_approval_count=2390;rr.current_claim=claim;rr.approved_code_sha256=Object.fromEntries(rr.code_files.map(x=>[x,p.files[x]]));ck("requirements_exact",text(rr)===files["CONTROL_REVIEW_REQUIREMENTS.json"]);
 const rd=clone(J(old("READINESS.json")));rd.claim={task:claim};ck("readiness_exact",text(rd)===files["READINESS.json"]);
 const ci=clone(J(old("CHANGE_INVENTORY.json")));ci.files=2392;ci.actual_fence=3;ci.current_authority_amendment="FENCE3_AUTHORITY_AMENDMENT.json";ck("inventory_exact",text(ci)===files["CHANGE_INVENTORY.json"]);
 const pe=clone(J(old("PIN_EXPORT_DATA_MODEL.json")));pe.all_pin_rows_checked=2391;pe.present_pin_rows=2387;ck("export_model_exact",text(pe)===files["PIN_EXPORT_DATA_MODEL.json"]&&pe.omitted_pin_rows===4&&pe.omitted_paths.length===4&&pe.actual_archive_parsed===false);
 const ar=clone(J(old("AUTHOR_DATA_INPUT_RECIPE.json")));ar.current_files=["gate_pins.json",...Array.from(new Set(ar.current_files.filter(x=>x!=="gate_pins.json").concat(added))).sort()];ar.current_text_count=179;ar.immutable_body_count=2392;ar.report=null;ar.historical_report="AUTHOR_DATA_CHECKS.json";ar.current_bounded_recipe="FENCE3_DATA_INPUT_RECIPE.json";ar.current_full_report_not_claimed=true;ck("optional_full_recipe_exact",ar.current_files.length===179&&text(ar)===files["AUTHOR_DATA_INPUT_RECIPE.json"]);
 ck("bodymap_alias",files["BODY_BINDINGS.json"]===files["SOURCE_MANIFEST.json"]);
 ck("pins_count",Object.keys(p.files).length===2391&&!Object.hasOwn(p.files,"gate_pins.json"));
 ck("immutable_approval_count",Object.keys(p.files).filter(x=>x!=="INDEPENDENT_CONTROL_REVIEW.json").length===2390);
 const prev=J("prior/fence2_full_control_review/INDEPENDENT_CONTROL_REVIEW.json");
 ck("genuine_prior_whole_report",P("prior/fence2_full_control_review/INDEPENDENT_CONTROL_REVIEW.json").sha256==="1c5cce7c1220f6e289a76cd268905109ffcc2da17046b734da73363d20c479b2"&&P("prior/fence2_full_control_review/INDEPENDENT_CONTROL_REVIEW.json").bytes===475063&&prev.candidate.commit==="7649e7468c3899cb787968d7bfd46286de097e38"&&prev.status===req.required_status);
 ck("genuine_prior_readback",P("prior/fence2_full_control_review/SOURCE_READBACK.json").bytes===24665&&P("prior/fence2_full_control_review/SOURCE_READBACK.json").sha256==="750eb795d4af738484ef643a8e07cc5a9270278a3f141a312b7004c06c21c661");
 ck("old_approval_exactmap",eq(prev.approved_immutable_input_sha256,Object.fromEntries(Object.entries(op.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 ck("current_review_pending",J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW"&&J("INDEPENDENT_CONTROL_REVIEW.json").native_acceptance===null);
 const codes=["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original50/run_gate.py"];ck("five_code_fields",eq(req.code_files,codes)&&eq(req.approved_code_sha256,Object.fromEntries(codes.map(x=>[x,p.files[x]]))));
 for(const path of codes.filter(x=>x!=="run_gate.py"))ck("unchanged_code:"+path,p.files[path]===op.files[path]&&eq(C[path],B[path]));
 ck("workflow_exact",P("WORKFLOW.yml").bytes===19039&&P("WORKFLOW.yml").sha256==="bb10acb0810c1925679a75aef4c5a716282b76ca916cbcd19c35849f6e62128e"&&eq(C["WORKFLOW.yml"],B["WORKFLOW.yml"]));
 const nat=J("NATIVE_BODY_BINDING.json"),slice=s=>s.slice(s.indexOf(nat.begin_marker),s.indexOf(nat.end_marker));
 const ns=H.fingerprint(slice(files["run_gate.py"]));ck("native_exact",ns.bytes===3921&&ns.sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"&&slice(files["run_gate.py"])===slice(files[old("run_gate.py")]));
 const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};ck("limits_exact",eq(req.limits,limits)&&eq(p.limits,limits)&&eq(nat.limits,limits));
 ck("runtime_exact",eq(p.runtime,op.runtime)&&eq(p.runtime,nat.runtime)&&p.runtime.actual_runtime_entry_count===5151);
 for(const pref of ["source_current/","selected_custody/","original50/"]){const rs=before.filter(r=>r.path.startsWith(pref));ck("preserved_region:"+pref,rs.length>0&&rs.every(r=>eq(C[r.path],r)));}
 ck("three_sources_exact",eq(p.targets,op.targets)&&p.targets.length===3&&eq(p.source_authorities,op.source_authorities));
 ck("three_genuine_source_reviews",eq(req.current_source_reviews,["dd0ee8a5f0887e848955cedbdd7a969816df2a1f","956e92af31cd297cfb0ce98cd2ec0026141a02a0","84faa131db999f5033f6bf4b3d50eb908213077a"]));
 ck("accepted51_admission",p.accepted51_root_acceptance_commit==="d2bba2f512ddcb61104cb56683a7eb53519301fb"&&req.accepted_input_admission===p.accepted51_root_acceptance_commit);
 ck("closure_exact",eq(req.graph,{nodes:54,accepted_inputs:51,new_modules:3,project_edges:90,standard_edges:5}));
 ck("telescope_exact",eq(req.expected_original_telescope,{binders:17,premises:14,conclusion_implications:5})&&req.full_source_and_literal_audit_types_required===true);

 const fin=J("FINALIZATION_CONTRACT.json");ck("finalization_exact",eq(C["FINALIZATION_CONTRACT.json"],B["FINALIZATION_CONTRACT.json"])&&eq(fin.allowed_packet_changes,["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"])&&eq(fin.review_descriptor_exact_keys,["file","sha256"])&&fin.source_controller_helpers_limits_runtime_changes===false&&fin.root_only_dispatch_and_intake===true);
 ck("descriptor_exact",eq(Object.keys(p.control_review).sort(),["file","sha256"])&&p.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&p.control_review.sha256===p.files["INDEPENDENT_CONTROL_REVIEW.json"]);
 ck("review_scope_exact",req.required_status==="PASS_FOURTEEN_FOURTH_PRUNING_FIFTH51_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(req.scope,p.new_scope));
 ck("unused_route_final_live_gate",A.live_lease_verification==="Root alone before activation"&&A.unlaunched_prior_finalization.commit==="add9f7cc7a463ca0c0e3c9ffd595368624d68dfb"&&A.unlaunched_prior_finalization.branch_created===false&&A.unlaunched_prior_finalization.native_attempts===0&&A.active_workflow_adopted===false);
 ck("abandoned_finalization_data_preserved",Object.hasOwn(files,"history/fence2_reviewed_authority/add9f7cc7a463ca0c0e3c9ffd595368624d68dfb.json"));
 ck("historical_report_exact",eq(C["AUTHOR_DATA_CHECKS.json"],B["AUTHOR_DATA_CHECKS.json"])&&P("AUTHOR_DATA_CHECKS.json").bytes===2301427&&P("AUTHOR_DATA_CHECKS.json").sha256==="a30cc1c69fcacc8094aa6af5aae1c1abadd4b5303ec3590fdce82113165c4e18");
 ck("bounded_report_reproduced",E.author_reproduction.checks===2469&&E.author_reproduction.failed.length===0&&E.author_reproduction.exact===true&&eq(E.author_reproduction.saved_report_pin,P("FENCE3_DATA_CHECKS.json")));
 const recipe=J("FENCE3_DATA_INPUT_RECIPE.json");ck("whole_input_recipe",recipe.current_files.length===51&&new Set(recipe.current_files).size===51&&Object.keys(files).length===51);
 for(const path of recipe.current_files)ck("whole_body:"+path,eq(P(path),{bytes:C[path].bytes,sha256:C[path].sha256,git_blob_sha1:C[path].git_blob_sha1}));
 ck("all_delta_paths_whole",modifications.concat(added).every(path=>Object.hasOwn(files,path)));
 const history=J("FENCE3_PREPARATION_HISTORY.json");ck("reset_loss_honest",history.runtime_reset.unsaved_first_attempt_lost===true&&history.runtime_reset.external_mutations_before_reset===0&&history.current_independent_approval==="PENDING");
 ck("no_current_full_report_claim",A.previous_full_report_is_historical===true&&J("AUTHOR_DATA_INPUT_RECIPE.json").current_full_report_not_claimed===true&&files["DATA_REPRODUCTION.md"].includes("no current full-baseline rerun is claimed"));
 ck("no_execution_claim",Object.values(A.actions).every(v=>v===0)&&Object.values(history.actions).every(v=>v===0)&&A.native_acceptance===null);
 }catch(error){ck("checker_exception",false);failed.push(String(error));}
 return {schema:1,status:failed.length?"FAIL":"PASS",candidate:E.candidate,check_count:checks.length,passed:checks.filter(x=>x.passed).length,failed,checks,scope:{accepted_inputs:51,new_modules:3,new_endpoints:3,native_stages:9},counts:{whole_paths:51,distinct_complete_blobs:49,actual_files:2392,modified:17,added:28,pins:2391,immutable:2390},actions:{controller:0,helper:0,Python_AST:0,Lean:0,model:0,original_provider:0,ref:0}};
}

