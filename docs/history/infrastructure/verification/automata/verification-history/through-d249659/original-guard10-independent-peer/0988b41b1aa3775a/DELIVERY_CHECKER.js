function checkGuard10Delivery(q,H){
const checks=[],C=(n,p)=>checks.push({name:n,pass:!!p}),E=H.equal,J=w=>JSON.parse(w.raw);
const API=J(q.author_api),IDX=J(q.author_index),MP=J(q.author_map),AP=J(q.author_append),HD=J(q.author_handoff),IV=J(q.data_inverse),M=J(q.manifest),G=J(q.graph),F=J(q.interface),D=J(q.descriptor);
const get=p=>{const w=q.bag[p.git_blob];if(!w)throw Error("missing text "+p.git_blob);C("input_pin:"+p.git_blob,E(H.textPin(w.raw),p)&&w.readback===true);return w;};
for(const [k,n]of Object.entries({interface:"interface",source_bundle:"source_bundle",complete_public_types:"types",selection:"selection",manifest:"manifest",current_dependency_graph:"graph",complete_authored_controller:"controller",disabled_authority:"authority",authored_workflow:"workflow",complete_helper:"helper",helper_descriptor:"descriptor",activation_template:"template"}))C("api_pin:"+k,E(API[k],q[n].pin));
for(const [k,n]of Object.entries({controller:"controller_inverse",workflow:"workflow_inverse",helper:"helper_inverse",data:"data_inverse",projection_correction:"correction_inverse"}))C("api_inverse:"+k,E(API.whole_inverses[k],q[n].pin));
for(const k of ["controller","authority","workflow"])C("api_root_freeze:"+k,E(API.root_freeze[k],q["frozen_"+k].pin));
C("api_freeze_inverse",E(API.root_freeze.inverse,q.freeze_inverse.pin)&&E(API.root_freeze.join,q.author_freeze_join.pin));
C("api_counts_and_limits",E(API.counts,M.counts)&&E(API.limits,M.limits));
C("api_full_subjects",E(API.subjects,M.build_order));
C("api_full_providers",E(API.complete_provider_dictionary,G.providers));
C("api_exact_probe",E(API.computational_probe,M.computational_probe));
C("api_original_custody",API.original_custody.physical_commit==="1d1bc0f63739d510af5702f4b5882c288fa38675"&&E(API.original_custody.inventory,q.inventory.pin)&&E(API.original_custody.root_review,q.review.pin)&&E(API.original_custody.accepted_four,q.acceptance.pin));
C("api_function_counts",API.function_preservation.old_function_count===31&&API.function_preservation.current_function_count===32&&API.function_preservation.root_freeze_function_changes===0);
C("api_changed_names",E(API.function_preservation.changed_old_functions,["activation_guard","validate_inputs","main"])&&E(API.function_preservation.added,["restore_original_guard9_passes"]));
C("api_retained_names",E(API.function_preservation.literal_old_functions,J(q.controller_inverse).retained_function_checks.map(x=>x.name)));
C("api_no_execution",[API.source_invocations,API.provider_invocations,API.controller_invocations,API.original_endpoint_requests].every(x=>x===0)&&API.activation_owner==="Root");
for(const[k,n]of Object.entries({api:"author_api",map:"author_map",interface:"interface",template:"template",authored_controller:"controller",frozen_controller:"frozen_controller",frozen_authority:"frozen_authority",frozen_workflow:"frozen_workflow",manifest:"manifest",selection:"selection",freeze_join:"author_freeze_join",projection_correction:"correction_inverse"}))C("index_pin:"+k,E(IDX[k],q[n].pin));
C("index_scope",IDX.source_count===4&&IDX.source_audits===21&&IDX.public_types===29&&IDX.restored_objects===31&&IDX.prior_types===275&&IDX.open_findings===0&&IDX.source_and_provider_invocations===0);
for(const[k,n]of Object.entries({index:"author_index",api:"author_api",map:"author_map",freeze_join:"author_freeze_join",activation_template:"template"}))C("handoff_pin:"+k,E(HD[k],q[n].pin));
for(const k of ["controller","authority","workflow"])C("handoff_frozen:"+k,E(HD.stage_files[k],q["frozen_"+k].pin));
for(const k of ["manifest","selection"])C("handoff_current:"+k,E(HD.stage_files[k],q[k].pin));
C("handoff_no_execution",HD.original_endpoint_requests===0&&HD.actual_source_invocations===0&&HD.activation_owner==="Root");
const roleKey={authority:"authority",manifest:"manifest",selection:"selection",bundle:"source_bundle",types:"types",graph:"graph"};
C("six_whole_data_inverses",IV.subjects.length===6);
for(const s of IV.subjects){
 const before=get(s.before),after=get(s.after),b=J(before),a=J(after);
 C("current_data_pin:"+s.role,E(s.after,q[roleKey[s.role]].pin));
 C("before_key_order:"+s.role,E(Object.keys(b),s.before_key_order));C("after_key_order:"+s.role,E(Object.keys(a),s.after_key_order));
 let f=JSON.parse(JSON.stringify(b)),r=JSON.parse(JSON.stringify(a));
 const changed=[];
 for(const k of [...new Set([...Object.keys(b),...Object.keys(a)])])if(Object.hasOwn(b,k)!==Object.hasOwn(a,k)||!E(b[k],a[k]))changed.push(k);
 C("exact_changed_keys:"+s.role,E(changed.slice().sort(),s.changes.map(x=>x.key).sort()));
 for(const op of s.changes){
  C("before_field:"+s.role+":"+op.key,Object.hasOwn(b,op.key)===op.before_present&&(!op.before_present||E(b[op.key],op.before)));
  C("after_field:"+s.role+":"+op.key,Object.hasOwn(a,op.key)===op.after_present&&(!op.after_present||E(a[op.key],op.after)));
  if(op.after_present)f[op.key]=op.after;else delete f[op.key];
  if(op.before_present)r[op.key]=op.before;else delete r[op.key];
 }
 const ordered=(o,keys)=>JSON.stringify(Object.fromEntries(keys.map(k=>[k,o[k]])),null,2)+"\n";
 C("data_whole_forward:"+s.role,ordered(f,s.after_key_order)===after.raw);
 C("data_whole_reverse:"+s.role,ordered(r,s.before_key_order)===before.raw);
 for(const k of s.unchanged_top_fields)C("retained_data_field:"+s.role+":"+k,Object.hasOwn(b,k)&&Object.hasOwn(a,k)&&E(b[k],a[k]));
}
const all=[...MP.entries,...AP.entries],byPath=new Map(all.map(x=>[x.path,x.pin])),pins=new Set(all.map(x=>x.pin.git_blob)),root=F.checkpoint_root;
C("131_main_paths",MP.entries.length===MP.entry_count&&MP.entry_count===131);
C("3_append_paths",AP.entries.length===AP.entry_count&&AP.entry_count===3);
C("134_unique_paths",all.length===134&&byPath.size===134);
C("mapped_byte_sum",MP.total_mapped_bytes===MP.entries.reduce((s,x)=>s+x.pin.bytes,0));
C("no_current_activation",!byPath.has(F.activation_path)&&MP.current_activation_included===false&&AP.includes_current_activation===false);
C("safe_stage_paths",all.every(x=>!x.path.startsWith("/")&&!x.path.split("/").includes("..")&&(x.path.startsWith(root+"/")||x.path===F.workflow_path)));
C("exact_append_base",E(AP.base_map,q.author_map.pin));
C("root_controller_path",E(byPath.get(root+"/CONTROLLER.py"),q.frozen_controller.pin));
C("root_authority_path",E(byPath.get(root+"/AUTHORITY.json"),q.frozen_authority.pin));
C("root_workflow_path",E(byPath.get(F.workflow_path),q.frozen_workflow.pin));
for(const [name,k]of [["CONTROLLER_DISABLED.py","controller"],["AUTHORITY_DISABLED.json","authority"],["WORKFLOW_DISABLED.yml","workflow"]])C("preserved_author_file:"+name,E(byPath.get(root+"/author/"+name),q[k].pin));
for(const [file,k]of [["MANIFEST.json","manifest"],["SELECTION.json","selection"],["API.json","author_api"],["MAP.json","author_map"],["INDEX.json","author_index"],["HANDOFF.json","author_handoff"],["PUBLIC_TYPES.json","types"],["SOURCE_BUNDLE.json","source_bundle"],["CURRENT_DEPENDENCIES.json","graph"]])C("stage_current_file:"+file,E(byPath.get(root+"/"+file),q[k].pin));
C("physical_inheritance",MP.inherited_custody.commit==="1d1bc0f63739d510af5702f4b5882c288fa38675"&&MP.inherited_custody.original_run===52964289516&&MP.inherited_custody.complete_original_members===426);
let binaryCount=0;
for(const e of all){
 C("valid_pin:"+e.path,/^[0-9a-f]{40}$/.test(e.pin.git_blob)&&/^[0-9a-f]{64}$/.test(e.pin.sha256)&&Number.isInteger(e.pin.bytes)&&e.pin.bytes>=0);
 if(e.path.endsWith(".olean")){
  binaryCount++;C("published_original_binary:"+e.path,D.rows.some(r=>E(r.object,e.pin)));
  C("no_peer_binary_acquisition:"+e.path,!q.bag[e.pin.git_blob]);
 }else {const wr=get(e.pin);C("mapped_text_full_readback:"+e.path,wr.readback===true);}
}
C("four_binary_custody_references",binaryCount===4);
for(const t of M.build_order){C("selected_source_path:"+t.index,E(byPath.get(root+"/sources/"+t.relative_source+".txt"),t.source));C("selected_type_path:"+t.index,E(byPath.get(root+"/type-drivers/"+t.public_type_audit.relative_source+".txt"),t.public_type_audit.source));C("source_peer_custody:"+t.index,pins.has(t.author_api.git_blob)&&pins.has(t.independent_peer.git_blob));}
for(const key of ["finding","checker","checks"])if(key==="finding")C("historical_real_finding_preserved",pins.has(q.held_finding.git_blob));
C("held_helper_custody",pins.has(q.held_helper.pin.git_blob)&&pins.has(q.held_inverse.pin.git_blob));
const overlay=J(q.bag[M.source_reviews.current_parent_acceptance_overlay.git_blob]);
C("current_overlay_no_rewrite",overlay.status==="ACTUAL_PARENT_ADMISSIONS_NO_HISTORICAL_API_REWRITE"&&overlay.historical_apis_unchanged===true&&overlay.source_execution===0&&overlay.provider_replay===0);
C("current_overlay_authorities",E(overlay.adoption,q.acceptance.pin)&&E(overlay.root_review,q.review.pin)&&E(overlay.inventory,q.inventory.pin)&&E(G.current_parent_overlay,M.source_reviews.current_parent_acceptance_overlay));
const WP=J(q.workflow_peer_index);
C("supplement_closed",WP.status==="CLOSED_NO_OPEN_FINDINGS"&&WP.findings===0&&WP.comparisons===137&&WP.no_execution===true);
C("supplement_exact_pins",E(WP.disabled_workflow,q.workflow.pin)&&E(WP.frozen_workflow,q.frozen_workflow.pin)&&E(WP.frozen_controller,q.frozen_controller.pin)&&E(WP.interface,q.interface.pin)&&E(WP.freeze,q.freeze_inverse.pin));
C("review_zero_execution",q.source_or_controller_invocations===0&&q.binary_acquisitions===0);
return {schema:"P196_GUARD10_INDEPENDENT_FINAL_DELIVERY_CHECKS_V1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
