function spanMap(src){const lines=src.match(/[^\n]*(?:\n|$)/g).filter(Boolean),o=[];let pos=0;for(let i=0;i<lines.length;i++){const m=/^( *)(def|class) ([A-Za-z_]\w*)/.exec(lines[i]);if(m){let e=i+1;for(;e<lines.length;e++){const l=lines[e];if(l.trim()===""||/^\s*#/.test(l))continue;const ind=/^ */.exec(l)[0].length;if(ind<=m[1].length)break;}let body=lines.slice(i,e).join("").trimEnd()+"\n";o.push({name:m[1].length+":"+m[3],kind:m[2],start:pos,text:body});}pos+=lines[i].length;}return o;}

function reviewBoundaryConsumer(input,U,gitBlob){
  const checks=[];const add=(id,ok,evidence=null)=>checks.push({id,pass:!!ok,evidence});
  const canonical=x=>Array.isArray(x)?x.map(canonical):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x);
  const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:gitBlob(b,U)};};
  const cleanPin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const r=input.records,d=input.delta,old=input.baseline.body,now=r.controller.body;
  for(const [key,v] of Object.entries(r)){const p=pin(v.body);add("read:"+key+":bytes",p.bytes===v.bytes);add("read:"+key+":sha256",p.sha256===v.sha256);add("read:"+key+":git",p.git_blob===v.git_blob&&p.git_blob===v.api_git_blob);}
  add("baseline_controller_pin",eq(pin(old),cleanPin(input.baseline)));
  add("baseline_copy_exact",old===r.baseline_controller_copy.body);
  add("baseline_workflow_copy_exact",r.baseline_workflow_copy.body===r["baseline/research-serotine95-fourth-producers4.yml.txt"].body);
  add("historical_peer_authentic",r.historical_peer_actual.body===r.historical_peer_copy.body);
  const prior=JSON.parse(r.historical_peer_actual.body);
  add("historical_peer_status",prior.schema==="p196-independent-native-control-review-v1"&&prior.status==="PASS"&&prior.checks_failed===0&&prior.blockers.length===0);
  add("historical_peer_is_prior_only",prior.reviewed_commit==="2ce5ad63424aac84fe6fd96c9740eb1fe77bdc5d"&&d.historical_peer.commit==="183aaf792915cc0f25071ad73631256020cbe048");
  add("exact_six_controller_substitutions",d.controller.substitutions.length===6);
  let t=old;
  for(const [i,p] of d.controller.substitutions.entries()){add("controller_forward_match_"+i,t.slice(p.offset,p.offset+p.before.length)===p.before);t=t.slice(0,p.offset)+p.after+t.slice(p.offset+p.before.length);}
  add("controller_full_forward",t===now);
  for(const [j,p] of [...d.controller.substitutions].reverse().entries()){add("controller_reverse_match_"+j,t.slice(p.offset,p.offset+p.after.length)===p.after);t=t.slice(0,p.offset)+p.before+t.slice(p.offset+p.after.length);}
  add("controller_full_inverse",t===old);
  add("controller_delta_pin_before",eq(pin(old),cleanPin(d.controller.before)));
  add("controller_delta_pin_after",eq(pin(now),cleanPin(d.controller.after)));
  add("workflow_whole_identity",r["current/research-serotine95-fourth-producers4.yml.txt"].body===r["baseline/research-serotine95-fourth-producers4.yml.txt"].body&&d.workflow.substitutions.length===0);
  const pointer=(o,path)=>{let x=o;const parts=path.split("/").slice(1).map(y=>y.replace(/~1/g,"/").replace(/~0/g,"~"));for(let i=0;i<parts.length-1;i++)x=x[parts[i]];return {parent:x,key:parts.at(-1)};};
  add("metadata_files_exactly_five",d.metadata.length===5);
  for(const m of d.metadata){const n=m.path.split("/").at(-1),b=r["baseline/"+n].body,a=r["current/"+n].body,p=m.text_patch;
    add("metadata:"+n+":forward_slice",b.slice(p.offset,p.offset+p.before.length)===p.before);
    add("metadata:"+n+":whole_forward",b.slice(0,p.offset)+p.after+b.slice(p.offset+p.before.length)===a);
    add("metadata:"+n+":inverse_slice",a.slice(p.offset,p.offset+p.after.length)===p.after);
    add("metadata:"+n+":whole_inverse",a.slice(0,p.offset)+p.before+a.slice(p.offset+p.after.length)===b);
    add("metadata:"+n+":before_pin",eq(pin(b),cleanPin(m.before)));
    add("metadata:"+n+":after_pin",eq(pin(a),cleanPin(m.after)));
    let obj=JSON.parse(b);
    for(const [i,change] of m.json_changes.entries()){const {parent,key}=pointer(obj,change.path);const present=Object.hasOwn(parent,key);add("metadata:"+n+":json_before_"+i,present===change.before_present&&(!present||eq(parent[key],change.before)));if(change.after_present)parent[key]=change.after;else delete parent[key];}
    add("metadata:"+n+":json_full_forward",eq(obj,JSON.parse(a)));
    for(const [i,change] of [...m.json_changes].reverse().entries()){const {parent,key}=pointer(obj,change.path);const present=Object.hasOwn(parent,key);add("metadata:"+n+":json_after_"+i,present===change.after_present&&(!present||eq(parent[key],change.after)));if(change.before_present)parent[key]=change.before;else delete parent[key];}
    add("metadata:"+n+":json_full_inverse",eq(obj,JSON.parse(b)));
  }
  const before=input.spans.before,after=input.spans.after;const bmap=Object.fromEntries(before.map(s=>[s.name,s])),amap=Object.fromEntries(after.map(s=>[s.name,s]));
  add("existing_callable_count_43",before.filter(x=>x.kind==="def").length===43&&d.callables.length===43);
  add("new_callable_count_44",after.filter(x=>x.kind==="def").length===44);
  for(const c of d.callables){add("callable:"+c.name+":before_pin",eq(pin(bmap[c.name].text),c.before));add("callable:"+c.name+":after_pin",eq(pin(amap[c.name].text),c.after));add("callable:"+c.name+":change_class",c.changed===(bmap[c.name].text!==amap[c.name].text));}
  const changed=before.filter(x=>x.text!==amap[x.name]?.text).map(x=>x.name).sort();
  add("only_three_existing_callables_changed",eq(changed,["0:additional_specs","0:boundary_spec","0:original_standalone_zip"]));
  add("only_one_new_callable",eq(after.filter(x=>!bmap[x.name]).map(x=>x.name),["0:boundary_chunk_zip"]));
  add("complete_native_class_exact",bmap["0:NativeGate"].text===amap["0:NativeGate"].text);
  add("native_stage_exact",bmap["4:stage"].text===amap["4:stage"].text);
  add("all_restorers_exact",["restore_original_imports","restore_accepted_alignment","restore_additional_module","provider_module","prepare"].every(n=>bmap["0:"+n].text===amap["0:"+n].text));
  add("bound_origin_exact",bmap["0:bound_origin"].text===amap["0:bound_origin"].text);
  add("new_helper_pin",eq(pin(amap["0:boundary_chunk_zip"].text),d.new_helper.pin));
  const zipTail='    assert len(raw)==binding["bytes"] and sha(raw)==binding["sha256"]';
  add("whole_zip_validation_tail_exact",bmap["0:original_standalone_zip"].text.slice(bmap["0:original_standalone_zip"].text.indexOf(zipTail))===amap["0:original_standalone_zip"].text.slice(amap["0:original_standalone_zip"].text.indexOf(zipTail)));
  for(const x of prior.resources){add("resource_constant:"+x.name,old.includes(x.text)&&now.includes(x.text));}
  const bscope=JSON.parse(r["baseline/scope.json"].body),scope=JSON.parse(r["current/scope.json"].body),sscope=JSON.parse(r.source_snapshot_scope.body),man=JSON.parse(r["current/SOURCE_MANIFEST.json"].body),clos=JSON.parse(r["current/DEPENDENCY_CLOSURE.json"].body),bclos=JSON.parse(r["baseline/DEPENDENCY_CLOSURE.json"].body);
  add("three_six_nine_nine_counts",scope.new_module_count===3&&scope.new_endpoint_count===6&&scope.new_native_stage_count===9&&scope.old_module_count===9);
  add("targets_whole_records_unchanged",eq(scope.targets,bscope.targets)&&eq(scope.targets,man.targets));
  add("nine_original_inputs_unchanged",eq(scope.selected_old_modules,bscope.selected_old_modules)&&scope.selected_old_modules.length===9);
  add("zero_old_execution_counts",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
  add("scope_inactive",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.peer_control_review===null&&scope.raw_boundary_acceptance_ready===false);
  add("activation_branch_unchanged",scope.activation_branch===bscope.activation_branch);
  add("bound_current_snapshot",scope.source_commit==="c196d5490dce687e6aec215b09433d13973da474"&&scope.source_snapshot_commit===scope.source_commit&&now.includes('SOURCE_PACKET_COMMIT="'+scope.source_commit+'"'));
  add("closure_hash_bound",scope.full_closure_sha256===r["current/DEPENDENCY_CLOSURE.json"].sha256);
  add("boundary_slot_hash_bound",scope.boundary_intake_sha256===r["current/BOUNDARY_INTAKE.json"].sha256);
  add("source_snapshot_manifest_exact",r.source_snapshot_manifest.body===r["current/SOURCE_MANIFEST.json"].body);
  for(const n of ["BOUNDARY_INTAKE.json","DEPENDENCY_CLOSURE.json","ORIGINAL_INPUTS.json"])add("source_snapshot_"+n,r["source_snapshot/"+n].body===r["current/"+n].body);
  add("snapshot_scope_is_prior_unfrozen_config",sscope.status==="UNFROZEN"&&sscope.raw_boundary_acceptance_ready===false&&sscope.root_control_review===null&&eq(sscope.targets,scope.targets));
  add("source_snapshot_scope_not_preflight_target",!amap["0:preflight"].text.includes('SOURCE_PACKET_COMMIT+":"+str(SCOPE')&&amap["0:preflight"].text.includes('SOURCE_PACKET_COMMIT+":"+str(manifest_path.relative_to(ROOT))'));
  const stripped={...clos};delete stripped.boundary_storage_requirement;
  add("project_closure_graph_exact",eq(stripped,bclos));
  const c=JSON.parse(r.contract.body),producer=input.producerContract;
  const jsonConstant=n=>{const m=new RegExp(n+'=json\\.loads\\(r"""([\\s\\S]*?)"""\\)').exec(now);return m?JSON.parse(m[1]):null;};
  add("fixed_original_constant_genuine",eq(jsonConstant("BOUNDARY_CHUNK_ORIGINAL"),producer.original)&&eq(c.original,producer.original));
  add("fixed_recovery_provenance_genuine",eq(jsonConstant("BOUNDARY_CHUNK_RECOVERY"),producer.recovery_provenance));
  add("producer_contract_pin",eq(pin(input.producerContractText),cleanPin(c.producer.storage_contract)));
  const templ=input.intakeTemplates.archive_storage_template;
  for(const k of ["format","storage_schema","path","git_blob","whole_blob_status","bytes","sha256","local_file","local_file_role","original_artifact_acquisitions"])add("intake_descriptor_contract:"+k,eq(c.required_archive_fields[k],templ[k]));
  add("fixed_chunk_geometry",26*2097152+155944===54681896&&c.chunk_binding_rule.count===27&&c.chunk_binding_rule.last_bytes===155944);
  const helper=amap["0:boundary_chunk_zip"].text;
  for(const [category,guards] of Object.entries(JSON.parse(r.fixtures.body)))for(const [i,g] of guards.entries())add("guard_presence:"+category+":"+i,helper.includes(g));
  add("no_original_endpoint_in_helper",!/(api\.github|actions\/artifacts|urlopen|requests\.|subprocess|lean4checker)/.test(helper));
  add("sequential_chunk_loop",helper.includes('for index,item in enumerate(chunk_map["chunks"]):')&&!/(thread|parallel|concurrent|ThreadPool)/.test(helper));
  add("metadata_size_cap_fixed",helper.includes('0<item["bytes"]<=16*1024**2'));
  add("new_cache_descriptor_identity",helper.includes('sha(json.dumps(binding,sort_keys=True,separators=(",",":")).encode())'));
  add("whole_file_cache_unchanged",amap["0:original_standalone_zip"].text.includes('cache_key=(binding["commit"],binding["path"],binding["sha256"])'));
  add("boundary_only_dispatch",amap["0:original_standalone_zip"].text.includes('assert spec["expected"]["module"]==BOUNDARY'));
  add("preflight_fails_pending",amap["0:load_scope"].text.includes('assert scope["raw_boundary_acceptance_ready"] is True')&&amap["0:boundary_spec"].text.includes('assert scope["raw_boundary_acceptance_ready"] is True'));
  add("all_endpoint_parser_unchanged",bmap["0:preflight"].text===amap["0:preflight"].text&&amap["0:preflight"].text.includes('r" :=[ \\t]*(?:by[ \\t]*\\n|\\n)"'));
  const cmp=input.compare,paths=cmp.files.map(f=>f.filename||f.path),mod=cmp.files.filter(f=>f.status==="modified").map(f=>f.filename||f.path),added=cmp.files.filter(f=>f.status==="added").map(f=>f.filename||f.path);
  const p="research/checkpoints/serotine95-fourth-producers4-gate";
  add("actual_compare_complete",cmp.too_large!==true&&paths.length===17);
  add("exact_six_existing_modifications",eq(mod.sort(),["BOUNDARY_INTAKE.json","DEPENDENCY_CLOSURE.json","ORIGINAL_INPUTS.json","SOURCE_MANIFEST.json","prepare_fourth_producers4_gate.py","scope.json"].map(n=>p+"/"+n).sort()));
  add("exact_eleven_document_additions",added.length===11&&added.every(x=>x.startsWith(p+"/boundary-chunk-consumer/")));
  add("no_source_audit_archive_or_active_workflow_mutations",paths.every(x=>!x.startsWith(".github/")&&!x.includes("/sources/")&&!x.endsWith(".zip")&&!x.endsWith(".bin")));
  add("report_uses_no_new_acceptance",c.pending.actual_intake_review===null&&c.pending.actual_carrier===null&&c.proof_native_commands_during_preparation===0);
  return {schema:"p196-r134-boundary-chunk-consumer-static-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,execution_scope:{javascript_static:true,python_reader_executed:false,original_intake_invocations:0,original_payload_reads:0,native_calls:0},blockers:checks.filter(x=>!x.pass).map(x=>x.id)};
}
