function verifyPartialCustody(inputs,H){
 const {texts,records,decoded,config:c,prior:d,nativeStdout,rawPin,transportRun,transportJob,transportArtifacts}=inputs;
 const checks=[],ck=(id,pass,observed)=>checks.push({id,pass:!!pass,observed});
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const p=records["policy.json"],g=records["execution.json"],local=records["targets/03_BFivePhysicalGap/execution.json"],target=records["targets/03_BFivePhysicalGap/target-0.json"],module="P196.Direct196Overflow.BFivePhysicalGap",t=p.targets[module],prefix="b-odd-gap-eleven-stage-isolated/",out="/home/runner/work/_temp/b-odd-gap-eleven-stage-isolated",node=out+"/targets/03_BFivePhysicalGap";
 ck("exact_text_selection",decoded.frames.length===36&&new Set(decoded.frames.map(f=>f.member)).size===36,{count:decoded.frames.length});
 for(const f of decoded.frames)ck("original_text:"+f.member,H.bytes(f.body)===f.record.bytes&&H.sha256(f.body)===f.record.sha256&&H.git(f.body)===f.git_blob,{bytes:f.record.bytes,sha256:f.record.sha256,git_blob:f.git_blob,raw_lines:[f.begin_line,f.end_line]});
 ck("exact_producer_policy",H.sha256(texts["policy.json"])===c.policy_sha256,{sha256:H.sha256(texts["policy.json"])});
 ck("whole_source_selected",H.sha256(texts["payload/sources/P196/Direct196Overflow/BFivePhysicalGap.lean"])===c.source_unchanged_sha256&&t.source_sha256===c.source_unchanged_sha256,{sha256:t.source_sha256});
 ck("whole_failed_audit_selected",H.sha256(texts["audits/BFivePhysicalGap.lean"])===c.original_audit_sha256&&t.audit_sha256===c.original_audit_sha256,{sha256:t.audit_sha256});
 ck("exact_failed_log",H.sha256(texts["targets/03_BFivePhysicalGap/explicit-full-type-and-axiom-audit.log"])===c.failed_log_sha256&&H.bytes(texts["targets/03_BFivePhysicalGap/explicit-full-type-and-axiom-audit.log"])===3098,{sha256:c.failed_log_sha256,bytes:3098});
 const bin=Object.fromEntries(decoded.binaries.map(x=>[x.record.member.slice(prefix.length),x.record])),obj=bin["payload/lib/P196/Direct196Overflow/BFivePhysicalGap.olean"],zip=bin["original_j_three/original.zip"];
 ck("two_completed_binary_records",Object.keys(bin).length===2&&decoded.declared.length===2,{count:Object.keys(bin).length});
 ck("object_matches_original_local_target",obj.bytes===1344696&&obj.sha256===target.object_sha256&&obj.sha256==="ef1652faf8b50e5e437076fa790ca7c8fb23df6bbd39451053007181f0b2d3fe",{bytes:obj.bytes,sha256:obj.sha256});
 ck("whole_nested_j3_carrier_identity",zip.bytes===d.transport.artifact_bytes&&zip.sha256===d.transport.artifact_sha256&&zip.bytes===p.reuse_j_three.artifact_bytes&&zip.sha256===p.reuse_j_three.artifact_sha256,{bytes:zip.bytes,sha256:zip.sha256});
 ck("transport_exact_completed_success",transportRun.head_sha===c.candidate&&transportRun.head_branch===c.branch&&transportRun.run_attempt===1&&transportRun.status==="completed"&&transportRun.conclusion==="success"&&transportJob.run_id===transportRun.id&&transportJob.status==="completed"&&transportJob.conclusion==="success",{run:transportRun.id,job:transportJob.id});
 ck("single_compact_artifact",transportArtifacts.total_count===1&&transportArtifacts.artifacts.length===1&&transportArtifacts.artifacts[0].workflow_run.id===transportRun.id&&transportArtifacts.artifacts[0].workflow_run.head_sha===c.candidate&&transportArtifacts.artifacts[0].expired===false,{id:transportArtifacts.artifacts[0]?.id,bytes:transportArtifacts.artifacts[0]?.size_in_bytes,digest:transportArtifacts.artifacts[0]?.digest});
 ck("original_global_status_failed",g.status==="FAILED_INCOMPLETE"&&g.active_target===module&&g.error==="ValueError('full expected-type audit failed')",{status:g.status,active_target:g.active_target,error:g.error});
 ck("original_global_identity",g.source_commit===c.native_source&&g.run_id===String(c.native_run)&&g.run_attempt===1&&g.policy_sha256===c.policy_sha256,{source:g.source_commit,run:g.run_id});
 ck("ready338_not339",g.accepted_inputs===335&&g.ready_inputs===338&&!g.completed_targets.includes(module)&&!Object.hasOwn(g.targets,module),{accepted:g.accepted_inputs,ready:g.ready_inputs,completed:g.completed_targets});
 ck("only_original_j3_complete",same(g.completed_targets,d.completed_modules)&&same(g.completed_full_type_audits,d.completed_modules)&&same(g.targets,d.original_global_bindings),{complete_count:g.completed_targets.length});
 ck("whole_original31_order",same(g.target_order,p.target_order)&&p.target_order.length===31&&p.target_order[3]===module,{length:p.target_order.length,index:3});
 ck("no_new_complete_native_module",same(g.fresh_native_modules,[])&&g.canonical_full_gate_pass===false&&g.native_ledger_entries_created===false&&g.p196_status==="UNDECIDED",{fresh:g.fresh_native_modules,status:g.p196_status});
 for(const key of ["original_actions_repeated","original_b_finite3_actions_repeated","original_i_actions_repeated","original_j_actions_repeated"])ck("no_repetition:"+key,g[key]===0,{value:g[key]});
 ck("all_reused_input_actions",g.original_completed_actions_reused===60&&g.original_finite8_actions_reused===32&&g.original_b_finite3_actions_reused===12&&g.original_i_actions_reused===4&&g.original_j_actions_reused===12,{total:g.original_completed_actions_reused});
 const expectedOrigins={...d.original_global_fields.reused_contract_origins,...d.original_contract_origins};
 ck("whole_fifteen_origin_records",same(g.reused_contract_origins,expectedOrigins),{current_count:Object.keys(g.reused_contract_origins).length,expected_count:Object.keys(expectedOrigins).length});
 ck("local_utility_pass_is_only_three_actions",local.status==="running"&&same(local.completed_targets,[module])&&same(Object.keys(local.targets),[module])&&local.actions.length===3,{status:local.status,actions:local.actions.length,completed:local.completed_targets});
 ck("local_whole_target_duplicate",same(local.targets[module],target),{module});
 ck("local_target_identity_and_scope",target.module===module&&target.status==="passed"&&target.stage==="complete"&&target.source===out+"/payload/"+t.source&&target.object===out+"/payload/"+t.object&&same(target.endpoints,t.endpoints)&&same(target.completed_predecessors,[])&&same(target.predecessor_objects,{}),{module,endpoints:target.endpoints.length,local_index:0});
 ck("object_remained_identical",target.source_unchanged===true&&target.object_unchanged===true&&target.object_unchanged_after_replay===true&&target.strict_object_and_replayed_object_identical===true,{object_sha256:target.object_sha256});
 const actions=[target.build,target.replay,target.endpoint_audit,local.full_type_audit],names=["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0","explicit-full-type-and-axiom-audit"];
 const commands=[
 [records["runtime.json"].compiler,"-j1","-DwarningAsError=true","-o",target.object,target.source],
 [records["runtime.json"].checker,module],
 [records["runtime.json"].compiler,"-j1","-DwarningAsError=true",node+"/AuditTarget0.lean"],
 [records["runtime.json"].compiler,"-j1","-DwarningAsError=true",out+"/audits/BFivePhysicalGap.lean"]
 ];
 for(let i=0;i<4;i++){const a=actions[i],name=names[i],observed=nativeStdout.find(x=>x.record.name===name);
  ck("exact_original_stdout_action:"+name,observed&&same(a,observed.record),{raw_native_line:observed?.line});
  ck("exact_command:"+name,a.name===name&&same(a.command,commands[i])&&a.cwd===out+"/payload/sources"&&a.LEAN_PATH===out+"/payload/lib",{command:a.command,cwd:a.cwd});
  ck("fixed_resources:"+name,a.LEAN_NUM_THREADS==="1"&&same(a.cpu_affinity,[0])&&a.address_space_limit_bytes===8589934592&&a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1200&&a.wall_timeout===false,{memory:a.address_space_limit_bytes,cpu:a.cpu_limit_seconds,wall:a.wall_limit_seconds});
  ck("exact_log_route:"+name,a.log===node+"/"+name+".log"&&H.sha256(texts["targets/03_BFivePhysicalGap/"+name+".log"])===a.log_sha256,{log:a.log,sha256:a.log_sha256});
  ck("action_outcome:"+name,a.exit_code===(i===3?1:0)&&a.status===(i===3?"failed":"passed"),{status:a.status,exit:a.exit_code});
  if(i<3)ck("local_action_duplicate:"+name,same(local.actions[i],a),{index:i});
 }
 const parsedAxioms={};
 for(const line of texts["targets/03_BFivePhysicalGap/audit-imported-endpoints-0.log"].trimEnd().split("\n")){
  const m=/^'([^']+)' depends on axioms: \[([^\]]*)\]$/.exec(line);if(!m)throw Error("Unexpected original axiom line");parsedAxioms[m[1]]=m[2]?m[2].split(", "):[];
 }
 ck("exact_six_imported_axiom_names",same(Object.keys(parsedAxioms),t.endpoints)&&t.endpoints.length===6,{names:Object.keys(parsedAxioms)});
 ck("original_axiom_maps_all_equal",same(target.axioms,parsedAxioms)&&same(target.build_axioms,parsedAxioms)&&texts["targets/03_BFivePhysicalGap/strict-build-0.log"]===texts["targets/03_BFivePhysicalGap/audit-imported-endpoints-0.log"],{endpoints:t.endpoints.length});
 ck("only_permitted_axioms",Object.values(parsedAxioms).every(a=>a.every(x=>["propext","Quot.sound","Classical.choice"].includes(x))),{actual:[...new Set(Object.values(parsedAxioms).flat())]});
 const expectedAudit="import "+module+"\n"+t.endpoints.map(e=>"#print axioms "+e+"\n").join("");
 ck("exact_imported_audit_source",texts["targets/03_BFivePhysicalGap/AuditTarget0.lean"]===expectedAudit&&H.sha256(expectedAudit)===target.audit_source_sha256,{sha256:target.audit_source_sha256});
 ck("runtime_exact_policy_hashes",records["runtime.json"].status==="passed"&&records["runtime.json"].compiler_sha256===p.runtime.compiler_sha256&&records["runtime.json"].checker_sha256===p.runtime.checker_sha256,{compiler:p.runtime.compiler_sha256,checker:p.runtime.checker_sha256});
 ck("checker_bootstrap_original_stdout",same(records["runtime.json"].checker_bootstrap,nativeStdout.find(x=>x.record.name==="official-checker-bootstrap").record),{separate_checker_build:true});
 const groups=Object.values(p.input_modules).flat(),parsed=records["parsed_imports.json"],keys=new Set([...groups,...p.target_order]);
 ck("335_disjoint_original_inputs",groups.length===335&&new Set(groups).size===335&&p.target_order.every(x=>!groups.includes(x)),{inputs:groups.length});
 ck("whole366_import_graph_keys",Object.keys(parsed).length===366&&Object.keys(parsed).every(x=>keys.has(x)),{graph_keys:Object.keys(parsed).length});
 ck("physical_imports_are_all_original_inputs",same(parsed[module],t.imports)&&t.imports.every(x=>groups.includes(x)),{imports:t.imports});
 for(const m of p.target_order)ck("current_target_import_binding:"+m,same(parsed[m],p.targets[m].imports),{imports:p.targets[m].imports.length});
 ck("intake_failed_gate_plan_retained",records["intake.json"].fresh_actions===112&&records["intake.json"].fresh_source_targets===28&&records["intake.json"].fresh_full_type_assertions===92&&records["intake.json"].definition_signature_checks===3&&records["intake.json"].full_type_assertions===98&&records["intake.json"].planned_ready_object_context===338,{fresh_actions:112,fresh_sources:28,full_type_assertions:92,definition_signatures:3});
 ck("definition_only_contract_retained",p.target_order[22]==="P196.Direct196Overflow.BOddGapElevenInverseEnumeration"&&same(p.targets[p.target_order[22]].endpoints,[])&&same(p.targets[p.target_order[22]].new_endpoints,[])&&p.targets[p.target_order[22]].definition_endpoints.length===3,{global_index:22,signature_count:3,theorem_credit:0});
 ck("exact_provenance_counts",same(g.accepted_provenance_counts,records["intake.json"].accepted_provenance_counts)&&same(g.accepted_provenance_counts,p.expected_provenance_counts)&&Object.values(g.accepted_provenance_counts).reduce((a,b)=>a+b,0)===335,{sum:Object.values(g.accepted_provenance_counts).reduce((a,b)=>a+b,0)});
 const origin=records["accepted_input_origin_receipt.json"];
 ck("origin_keeps_raw323_and_j3",origin.original323_sha256===d.accepted335.original323.sha256&&same(origin.authenticated_original_j_origins,d.original_contract_origins)&&same(origin.authenticated_original_j_selected,d.completed_modules),{raw323:origin.original323_sha256,j3:origin.authenticated_original_j_selected.length});
 ck("origin_no_replay_no_new_compile",origin.new_compilations===0&&origin.new_replays===0&&origin.ledger_writes===false&&origin.traces_created===false,{compilations:origin.new_compilations,replays:origin.new_replays});
 const contexts=[["original_j_three",335,366,112,92,3],["original_i",335,366,124,98,3],["original_three",334,335,4,2,0]];
 for(const [name,accepted,complete,actionsCount,assertions,defs] of contexts){
  const x=records[name+"/restoration.json"],hash=H.sha256(texts[name+"/restoration.json"]),hashKey=name+"_restoration_sha256";
  ck("current_identity:"+name,x.source_commit===c.native_source&&x.run_id===String(c.native_run)&&x.run_attempt===1&&x.policy_sha256===c.policy_sha256,{source:x.source_commit,run:x.run_id,policy:x.policy_sha256});
  ck("historical_plan:"+name,x.accepted_inputs===accepted&&x.complete_context===complete&&x.fresh_actions===actionsCount&&x.fresh_mathematical_assertions===assertions&&(defs===0?!Object.hasOwn(x,"fresh_definition_signatures"):x.fresh_definition_signatures===defs),{accepted,complete,actions:actionsCount,assertions,definitions:defs});
  ck("no_execution:"+name,x.Lean_invocations===0&&x.ledger_writes===0&&x.original_actions_repeated===0&&x.new_acceptance_claimed===false&&x.nested_archive_acquisitions===0&&x.historical_child_plans_retained===true,{fresh_Lean:0});
  ck("current_envelope_hash_link:"+name,g[hashKey]===hash&&origin[hashKey]===hash,{sha256:hash});
 }
 const j3=records["original_j_three/restoration.json"],ir=records["original_i/restoration.json"];
 ck("three_current_envelopes_eighteen_APIs",j3.current_restoration_envelope_count===3&&j3.current_api_snapshot_count===18&&ir.current_api_snapshot_count===15,{envelopes:3,replies:18});
 ck("child_writer_hashes",j3.current_original_i_restoration_sha256===H.sha256(texts["original_i/restoration.json"])&&j3.current_original_three_restoration_sha256===H.sha256(texts["original_three/restoration.json"])&&ir.current_original_three_restoration_sha256===H.sha256(texts["original_three/restoration.json"]),{i:j3.current_original_i_restoration_sha256,three:j3.current_original_three_restoration_sha256});
 ck("current_j3_origins_exact",same(j3.origins,d.original_contract_origins)&&j3.descriptor_sha256===p.reuse_j_three.descriptor_sha256,{descriptor:j3.descriptor_sha256});
 const families=["original_j_three","original_i","original_three","original_two","original_one","original_eight"];
 for(const family of families){
  const a=records[family+"/artifact.current.json"],rr=records[family+"/run.current.json"],jj=records[family+"/job.current.json"];
  ck("API_triple_internal_identity:"+family,a.workflow_run.id===rr.id&&a.workflow_run.head_sha===rr.head_sha&&jj.run_id===rr.id&&rr.run_attempt===1&&rr.status==="completed"&&rr.conclusion==="success"&&jj.status==="completed"&&jj.conclusion==="success"&&a.expired===false,{artifact:a.id,run:rr.id,job:jj.id,source:rr.head_sha});
  if(family==="original_j_three"){ck("current_j3_producer:"+family,a.id===d.transport.artifact_id&&a.name===d.transport.artifact_name&&a.size_in_bytes===d.transport.artifact_bytes&&a.digest==="sha256:"+d.transport.artifact_sha256&&rr.id===d.transport.run_id&&rr.head_sha===d.transport.source_commit&&jj.id===d.transport.job_id,{artifact:a.id,run:rr.id,job:jj.id});}
  else for(const label of ["artifact","run","job"]){const now=records[family+"/"+label+".current.json"],before=d.current_api_records[family+"/"+label+".current.json"].fields;ck("same_inherited_API_identity:"+family+"/"+label,now.id===before.id&&(label==="artifact"?now.size_in_bytes===before.size_in_bytes&&now.digest===before.digest&&now.name===before.name:label==="run"?now.head_sha===before.head_sha&&now.head_branch===before.head_branch:now.run_id===before.run_id),{id:now.id});}
 }
 ck("no_acceptance_selected",!Object.hasOwn(texts,"acceptance.json")&&decoded.writer.record.new_acceptance_claimed===false,{selected_acceptance:false});
 return {schema:"p196.partial-three-action-custody.owner-checks.v1",checks,summary:{passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},scope:"Saved original text and completed binary metadata verification only; no native rerun or new full-type acceptance."};
}
