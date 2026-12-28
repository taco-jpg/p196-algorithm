function verifyFixedFifthAppend(bundle) {
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const C=x=>JSON.stringify(H.canon(x)),eq=(a,b)=>C(a)===C(b),clone=x=>JSON.parse(JSON.stringify(x)),serial=x=>JSON.stringify(x,null,2)+"\n";
 const records=bundle.records,j=k=>JSON.parse(records[k].text),t=k=>records[k].text,checks=[];
 const check=(id,pass,detail=null)=>{checks.push({id,pass:!!pass,detail});};
 const identity=(id,text,pin)=>check(id,eq(G.textPin(text),pin),pin);
 for(const [role,r] of Object.entries(records))identity("complete_body/"+role,r.text,r.pin);
 const sourceByBlob=new Map(Object.values(records).map(r=>[r.pin.git_blob,r]));
 const inverse=j("inverse"),trans=j("transport_inverse"),future=j("future_result_inverse");
 function textInverse(label,unit) {
  const before=sourceByBlob.get(unit.before.git_blob),after=sourceByBlob.get(unit.after.git_blob);
  check(label+"/sources_present",!!before&&!!after);
  if(!before||!after)return;
  let forward=before.text;
  for(const [i,g] of unit.groups.entries()){
   const count=forward.split(g.old).length-1;
   check(label+"/forward_match/"+i,count===(g.count??1),{name:g.name,count,expected:g.count??1});
   forward=forward.split(g.old).join(g.new);
  }
  check(label+"/whole_forward",forward===after.text,unit.after);
  let reverse=after.text;
  for(const [i,g] of [...unit.groups].reverse().entries()){
   const count=reverse.split(g.new).length-1;
   check(label+"/reverse_match/"+i,count===(g.count??1),{name:g.name,count,expected:g.count??1});
   reverse=reverse.split(g.new).join(g.old);
  }
  check(label+"/whole_reverse",reverse===before.text,unit.before);
 }
 function jsonInverse(label,unit){
  const before=sourceByBlob.get(unit.before.git_blob),after=sourceByBlob.get(unit.after.git_blob);
  check(label+"/sources_present",!!before&&!!after);if(!before||!after)return;
  function apply(text,reverse){
   let out=JSON.parse(text);
   for(const [i,g] of (reverse?[...unit.groups].reverse():unit.groups).entries()){
    if(g.path.length===0){check(label+"/"+reverse+"/root_precondition/"+i,eq(out,reverse?g.after:g.before));out=clone(reverse?g.before:g.after);continue;}
    const keys=g.path.slice(),last=keys.pop();let at=out;for(const k of keys)at=at[k];
    check(label+"/"+reverse+"/path_precondition/"+i,reverse?eq(at[last],g.after):(Object.hasOwn(at,last)===g.before_exists&&(!g.before_exists||eq(at[last],g.before))),g.path);
    if(reverse&&!g.before_exists)delete at[last];else at[last]=clone(reverse?g.before:g.after);
   }
   return serial(out);
  }
  check(label+"/exact_forward",apply(before.text,false)===after.text,unit.after);
  check(label+"/exact_reverse",apply(after.text,true)===before.text,unit.before);
 }
 textInverse("wrapper",inverse.wrapper);textInverse("workflow",inverse.workflow);
 textInverse("transport",trans.transport);textInverse("result_assembler",trans.original_assembler);
 textInverse("future_result_dispatch",future);
 jsonInverse("outer",inverse.outer_plan);jsonInverse("original_fifth_validation",inverse.original_fifth_validation_plan);
 const api=j("api");let declarations=0;
 for(const body of api.bodies){
  const rec=sourceByBlob.get(body.pin.git_blob);check("api/full_source/"+body.role,!!rec&&rec.text===body.complete_source);
  identity("api/full_pin/"+body.role,body.complete_source,body.pin);
  for(const [i,d] of body.declarations.entries()){
   declarations++;const s=body.complete_source,base="api/"+body.role+"/"+i+"/"+d.name;
   check(base+"/bounds",Number.isInteger(d.start_utf16)&&d.start_utf16>=0&&d.start_utf16<d.header_end_utf16&&d.header_end_utf16<=d.end_utf16&&d.end_utf16<=s.length);
   check(base+"/exact_header",s.slice(d.start_utf16,d.header_end_utf16)===d.header);
   check(base+"/exact_definition",s.slice(d.start_utf16,d.end_utf16)===d.definition);
   identity(base+"/header_pin",d.header,d.header_pin);identity(base+"/definition_pin",d.definition,d.definition_pin);
   check(base+"/header_within_definition",d.definition.startsWith(d.header)&&d.header.startsWith("def "+d.name+"(")&&d.header.endsWith(":"));
   check(base+"/line_and_indent",s.slice(0,d.start_utf16).split("\n").length===d.start_line_1based&&d.top_level===(d.indent===0));
   let level=0,quote=null,escape=false,last=-1;
   for(let p=d.start_utf16;p<s.length;p++){const c=s[p];if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}
    if(c==="\""||c==="'"){quote=c;continue;}if("([{".includes(c))level++;if(")]}".includes(c))level--;if(c===":"&&level===0){last=p+1;break;}}
   check(base+"/first_declaration_colon",last===d.header_end_utf16);
  }
 }
 check("api/declarations",declarations===324,declarations);
 function fn(source,name){const m=new RegExp("^def "+name+"\\(","m").exec(source);if(!m)return null;let end=source.length;const rest=source.slice(m.index).split("\n");let used=rest[0].length+1;for(let i=1;i<rest.length;i++){const l=rest[i];if(l&&l[0]!==" "&&l[0]!=="\t"&&!l.startsWith("#")){end=m.index+used;break;}used+=l.length+1;}return source.slice(m.index,end).replace(/\n+$/,"")+"\n";}
 const normalize=s=>s.replace(/\n+$/,"");
 for(const row of api.wrapper_function_comparison){
  const old=fn(t("baseline_wrapper"),row.name),now=fn(t("wrapper"),row.name);
  check("wrapper/body/"+row.name,!!old&&!!now&&eq(G.textPin(normalize(old)),row.original)&&eq(G.textPin(normalize(now)),row.current)&&((old===now)===row.whole_body_exact));
  check("wrapper/header/"+row.name,old?.split("\n")[0]===now?.split("\n")[0]&&row.header_unchanged===true);
 }
 check("wrapper/unchanged_count",api.wrapper_function_comparison.filter(x=>x.whole_body_exact).length===22);
 for(const row of api.adapter_storage_reuse){
  const now=fn(t("adapter"),row.name),old=fn(t("storage"),row.name);
  check("adapter/function/"+row.name,!!now&&eq(G.textPin(normalize(now)),row.current)&&((!!old&&now===old)===row.whole_body_exact));
  if(row.original)check("adapter/original_function/"+row.name,!!old&&eq(G.textPin(normalize(old)),row.original));
 }
 check("adapter/storage_unchanged_count",api.adapter_storage_reuse.filter(x=>x.whole_body_exact).length===25);
 for(const name of ["batch_context","bind_recursive","verify_evidence","verify_result","native_source_verify","extract"]){
  check("unchanged_original_guard/"+name,fn(t("validator"),name)===fn(t("future_result_adapter"),name));
 }
 const profile=j("profile"),out=j("output_plan"),outer=j("outer_plan"),validation=j("validation_plan"),parent=j("parent_plan"),proof=j("fifth_plan"),master=j("fifth_master"),accepted=j("fifth_admission"),authority=j("parent_admission"),native=j("native_packet");
 check("executed_baseline",j("baseline_author_handoff").candidate===authority.producer.head&&authority.producer.conclusion==="success"&&authority.producer.run===52231329807,authority.producer);
 check("baseline_controls",eq(j("baseline_author_handoff").selected_controls.outer,records.baseline_wrapper.pin)&&eq(j("baseline_author_handoff").selected_controls.workflow,records.baseline_workflow.pin)&&eq(j("baseline_author_handoff").selected_controls.plan,records.baseline_plan.pin));
 check("baseline_peer",j("baseline_peer_handoff").status==="FULL_CLOSED_PASS_EXACT_CORRECTED_CANDIDATE");
 check("single_actual_parent625",outer.accepted_parent.pairs===625&&eq(out.common_parent,outer.accepted_parent)&&profile.parent.map.git_blob===records.parent_map.pin.git_blob);
 check("original_native624",outer.original_native_input.pairs===624&&eq(outer.original_native_input,proof.native_input)&&eq(proof.native_input,master.native_input_contract));
 check("fixed_fifth_only",out.cohorts.length===1&&eq(out.cohorts[0].target_order,[profile.module])&&outer.expected_result.pairs===626&&outer.expected_result.accepted_target_count===1&&outer.expected_result.reused_existing_pair_count===625);
 check("original_master_not_modified",eq(profile.fifth.master,records.fifth_master.pin)&&eq(profile.fifth.source_plan,records.fifth_plan.pin)&&master.status==="passed"&&master.proof_gate_status==="passed");
 check("original_target_receipt_pin",eq(profile.fifth.target_receipt,records.target_receipt.pin));
 check("original_source_object_acceptance",eq(profile.fifth.admission,records.fifth_admission.pin)&&accepted.module===profile.module&&accepted.status==="ACCEPTED_STRICT_NATIVE_SAME_OBJECT_REPLAY_IMPORTED_AXIOM_AUDIT");
 check("two_public_headers",profile.fifth.public_types.length===2&&profile.fifth.public_types.every(x=>t("fifth_source").includes(x.header)));
 check("original_runtime_limits",eq(proof.runtime,parent.runtime)&&eq(out.runtime,parent.runtime)&&eq(proof.limits,out.limits)&&eq(outer.limits,j("baseline_plan").limits));
 check("new_plan_controller",out.intake_path===bundle.config.adapter_path&&out.intake_sha256===records.adapter.pin.sha256&&outer.append_intake.controller.sha256===records.adapter.pin.sha256);
 check("original_validation_controller",validation.intake_sha256===records.validator.pin.sha256&&outer.result_intake.controller_sha256===records.validator.pin.sha256&&outer.original_intake.controller_sha256===records.historical_c6.pin.sha256);
 check("new_output_transport_selection",outer.helpers.result_content.sha256===records.output_transport.pin.sha256&&t("output_transport").includes(records.adapter.pin.sha256));
 check("parent_transport_selection",outer.helpers.delta_content.sha256===records.transport.pin.sha256&&outer.helpers.delta_parts.sha256===records.parent_assembler.pin.sha256);
 check("original_storage_limits",out.storage.maximum_copy_bytes===25598848712&&out.storage.minimum_free_after_bytes===268435456&&out.storage.mode==="FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY");
 check("actual626_null",api.logical_scope.actual626===null&&j("consumption_contract").future_native_gate.actual626===null);
 const wf=t("workflow");
 check("branch_workflow_exact",outer.branch===bundle.config.branch&&outer.workflow_path===bundle.config.workflow&&wf.includes("branches: ["+bundle.config.branch+"]")&&wf.includes("- "+bundle.config.workflow));
 check("workflow_unchanged_actions",eq([...wf.matchAll(/uses: ([^\s]+)/g)].map(x=>x[1]),[...t("baseline_workflow").matchAll(/uses: ([^\s]+)/g)].map(x=>x[1])));
 check("workflow_runtime_guards",wf.includes("timeout-minutes: 140")&&wf.includes("ast.parse(")&&wf.includes("PYTHONOPTIMIZE: '0'")&&wf.includes("hashlib.sha256(source.read_bytes()).hexdigest()==runner['sha256']")&&wf.includes(records.outer_plan.pin.sha256));
 check("first_attempt_guards",fn(t("wrapper"),"first_attempt")===fn(t("baseline_wrapper"),"first_attempt")&&t("wrapper").includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 check("same_phase_limits",fn(t("wrapper"),"resource_limits")===fn(t("baseline_wrapper"),"resource_limits")&&fn(t("wrapper"),"command")===fn(t("baseline_wrapper"),"command")&&fn(t("wrapper"),"remaining")===fn(t("baseline_wrapper"),"remaining"));
 check("retained_legacy_and_storage",native.tracked_inputs["research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"].git_blob===records.historical_c6.pin.git_blob&&native.tracked_inputs["research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py"].git_blob===records.storage.pin.git_blob);
 const runtime=j("runtime_bindings"),paths=new Map(runtime.rows.map(x=>[x.path,x]));
 check("runtime_count",runtime.count===146&&runtime.rows.length===146&&paths.size===146);
 const sparse=wf.match(/sparse-checkout: \|\n([\s\S]*?)\n          sparse-checkout-cone-mode:/)[1].split("\n").map(x=>x.trim()).filter(Boolean).map(x=>x.replace(/^\//,""));
 check("exact_sparse_set",eq([...sparse].sort(),[...paths.keys()].sort())&&new Set(sparse).size===146);
 function binding(path,b,label){const r=paths.get(path);check("runtime_consumer/"+label,!!r&&r.pin.sha256===b.sha256&&r.pin.bytes===b.bytes,{path,pin:r?.pin});}
 for(const [key,b]of Object.entries(outer.helpers))binding(b.path,b,key);
 binding(outer.runner.path,outer.runner,"runner");
 for(const [key,b]of Object.entries(outer.approvals))binding(b.path,b,key);
 for(const [key,b]of Object.entries(outer.append_intake))binding(b.path,b,"append/"+key);
 for(const [key,b]of Object.entries(out))if(b&&typeof b==="object"&&b.path&&b.sha256&&b.bytes)binding(b.path,b,"recovery/"+key);
 for(const [key,item]of Object.entries(outer.artifacts))if(item.parts_manifest)binding(item.parts_manifest.path,item.parts_manifest,"artifact/"+key);
 binding(outer.source.bundle.path,outer.source.bundle,"source_bundle");
 binding(outer.actual_parent_plan.path,outer.actual_parent_plan,"actual_parent_plan");
 binding(outer.original_intake.plan.path,outer.original_intake.plan,"original_native_plan");
 binding(outer.result_intake.plan.path,outer.result_intake.plan,"validation_plan");
 for(const row of runtime.rows){check("checkout/"+row.path,row.mode==="100644"&&row.type==="blob"&&/^[a-f0-9]{40}$/.test(row.pin.git_blob)&&/^[a-f0-9]{64}$/.test(row.pin.sha256)&&row.pin.bytes>0&&row.origin_path===row.path);if(row.opaque_existing_body)check("no_opaque_read/"+row.path,row.body_read_by_author===false);}
 check("source_manifest_count",Object.keys(runtime.source_checkout.tracked_inputs).length===518&&eq(runtime.source_checkout.tracked_inputs,native.tracked_inputs)&&runtime.source_checkout.never_remote_get===true);
 for(const [path,r]of Object.entries(native.tracked_inputs))check("source_checkout/"+path,r.git_mode==="100644"&&/^[a-f0-9]{40}$/.test(r.git_blob)&&/^[a-f0-9]{64}$/.test(r.sha256)&&Number.isInteger(r.bytes)&&r.bytes>=0);
 const guardTokens=[
 ['exact625_recovered','parent = prior.recovered(roots["parent"], parent_plan, util, depth + 1)'],
 ['exact_fifth_recovered','fifth = prior.recovered(roots["fifth"], fifth_plan, util, depth + 1)'],
 ['full_shared_trees','subtree_snapshot(snapshots["parent"], "parent_intake") =='],
 ['full624_records','parent_map[old_name] == record and fifth["modules"][old_name] == record'],
 ['native_input_not_relabelled','master["native_input_contract"] == source_plan["native_input"] == contract'],
 ['oldmaster_bindings','master["verified_import_bindings"] == carry'],
 ['full625_records','all(modules[n] == record for n, record in parent_map.items())'],
 ['exact104_records','required["records"][dep] == carry[dep] == parent_map[dep]'],
 ['output_membership','actual_files == expected and actual_directories == expected_directories'],
 ['failed_receipt_preserved','receipt.update(status="failed"'],
 ['profile_before_use','sha(__file__)'],
 ['prevalidation_snapshot','Pre-validation snapshot mismatch: '],
 ['postvalidation_snapshot','Input changed during complete original validation: '],
 ['no_synthetic_master','Synthetic proof master or serial chain is forbidden']];
 for(const [name,token]of guardTokens)check("semantic_guard/"+name,t("adapter").includes(token));
 check("original_validation_parent_path",t("wrapper").includes('"accepted625/intake/parent_intake"')&&t("wrapper").includes('"--parent-intake", str(c["root"] / "accepted625/intake")'));
 check("two_stage_intake",t("wrapper").indexOf('"original-carry624-fifth-validation"')<t("wrapper").indexOf('"fixed-fifth-on-sixth625-append"'));
 check("future_separate_selection",j("consumption_contract").future_result_intake.current_append_selects_this===false&&j("consumption_contract").future_result_intake.source.git_blob===records.future_result_adapter.pin.git_blob);
 check("no_external_or_proof_api",!/urllib|requests\.|https?:\/\/api\.github|subprocess\.(?:run|Popen)/.test(t("adapter"))&&!/\["(?:lean|lean4checker|lake)"/.test(t("wrapper")));
 check("source_only_qualification",api.qualification.includes("No local Python environment")&&j("consumption_contract").performance.startsWith("UNMEASURED"));
 return {schema:"p196.e8-fifth-on-sixth626-author-static-checks.v1",status:checks.every(x=>x.pass)?"PASS_STATIC_SOURCE_CONTROL_API_AND_CHECKOUT":"FAIL",check_count:checks.length,checks,failures:checks.filter(x=>!x.pass),scope:{source_only:true,actual626:null,python_runtime_executed:false,compiler_invocations:0,checker_invocations:0,proof_replay:0,original_requests:0,opaque_reads:0,local_remote_gets:0,ref_actions:0},qualification:"Full source/control identity, semantic guard and exact metadata verification only. No runtime or performance success is inferred."};
}