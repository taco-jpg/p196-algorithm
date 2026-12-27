/* Focused source construction gate only; the actual-data verifier is never invoked. */
function checkA0Full34ActualVerifierSource(input,U){
 const checks=[],need=(p,m)=>{if(!p)throw Error(m);checks.push(m);};
 const same=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const whole=(x,label)=>{need(x&&typeof x.body==="string","Complete body "+label);U.assertIdentity(id(x.body),pin(x.record),label);checks.push("Whole UTF8/Git/SHA "+label);return x.body;};
 need(input.schema==="p196-a0-full34-actual-verifier-source-input-v1","Source input schema");
 need(input.current_execution===null&&input.current_native_originals===null&&input.current_native_acceptance===null,"Current evidence remains unbound");
 need(Object.values(input.actions).every(v=>v===0),"No actual/synthetic current/native/provider/ref/old-suite invocation");
 const baseline=whole(input.baseline.verifier,"099 baseline"),multi=whole(input.baseline.multi_target_pattern,"multi-target donor");
 need(pin(input.baseline.verifier.record).computed_git_blob==="099efa5320f3420e91cf70b6920cb5e64852bdfe","Exact099 baseline");
 need(pin(input.baseline.multi_target_pattern.record).computed_git_blob==="f4a0cf8f302401eff41a40b6c89641f35304584d","Exact multi-target donor");
 whole(input.baseline.template,"old template");whole(input.utility,"byte utility");
 const v=whole(input.candidate.verifier,"full34 verifier"),template=JSON.parse(whole(input.candidate.template,"NULL template")),contract=JSON.parse(whole(input.candidate.contract,"output contract"));
 const idx=JSON.parse(whole(input.component.index,"component index")),files=input.component.files;
 need(Object.keys(files).length===18,"Complete18 producer/helper/source/authority bodies");
 for(const[name,x]of Object.entries(files))whole(x,name);
 const producer=files["a0_full34.py"].body,scope=U.parseLosslessJSON(files["scope.json"].body).value;
 const helper=files["helpers/accepted_next18_parent.py"].body,exporter=files["helpers/export_stage_bytes.py"].body,binding=JSON.parse(files["run-binding.inactive.json"].body);
 U.assertIdentity(pin(files["a0_full34.py"].record),pin(idx.selected.controller),"Selected controller");
 U.assertIdentity(pin(files["scope.json"].record),pin(idx.selected.scope),"Selected scope");
 need(pin(files["a0_full34.py"].record).computed_git_blob==="ca84f90bdde5de381222acac8453315bcfb59194"&&pin(files["scope.json"].record).computed_git_blob==="59c84b3332703973dd03c252a837763a04d724b5","Frozen controller/scope");
 need(pin(files["helpers/accepted_next18_parent.py"].record).computed_git_blob==="23dae717b3a191fb3300581373dd86eb1bbe8087","Frozen parent27 helper");
 same(template.fixed_scope,files["scope.json"],"Template complete fixed scope");
 const inv=JSON.parse(whole(input.complete_inverse,"construction inverse"));
 need(inv.pair_count===3&&inv.pairs.length===3,"Three complete pairs");
 let stages=0;
 for(const pair of inv.pairs){
  whole(pair.before,pair.name+" before");whole(pair.after,pair.name+" after");let text=pair.before.body;
  for(const step of pair.stages){
   U.assertIdentity(id(text),pin(step.before_record),"Stage before");
   need(Number.isSafeInteger(step.offset)&&step.offset>=0&&text.slice(step.offset,step.offset+step.before.length)===step.before,"Positioned forward "+step.label);
   text=text.slice(0,step.offset)+step.after+text.slice(step.offset+step.before.length);
   U.assertIdentity(id(text),pin(step.after_record),"Stage after");stages++;
  }
  need(text===pair.after.body,"Whole forward "+pair.name);
  for(const step of [...pair.stages].reverse()){
   need(text.slice(step.offset,step.offset+step.after.length)===step.after,"Positioned reverse "+step.label);
   text=text.slice(0,step.offset)+step.before+text.slice(step.offset+step.after.length);
  }
  need(text===pair.before.body,"Whole reverse "+pair.name);
 }
 need(stages===inv.stage_count&&stages===inv.position_count&&stages===24,"Exact24 stages/positions");
 same(inv.pairs[0].before,input.baseline.verifier,"Complete099 retained");
 same(inv.pairs[0].after,input.candidate.verifier,"Selected verifier endpoint");
 same(inv.pairs[1].before,input.baseline.template,"Complete old template retained");
 same(inv.pairs[1].after,input.candidate.template,"Selected template endpoint");
 same(inv.pairs[2].after,input.candidate.contract,"Created contract endpoint");
 const block=(s,a,b)=>{const x=s.indexOf(a),y=s.indexOf(b,x);need(x>=0&&y>x,"Source block "+a);return s.slice(x,y);};
 same(block(v,"  const require = ","  require(obj(input)"),block(baseline,"  const require = ","  require(obj(input)"),"Literal byte/lossless/timing/fingerprint primitives");
 same(block(v,"  require(obj(input.raw_files)","  const missingSuccess="),block(baseline,"  require(obj(input.raw_files)","  const missingSuccess="),"Literal canonical original-byte decoder");
 const oldProcess=block(baseline,"  function checkProcess(","  function printed(").replace('name==="03-audit"?60:1800','byStage[name].kind==="audit"?60:1800');
 same(block(v,"  function checkProcess(","  function printed("),oldProcess,"Strict process primitive only adapts two audit names");
 const compiled=Function(v+";return verifyA0Full34Actual;");
 need(typeof compiled()==="function","Syntax construction only, no actual verifier invocation");
 need(!/\b(?:fetch|execSync|spawnSync|readFileSync|writeFileSync)\s*\(/.test(v),"Pure data checker has no provider/native/file I/O");
 const externals=["host_controller_record","host_run_binding_record","host_source_review","host_actual_output_review","original_job_log_record","decoder_record","source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","runner_temp","os_defpath","root_component_binding","effective_component_binding","raw_file_records","terminal_outcome","accepted_next18_expected","accepted_next18_original_acceptance"];
 same(Object.keys(template.external_expected),externals,"Exact21 mandatory external inputs");
 need(Object.values(template.external_expected).every(x=>x===null)&&Object.keys(template.raw_files).length===0,"All current values NULL, no current fixture");
 same(contract.external_expected_fields,externals,"Contract/template external fields");
 need(contract.separate_current_binding_originals.count===2&&contract.separate_current_binding_originals.outside_native49===true&&contract.separate_current_binding_originals.future_host_export_prefix===null&&contract.separate_current_binding_originals.future_host_export_schema===null,"Two bindings remain outside49; no guessed host framing");

 const names=["compiler-before-native"],stageRows=[];
 for(let t=0;t<scope.targets.length;t++)for(let k=0;k<3;k++){
  const kind=["compile","replay","audit"][k],number=3*t+k+1,name=String(number).padStart(2,"0")+"-"+kind;
  stageRows.push({name,number,kind,module:scope.targets[t].module,full_interface_count:kind==="audit"?1:null});names.push(name);
 }
 names.push("compiler-after-native");
 const raw=["full34-parent27-validation.json"];
 for(const n of names){
  for(const tail of["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+n+"/"+tail);
  if(n.startsWith("compiler-"))raw.push(n+".json");else raw.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
 }
 raw.push("full34-acceptance.json","attempt-result.json");
 need(raw.length===49&&new Set(raw).size===49,"Exact49 unique original paths");
 same(contract.native_success_originals,raw,"Literal contract49");
 same(contract.native_stage_order,stageRows,"Six-stage order and one full17 endpoint per audit");
 same(contract.native_success_file_count,49,"Raw49 count");
 const frames=[...exporter.matchAll(/print\("([A-Z0-9_]+) /g)].map(m=>m[1]);
 same(contract.native_export.frames,frames,"Literal raw exporter frames");
 need(contract.native_export.prefix==="ORIGINAL18_NATIVE_RAW"&&contract.native_export.chunk_raw_bytes===scope.exporter_limits.raw_export_chunk_bytes&&scope.exporter_limits.raw_export_chunk_bytes===32768,"Unchanged32KiB framing");
 need(producer.includes('for row in self.scope["targets"]:')&&producer.includes('for kind in ("compile", "replay", "audit"):')&&producer.includes('self.export("stage", name)'),"All attempted triples exported");
 for(const n of["full34-parent27-validation.json","full34-acceptance.json","attempt-result.json"])need(producer.includes('self.export("required", "'+n+'")'),"Literal extra original "+n);
 need(producer.includes('self.observed_compiler("before-native")')&&producer.includes('self.observed_compiler("after-native")'),"Both full compiler observations");
 need(!producer.includes('write_json(self.evidence / "retained302-validation.json"')&&!producer.includes('write_json(self.evidence / "continuation-acceptance.json"'),"No invented optional baseline files");
 same(scope.targets.map(r=>r.full_statements.map(s=>s.explicit_arguments)),[[17],[17]],"Complete full17+17");
 for(const row of scope.targets){
  const source=files[row.source.path].body,audit=files[row.audit.path].body;
  U.assertIdentity(id(source),pin(row.source),"Selected source");U.assertIdentity(id(audit),pin(row.audit),"Full audit");
  need(row.full_statements.length===1&&row.endpoints.length===1&&row.full_statements[0].argument_names.length===17,"Complete17-argument endpoint "+row.module);
  const statement=row.full_statements[0];
  need(source.includes(statement.public_header+" := by")&&audit.includes(statement.full_header+statement.header_delimiter)&&audit.split(statement.full_call).length===2,"Literal existing full type/call "+row.module);
  need(audit.includes("#print axioms "+row.endpoints[0])&&source.includes("#print axioms "+row.endpoints[0].split(".").pop()),"Source/audit endpoint print "+row.module);
 }
 same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Finite group1200");
 need(scope.native_prior_debits.wall_seconds===0&&scope.native_prior_debits.cpu_seconds===0&&scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&scope.limits.virtual_memory_bytes===8589934592,"Zero prior current attempts; recorded1800/8GiB");
 for(const n of["root","peer","acceptance","raw_index"])whole(input.accepted_history[n],"Saved349 "+n);
 const historical=U.parseLosslessJSON(input.accepted_history.acceptance.body).value,oldIndex=JSON.parse(input.accepted_history.raw_index.body),req=scope.accepted_next18_requirement,bound=req.bound_parent;
 U.assertIdentity(pin(input.accepted_history.acceptance.record),pin(req.actual_acceptance),"Exact714d acceptance");
 U.assertIdentity(pin(input.accepted_history.root.record),pin(req.actual_root_admission),"Exact3d16 Root admission");
 U.assertIdentity(pin(input.accepted_history.peer.record),pin(req.actual_independent_review),"Exactaf055 peer");
 need(historical.status==="A0_NEXT_ONE_MODULE_TWO_FULL_ENDPOINTS18_ACCEPTED"&&historical.final_context_objects===27&&historical.final_context_files===66,"Existing admitted349 context");
 need(Object.keys(historical.final_context_records).length===66&&Object.keys(historical.final_context_records).filter(p=>p.endsWith(".olean")).length===27,"Original27/66 epoch");
 need(oldIndex.native_files.length===31&&req.raw_members.length===31,"31 historical native rows");
 same(oldIndex.native_files.map(r=>r.member).sort(),[...req.raw_members].sort(),"Old31 bijection");
 for(const r of oldIndex.native_files)U.assertIdentity(pin(r.record),pin(bound.evidence_members[req.raw_prefix+"/"+r.member].record),"Old31 pin "+r.member);
 checks.push("All31 exact historical byte identities retained without native re-review");
 same(contract.accepted_parent.original_acceptance,input.accepted_history.acceptance.record,"Contract original receipt identity");

 const fields=text=>new Set([...text.matchAll(/"([A-Za-z_][A-Za-z0-9_]*)":/g)].map(m=>m[1]));
 const parentFields=fields(block(producer,'g.write_json(self.evidence / "full34-parent27-validation.json"','self.export("required", "full34-parent27-validation.json")'));
 const acceptanceFields=fields(block(producer,"        receipt = {",'        g.write_json(self.evidence / "full34-acceptance.json"'));
 const attemptFields=fields(block(producer,"        result = {",'        g.write_json(self.evidence / "attempt-result.json"'));
 const restoreFields=fields(helper.slice(helper.indexOf('    return {"schema": "p196-full34-accepted-next18-parent27-validation-v1"')));
 const verifyReadKeys=(prefix,allowed,source=v)=>{const re=new RegExp("(?<![.A-Za-z0-9_])"+prefix+"\\.([A-Za-z_][A-Za-z0-9_]*)","g");for(const name of new Set([...source.matchAll(re)].map(m=>m[1])))need(allowed.has(name),"Actual emitted field "+prefix+"."+name);};
 verifyReadKeys("parent",parentFields);verifyReadKeys("restored",restoreFields);verifyReadKeys("attempt",attemptFields);
 verifyReadKeys("a",acceptanceFields,v.slice(v.indexOf('  const a=needJSON("full34-acceptance.json")')));
 verifyReadKeys("root",new Set(Object.keys(binding)));verifyReadKeys("binding",new Set(Object.keys(binding)));
 verifyReadKeys("acceptedNext18",new Set(Object.keys(bound)));verifyReadKeys("requirement",new Set(Object.keys(req)));
 verifyReadKeys("originalNext18",new Set(Object.keys(historical)));
 verifyReadKeys("originalNext18Module",new Set(Object.keys(historical.fresh_modules[req.core.module])));
 verifyReadKeys("knownA0",new Set(Object.keys(req.known_a0)));
 const critical=[
 'same(acceptedNext18,requirement.bound_parent','same(root.compact_parent,requirement.bound_compact_parent',
 'keys(binding,Object.keys(root)','Only actual materialization path substitution:',
 'expectedSuccess.length===49','keys(input.raw_files,Object.keys(e.raw_file_records)',
 'pinned(item.record,e.raw_file_records[name]','U.parseLosslessJSON(U.utf8Decode(bytes))',
 'same(start.command,commands[name]','start.virtual_memory_bytes===8589934592',
 'same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity',
 'same(r.direct_dependency_objects[dep],r.context_before[dep.replace',
 'same(r.context_before,epoch','keys(after,[...Object.keys(epoch),path]','same(r.context_after,epoch',
 'same(restored.original_final27_context,originalNext18.final_context_records',
 'same(restored.original_a0_final26_context,originalNext18.accepted_a0_validation.original_final26_context',
 'pinned(baseEpoch[path],old','same(baseEpoch[path],rec','same(restored.new_parent27_context_epoch,baseEpoch',
 'same(restored.original_next18_object,originalNext18Module.object',
 'keys(restored.original_raw31_records,Object.keys(acceptedNext18Raw)',
 'same(fresh.full_statements,row.full_statements','same(fresh.observed_axioms,stages[auditName].observed_axioms',
 'attempted.length===6','keys(observedCompilers,["before-native","after-native"]',
 'attempt.raw_export_errors.length===0','canonical_ledger_entries_added:0',
 'full_component_admission:false','full_host_or_archive_admission:false'
 ];
 for(const token of critical)need(v.includes(token),"Required current-data gate "+token);
 need(v.includes('same(targets.map(r=>r.module),["P196.Direct196Overflow.AZeroMinimumWidthResidue","P196.Direct196Overflow.AZeroMinimumWidthPalindromic"]'),"Fixed consumer order and first-object dependency");
 need(!/\bacceptedA0\b|\boriginalA0\b|\bobjectPin\b/.test(v),"No stale one-target aliases");
 need(contract.validation_boundary.actual_or_synthetic_current_verifier_invocations===0&&contract.validation_boundary.current_execution===null&&contract.validation_boundary.current_originals===null,"No current run claim");
 return {schema:"p196-a0-full34-actual-verifier-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_CURRENT_ACTUAL_OR_SYNTHETIC_INVOCATION",checks:checks.length,items:checks,
 selected_verifier:pin(input.candidate.verifier.record),template:pin(input.candidate.template.record),contract:pin(input.candidate.contract.record),
 inverse:{pairs:3,stages,positions:stages},native_originals:49,separate_current_bindings:2,modules:2,endpoints:2,arguments:34,native_stages:6,
 context:{parent_objects:27,parent_files:66,initial_files:70,final_objects:29,final_files:72},
 syntax_only:true,actual_verifier_invocations:0,synthetic_current_fixtures:0,old_suites_rerun:0,native_processes:0,provider_requests:0,ref_actions:0};
}
