/* Independent source/interface checks only. No selected actual reader, fixed-authority
   reader, decoder, native tool, fixture, provider or historical source gate is invoked. */
function reviewActual196LastOneNativeControlsSource(input,U) {
  const checks=[];
  const check=(ok,label)=>{if(!ok)throw Error(label);checks.push({label,status:"PASS"});};
  const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  const same=(a,b,label)=>check(eq(a,b),label);
  const hash=s=>U.rawIdentity(U.utf8Encode(s,16777216));
  const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const identity=(a,b,label)=>{U.assertIdentity(norm(a),norm(b),label);check(true,label);};
  const body=role=>{const k=input.roles[role];check(typeof k==="string"&&own(input.pool,k),"Whole source role "+role);return input.pool[k].body;};
  const rec=role=>input.pool[input.roles[role]].record;
  const json=role=>JSON.parse(body(role));
  const has=(s,part,label)=>check(s.includes(part),label);
  const seteq=(a,b,label)=>same([...a].sort(),[...b].sort(),label);
  check(input.schema==="p196-strip-last1-native-actual-controls-independent-source-input-v1","Exact independent source input schema");
  check(input.current_execution===null&&input.current_originals===null,"Current execution and originals remain unbound");
  for(const [k,w]of Object.entries(input.pool)){identity(hash(w.body),w.record,"Complete whole source "+k);check(k===w.record.computed_git_blob,"Pool identity key "+k);}
  check(Object.keys(input.roles).length===22&&Object.keys(input.pool).length===22,"Exact22 source roles and complete bodies");
  const r=body("reader"),t=json("template"),c=json("contract"),recipe=json("recipe"),inv=json("inverse");
  const s=json("native_scope"),inactive=json("native_inactive"),api=json("native_api"),n=body("native_controller"),h=body("native_helper"),g=body("native_gate");
  const host=body("host_controller"),hostSpec=json("host_spec"),hostAPI=json("host_api");
  const fixed={reader:"31695476311a5b74fef74067fe6604b6be8eb070",template:"6d7241602b371fc59f0818560806a3b01546baa8",contract:"4ea7b22c62520954c2aa00e239985b4c2cf52491",recipe:"e53c37d4d3171d932d9d274d005bba4136be944e",native_controller:"1abc9365ef175eaecf4037e65558a28f0d5900c7",native_scope:"63e313bab947d0d8f40047ca36205fc5c691e192",native_inactive:"a491117bd2acd4dbc62238e81d1560a3e3038174",native_helper:"aaa5b55c042b19f8e49ade8067be4a8bc29e91fd",source:"4dc4fec98b0b7776a426afaec55d3047883ed44a",audit:"7bce6088a565365d6685945c2973455cf070bc16"};
  for(const[k,v]of Object.entries(fixed))check(input.roles[k]===v,"Literal selected source "+k);
  identity(c.native_verifier,rec("reader"),"Contract selected reader");identity(c.input_template,rec("template"),"Contract selected template");
  identity(recipe.native_verifier,rec("reader"),"Recipe selected reader");identity(recipe.template,rec("template"),"Recipe selected template");
  for(const[role,key]of [["native_controller","controller"],["native_scope","scope"],["native_inactive","inactive"],["native_helper","parent_helper"],["source","source"],["audit","audit"]])identity(c.producer.selected[key],rec(role),"Contract frozen native producer "+key);
  identity(t.fixed_scope.record,rec("native_scope"),"Template fixed complete scope identity");same(t.fixed_scope.body,body("native_scope"),"Template whole fixed scope bytes");
  identity(t.fixed_binding_template.record,rec("native_inactive"),"Template inactive identity");same(t.fixed_binding_template.body,body("native_inactive"),"Template inactive whole bytes");
  identity(t.fixed_handoff.record,rec("handoff"),"Template fixed handoff identity");same(t.fixed_handoff.body,body("handoff"),"Template complete handoff body");
  const external=["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","host_input_validation_original","current_carrier_expected","materialization_paths","raw_file_records"];
  seteq(Object.keys(t.external_expected),external,"Exactly22 external inputs");
  check(external.every(k=>t.external_expected[k]===null)&&t.raw_files===null,"All22 current externals and raw files NULL");
  same(c.current_external_fields,external,"Contract same22 external field order");same(recipe.external_expected,t.external_expected,"Recipe unchanged NULL external set");
  check(!own(t.external_expected,"foundation_copy_receipt_original"),"No obsolete Foundation-copy external");
  has(r,'keys(binding,["schema","state","supplier_mode"',"Reader exact current component binding key guard");
  const bindingMatch=r.match(/keys\(binding,(\[[^\n]*?\]),"Exact24 native binding fields"\)/);
  check(!!bindingMatch,"Exact24 binding guard present");
  const bindingFields=JSON.parse(bindingMatch[1]);
  seteq(bindingFields,Object.keys(inactive),"Reader binding24 equals literal inactive producer");
  same(bindingFields,c.separate_host_output.binding_keys,"Contract literal binding24");
  check(bindingFields.length===24,"Binding contains24 fields");
  has(host,'"workflow_name":self.spec["workflow"]["name"],"job_name":self.spec["workflow"]["job_key"]',"Outer component job_name comes from workflow key");
  has(n,'os.environ.get("GITHUB_JOB") == binding["job_name"]',"Native job key is checked against GITHUB_JOB");
  has(r,'for(const k of [...execution,"workflow_name","job_name"])same(binding[k],e[k],"Current binding/external "+k)',"Reader workflow-key job_name external join");
  has(r,'host_run_binding_record:pin(e.host_run_binding_record)',"Outer activation identity remains separately reported");
  has(r,'component_binding_original_record:pin(e.component_binding_original.record)',"Current component original has distinct identity");
  check(!r.includes('pin(e.host_run_binding_record),pin(e.component_binding_original.record)')&&!r.includes('same(e.host_run_binding_record,e.component_binding_original.record'),"No activation/component identity conflation");
  const row=s.targets[0],statement=row.full_statements[0];
  check(s.targets.length===1&&row.full_statements.length===1&&statement.explicit_arguments===5,"One exact full5 fresh target");
  same(statement.argument_names,["t","d","L","hc","hL"],"Complete five argument order");
  same(row.imports,["P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction"],"Only accepted generic direct dependency");
  check(body("source").split(statement.public_header+" := by").length-1===1,"Exact public full5 header in source");
  check(body("audit").split(statement.full_block).length-1===1,"Exact full5 imported audit block");
  check(body("audit").split(statement.full_call).length-1===1,"Exact full5 fully qualified caller");
  for(const k of ["source_axiom_endpoints","audit_axiom_endpoints"])same(row[k],row.endpoints,"Full queried endpoint "+k);
  has(body("source"),"#print axioms "+row.endpoints[0],"Source really prints queried endpoint");
  has(body("audit"),"#print axioms "+row.endpoints[0],"Audit really prints queried endpoint");
  same(c.native_output.targets,s.targets,"Contract retains complete literal target records");
  same(c.native_output.counts,s.counts,"Contract native count map");
  same(s.counts,{fresh_modules:1,new_full_endpoints:1,explicit_arguments:5,source_compiles:1,same_object_replays:1,full_audit_files:1,native_stages:3,retained_parent_objects:3,retained_parent_context_files:8,new_fixed_source_audit_files:2,initial_context_objects:3,initial_context_files:10,final_context_objects:4,final_context_files:11,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:5,supplemental_explicit_arguments:0,full_audit_examples:1},"Exact native3/8 to3/10 to4/11 scope");
  check(s.direct_input_paths.length===13&&new Set(s.direct_input_paths).size===13,"Exactly13 direct input paths");
  const vmatch=r.match(/keys\(validation,(\[[^\n]*?\]),"Exact37 direct accepted395 input-validation fields"\)/);
  check(!!vmatch,"Reader exact37 validation guard");const validationFields=JSON.parse(vmatch[1]);
  same(validationFields,s.host_input_validation_contract.required_fields,"Reader current37 equals native helper contract");
  same(c.separate_host_output.validation.required_fields,validationFields,"Output contract exact same37 fields");
  for(const field of validationFields)check(host.includes('"'+field+'"'),"Current outer writer carries validation field "+field);
  const pmatch=r.match(/keys\(parent,(\[[^\n]*?\]),"Exact27 parent-validation fields"\)/);
  check(!!pmatch,"Reader exact27 native parent guard");
  const parentFields=JSON.parse(pmatch[1]);
  const returnedHelper=h.slice(h.lastIndexOf('return {"schema": "p196-actual196-last1-accepted395-parent-validation-v1"'));
  const helperKeys=[...returnedHelper.matchAll(/"([^"]+)"\s*:/g)].map(m=>m[1]);
  seteq(parentFields,[...helperKeys,"initial_context_records","new_source_audit_files","current_carrier_record"],"Reader parent27 equals helper literal return plus producer update");
  has(r,'same(validation.accepted395_execution,accepted395.root.execution',"Historical395 identity distinct from physical parent");
  has(r,'same(parent.current_physical_parent_execution,validation.parent_execution',"Native restored parent joins physical execution separately");
  has(r,'pinned(binding.current_carrier_record,e.current_carrier_expected',"Physical carrier is externally bound");
  check(!r.includes('pinned(binding.current_carrier_record,parent395.historical_primary')&&!r.includes('same(binding.current_carrier_record,parent395.historical_primary'),"No old395 archive equality imposed on physical carrier");
  has(r,'same(validation.original_stage03_context,accepted395.originalContext',"Preserve original395 epoch in host validation");
  has(r,'same(parent.original_stage03_context,accepted395.originalContext',"Preserve original395 epoch in native validation");
  has(r,'same(projection(validation.accepted_context),accepted395.acceptedContext',"Use normalized accepted byte projection only");
  has(r,'same(parent.initial_context_records,initial',"Initial epoch joins native receipt to first new stage");
  has(r,'require(!own(epoch,path),"New compilation cannot overwrite an accepted object")',"Fresh compile cannot overwrite accepted object");
  has(r,'same(r.context_after,epoch,"Same complete object/context epoch through "+name)',"Replay and imported audit preserve full epoch");
  has(r,'same(finalEpoch[path],baseEpoch[path],"Final accepted parent epoch unchanged "+path)',"Final retained eight-file epoch is immutable");
  const expected=["accepted395-parent-validation.json"];
  for(const name of ["compiler-before-native","01-compile","02-replay","03-audit","compiler-after-native"]){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+name+"/"+tail);
    if(name.startsWith("compiler-"))expected.push(name+".json");else expected.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
  }
  expected.push("actual196-last1-acceptance.json","attempt-result.json");
  seteq(c.native_output.native_success_members,expected,"Exact31 original native member map");
  check(expected.length===31&&new Set(expected).size===31,"31 unique originals");
  same(c.native_output.stage_names,["01-compile","02-replay","03-audit"],"Fresh three-stage numbering");
  same(c.native_output.compiler_observations,["before-native","after-native"],"Both compiler observations");
  same(c.separate_host_output.members,["receipts/current-component-binding.json","receipts/host-accepted395-input-validation.json"],"Two separate current originals");
  check(c.separate_host_output.prefix==="ACTUAL196_LAST1_HOST_BINDING"&&c.separate_host_output.first_transfer_id===9600000000&&c.separate_host_output.maximum_files===2&&c.separate_host_output.native_raw_members_added===0,"Separate protocol literal and outside native31");
  check(c.separate_host_output.per_file_bytes===1048576&&c.separate_host_output.total_original_bytes===2097152&&c.separate_host_output.console_bytes===4194304&&c.separate_host_output.chunk_raw_bytes===12288&&c.separate_host_output.chunk_base64_bytes===16384&&c.separate_host_output.wall_seconds===20,"Finite separate-original export bounds");
  has(body("native_exporter"),"ORIGINAL18_NATIVE_RAW","Unchanged generic native exporter namespace");
  same(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Cumulative1200 caps");
  same(s.prior_native_costs,{attempts:4,wall_seconds:231,cpu_seconds:157},"Exact conservative4/231/157 ancestry prior");
  check(1200-231===969&&1200-157===1043,"Exact available969wall/1043CPU");
  check(s.limits.virtual_memory_bytes===8589934592&&s.limits.one_cpu===true&&s.limits.threads===1&&s.limits.default_stack_unchanged===true,"8GiB oneCPU j1 default stack");
  has(r,'scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800',"Recorded old1800 limits preserved");
  has(r,'if(atAcceptance){between(r.current_wall_seconds,0,availableGroupWall',"Success enforces strict prior-inclusive wall bound");
  has(r,'between(r.current_measured_child_cpu_seconds,0,availableGroupCPU',"Success enforces prior-inclusive measured child CPU bound");
  has(r,'byStage[name].kind==="audit"?60:1800',"Audit60 remains literal");
  has(r,'min','Reader strict timeout minimum'); 
  has(n,'caps["wall_seconds"] - prior["wall_seconds"]',"Producer subtracts prior wall");
  has(n,'caps["cpu_seconds"] - prior["cpu_seconds"]',"Producer subtracts prior CPU");
  has(r,'same(r.continuation395_native_history,history395',"New distinct395 history preserved");
  has(r,'r.full28_native_costs_included===false',"Full28 cost is excluded");
  same(s.allowed_axioms,["Classical.choice","Quot.sound","propext"],"Standard axioms only");
  for(const fragment of [
    'require(!own(out,m[1]),"Duplicate axiom endpoint")',
    'keys(out,row.endpoints,"Exactly the qualified actual196 target endpoint")',
    'list.every(x=>scope.allowed_axioms.includes(x))',
    'r.observed_axioms===null,"Kernel replay does not fabricate axiom prints"',
    'same(stages[String(sr.number-2).padStart(2,"0")+"-compile"].observed_axioms,r.observed_axioms',
    'same(fresh.source_observed_axioms,stages["01-compile"].observed_axioms',
    'same(fresh.observed_axioms,stages[auditName].observed_axioms'
  ])has(r,fragment,"Exact source/replay/audit axiom guard: "+fragment.slice(0,75));
  const nativeGuardFragments=[
    'keys(input.raw_files,Object.keys(e.raw_file_records)',
    'U.assertIdentity(U.rawIdentity(bytes),p,name+" exact original bytes")',
    'U.parseLosslessJSON(U.utf8Decode(bytes))',
    'part.offset===offset',
    'p.bytes<=max',
    'same(start.command,commands[name]',
    'env.LEAN_PATH===cwd && env.LEAN_SYSROOT===runtime+"/runtime/toolchain"',
    'env.PATH===runtime+"/runtime/toolchain/bin:"+e.os_defpath',
    'p.returncode===0 && p.timed_out===false && p.interrupted_signal===null',
    'p.stream_limit_exceeded===false && p.raw_streams_complete===true',
    'p.residual_group_after_leader_exit===false && p.cleanup_error===null && p.failure===null',
    'c.lean_identity.sha256===scope.runtime.lean_sha256',
    'same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity',
    'same(r.process,p,"Embedded/separate original process',
    'pinned(ref.record,rawPin("stage-results/"+name+".json")'
  ];
  for(const fragment of nativeGuardFragments)has(r.replace(/\s+/g,""),fragment.replace(/\s+/g,""),"Literal original/process guard: "+fragment.slice(0,70));
  const failureAt=r.indexOf('if(e.terminal_outcome==="FAILURE"){'),successAt=r.indexOf('require(haveParent&&attempted.length===3'),successReturn=r.indexOf('status:"MATCHED_ACTUAL196_LAST1_ORIGINALS_PENDING_ROOT_HOST_ADMISSION"');
  check(failureAt>0&&successAt>failureAt&&successReturn>successAt,"Failure return precedes independent strict success branch");
  const fb=r.slice(failureAt,successAt);
  has(fb,'status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"',"Failure classification explicitly no new admission");
  has(fb,'full_component_admission:false',"Failure cannot confer component admission");
  has(fb,'diagnostic_accepted_fresh_modules:attempt.accepted_fresh_modules',"Even completed triple remains diagnostic on terminal failure");
  has(r,'if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0',"Success needs all exact31 originals");
  has(r,'same(attempted,stageNames.slice(0,attempted.length)',"Only contiguous attempted native prefix");
  has(r,'r.process===null&&r.context_after===null',"Failed process keeps original NULL tuple/post-context");
  has(r,'keys(observedCompilers,["before-native","after-native"]',"Success requires both real compiler originals");
  has(r,'attempt.failure===null&&attempt.last_started_stage==="compiler-after-native"&&attempt.raw_export_errors.length===0',"Success requires clean final attempt/export");
  has(r,'host_custody_or_archive_authenticated_by_this_verifier:false',"Native reader does not claim outer archive custody");
  has(r,'full_host_or_archive_admission:false',"Matched originals still need Root/independent host admission");
  has(r,'return JSON.parse(w.body);',"Authored tagged authorities parse only after byte authentication");
  has(r,'const originalStage03=hashText(',"Genuine historical stage remains losslessly parsed original");
  has(r,'const attempt=hashText(input.fixed_original395_attempt.body',"Genuine historical attempt remains losslessly parsed original");
  const commonDonor=inv.pairs.find(p=>p.name==="ActualVerifier.js").before.body;
  for(const bounds of [['  const numericLexeme = x => {','  require(obj(input)'],['  function checkProcess(name, requirePass) {','  function printed(name,row) {']]){
    const oldStart=commonDonor.indexOf(bounds[0]),newStart=r.indexOf(bounds[0]);
    if(bounds[0].includes("numericLexeme")){
      const oldEnd=commonDonor.indexOf('require(obj(input)',oldStart),newEnd=r.indexOf('require(obj(input)',newStart);
      same(commonDonor.slice(oldStart,oldEnd).trim(),r.slice(newStart,newEnd).trim(),"Lossless rational/fingerprint primitives literal from reviewed donor");
    }else{
      same(commonDonor.slice(oldStart,commonDonor.indexOf(bounds[1],oldStart)),r.slice(newStart,r.indexOf(bounds[1],newStart)),"Process/command/resource/stream reader literal from reviewed donor");
    }
  }
  let stageCount=0,positions=0;
  for(const pair of inv.pairs){
    identity(hash(pair.before.body),pair.before.record,"Inverse before whole "+pair.name);
    identity(hash(pair.after.body),pair.after.record,"Inverse after whole "+pair.name);
    let current=pair.before.body;
    for(const st of pair.stages){
      identity(hash(current),st.before,"Positioned before "+pair.name+" / "+st.label);
      const spans=[...st.spans].sort((a,b)=>a.position-b.position);let edge=0;
      for(const x of spans){check(Number.isSafeInteger(x.position)&&x.position>=edge&&current.slice(x.position,x.position+x.old_text.length)===x.old_text,"Exact nonoverlapping span "+pair.name+" / "+st.label);if(own(x,"byte_offset"))check(U.utf8Encode(current.slice(0,x.position),16777216).length===x.byte_offset,"Exact UTF8 offset "+pair.name+" / "+st.label);edge=x.position+x.old_text.length;}
      let after=current;for(const x of [...spans].reverse())after=after.slice(0,x.position)+x.new_text+after.slice(x.position+x.old_text.length);
      identity(hash(after),st.after,"Positioned after "+pair.name+" / "+st.label);
      let reverse=after,delta=0;const reverseSpans=spans.map(x=>{const out={position:x.position+delta,old_text:x.new_text,new_text:x.old_text};delta+=x.new_text.length-x.old_text.length;return out;});
      for(const x of reverseSpans.reverse()){check(reverse.slice(x.position,x.position+x.old_text.length)===x.old_text,"Inverse exact inserted span "+pair.name);reverse=reverse.slice(0,x.position)+x.new_text+reverse.slice(x.position+x.old_text.length);}
      same(reverse,current,"Lossless reverse "+pair.name+" / "+st.label);current=after;stageCount++;positions+=spans.length;
    }
    same(current,pair.after.body,"Complete whole-file inverse chain "+pair.name);
  }
  same([inv.pair_count,inv.stage_count,inv.position_count],[6,37,40],"Declared complete inverse counts");same([inv.pairs.length,stageCount,positions],[6,37,40],"Actual complete inverse counts");
  for(const[name,role]of [["ActualVerifier.js","reader"],["InputTemplate.json","template"],["OutputContract.json","contract"],["Recipe.json","recipe"]])same(inv.pairs.find(p=>p.name===name).after.body,body(role),"Inverse selected final body "+name);
  check(inv.prepared_history_qualification.includes("never actual readers"),"Prepared unselected bridge history qualified");
  const author=json("author");
  check(author.source_gate.passed_checks===2451&&author.source_gate.selected_checker_invocations===1,"Original author2451 authenticated, not rerun");
  same(input.manual_review.operations,{actual_reader:0,fixed_authority_reader:0,fixture:0,decoder:0,native:0,provider:0,original_acquisition:0,old_author_gate:0,ref:0},"Review operations remain source-only");
  return {schema:"p196-strip-last1-native-actual-controls-independent-source-checks-v1",status:"PASS_SOURCE_INTERFACE_REVIEW_NO_SELECTED_CORRECTION",checks,check_count:checks.length,selected:Object.fromEntries(Object.keys(fixed).map(k=>[k,rec(k)])),inverse:{pairs:6,stages:37,positions:40},scope:{fresh_modules:1,full_endpoints:1,explicit_arguments:5,native_stages:3,native_originals:31,separate_host_originals:2,external_fields:22,accepted_context:[3,8],initial_context:[3,10],final_context:[4,11],prior:[4,231,157],caps:[1200,1200]},operations:input.manual_review.operations,current_execution:null,current_originals:null};
}
