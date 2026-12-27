/* Source-only construction review; no actual reader or decoder is invoked. */
function checkFoundationHighRay28NativeActualSource(input,U){
  const checks=[];
  function check(value,label){if(!value)throw Object.assign(new Error(label),{completed_checks:checks.length});checks.push(label);}
  function same(a,b,label){check(U.equalLosslessValues(a,b),label);}
  function pin(r){
    check(!!r&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256),"Complete source byte record");
    const g=r.computed_git_blob||r.git_blob;check(/^[0-9a-f]{40}$/.test(g),"Complete source Git record");
    if(r.computed_git_blob&&r.git_blob)check(r.computed_git_blob===r.git_blob,"No conflicting source Git aliases");
    return {bytes:r.bytes,sha256:r.sha256,computed_git_blob:g};
  }
  function auth(w,label){
    check(!!w&&typeof w.body==="string",label+" complete body");
    U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes)),pin(w.record),label);
    checks.push(label+" exact whole-byte identity");return w.body;
  }
  function eqPin(a,b,label){U.assertIdentity(pin(a),pin(b),label);checks.push(label);}
  function has(text,fragment,label){check(text.includes(fragment),label);}
  function absent(text,fragment,label){check(!text.includes(fragment),label);}
  function section(text,a,b,label){
    const i=text.indexOf(a);check(i>=0,label+" start");
    const j=text.indexOf(b,i+a.length);check(j>i,label+" end");return text.slice(i,j);
  }
  const expectedExternal=["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","foundation_copy_original","current_carrier_expected","materialization_paths","raw_file_records"];
  check(input.schema==="p196-foundation-high-ray28-native-actual-source-input-v1","Selected whole source input schema");
  const reader=auth(input.selected.verifier,"Selected actual reader");
  const templateBody=auth(input.selected.template,"Selected NULL template"),template=JSON.parse(templateBody);
  const contract=JSON.parse(auth(input.selected.contract,"Selected output contract"));
  const recipe=JSON.parse(auth(input.selected.recipe,"Selected genuine-only recipe"));
  const inverse=JSON.parse(auth(input.inverse,"Complete full inverse"));
  const baseline=auth(input.baseline.reader,"Literal Foundation-only native-reader donor");
  const baselineTemplate=JSON.parse(auth(input.baseline.template,"Literal Foundation-only input donor"));
  auth(input.utility,"Complete byte utility");
  same(input.current_execution,null,"Current execution remains NULL");
  same(input.current_raw_files,null,"Current raw originals remain NULL");
  same(input.current_bindings,null,"Current binding originals remain NULL");
  same(input.current_admission,null,"No current native admission");
  for(const[k,v]of Object.entries(input.operation_counts))check(v===0,"No prior invocation in construction input: "+k);
  check(input.authorship.author==="ZeroGapReview"&&input.authorship.disclosure.includes("source authoring"),"Author and infrastructure role disclosed");
  const index=JSON.parse(auth(input.producer.index,"Exact component author index"));
  const api=JSON.parse(auth(input.producer.api,"Literal component API"));
  const output=JSON.parse(auth(input.producer.output_contract,"Literal native49 output contract"));
  const typed=JSON.parse(auth(input.producer.typed_closure,"Complete typed source closure"));
  const files=input.producer.files;
  same(Object.keys(files).sort(),index.runtime_files.map(r=>r.path).sort(),"Complete16 runtime file map equals component index");
  check(index.runtime_file_count===16&&Object.keys(files).length===16,"Exactly16 complete producer runtime bodies");
  for(const row of index.runtime_files){auth(files[row.path],"Producer "+row.path);eqPin(files[row.path].record,row.record,"Index runtime identity "+row.path);}
  const producer=files["foundation_high_ray28.py"].body;
  const engine=files["helpers/standalone_gate.py"].body;
  const exporter=files["helpers/export_stage_bytes.py"].body;
  const scope=JSON.parse(files["scope.json"].body),inactive=JSON.parse(files["run-binding.inactive.json"].body);
  eqPin(index.selected.controller,files["foundation_high_ray28.py"].record,"Selected native controller");
  eqPin(index.selected.scope,files["scope.json"].record,"Selected native scope");
  eqPin(index.selected.inactive,files["run-binding.inactive.json"].record,"Selected native inactive binding");
  check(pin(files["foundation_high_ray28.py"].record).computed_git_blob==="97d26360f6dff4a2b0aa0c25a5feabac55300c01","Literal97d263 producer");
  check(pin(files["scope.json"].record).computed_git_blob==="29da16565a641849f1e1d11c101d4722abe45d04","Literal29da scope");
  check(pin(files["run-binding.inactive.json"].record).computed_git_blob==="8426941efc7459f40fd5f9c1f4159f53be9ec0d2","Literal8426 inactive binding");
  check(pin(files["helpers/standalone_gate.py"].record).computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","Unchanged strict engine");
  check(pin(files["helpers/export_stage_bytes.py"].record).computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91","Unchanged native raw exporter");
  check(inverse.schema==="p196-foundation-high-ray28-native-actual-full-inverse-v1","Full inverse schema");
  check(inverse.pairs.length===4&&inverse.counts.pairs===4,"Exactly four source pairs");
  let stageCount=0,positionCount=0;
  for(const[g,w]of Object.entries(inverse.pool)){auth(w,"Inverse pooled body "+g);check(pin(w.record).computed_git_blob===g,"Inverse pool key is exact identity");}
  for(const pair of inverse.pairs){
    const b=pin(pair.before_record),a=pin(pair.after_record);
    check(!!inverse.pool[b.computed_git_blob]&&!!inverse.pool[a.computed_git_blob],"Both full endpoint bodies retained: "+pair.role);
    let current=inverse.pool[b.computed_git_blob].body;
    for(const stage of pair.stages){
      stageCount++;
      eqPin(U.rawIdentity(U.utf8Encode(current)),stage.before_record,"Forward complete stage start "+stage.label);
      check(Array.isArray(stage.edits)&&stage.edits.length>0,"Nonempty positioned edit stage");
      let previousEnd=0;
      for(const e of stage.edits){
        positionCount++;
        check(Number.isSafeInteger(e.offset)&&e.offset>=previousEnd&&e.offset<=current.length,"Ordered nonoverlapping exact source offset");
        same(current.slice(e.offset,e.offset+e.old_text.length),e.old_text,"Forward source fragment");previousEnd=e.offset+e.old_text.length;
      }
      for(const e of [...stage.edits].reverse())current=current.slice(0,e.offset)+e.new_text+current.slice(e.offset+e.old_text.length);
      eqPin(U.rawIdentity(U.utf8Encode(current)),stage.after_record,"Forward complete stage result "+stage.label);
    }
    same(current,inverse.pool[a.computed_git_blob].body,"Exact full forward reconstruction "+pair.role);
    for(const stage of [...pair.stages].reverse()){
      eqPin(U.rawIdentity(U.utf8Encode(current)),stage.after_record,"Reverse complete stage start "+stage.label);
      let shift=0;
      const positioned=stage.edits.map(e=>{const x={...e,after_offset:e.offset+shift};shift+=e.new_text.length-e.old_text.length;return x;});
      for(const e of [...positioned].reverse()){
        same(current.slice(e.after_offset,e.after_offset+e.new_text.length),e.new_text,"Reverse source fragment");
        current=current.slice(0,e.after_offset)+e.old_text+current.slice(e.after_offset+e.new_text.length);
      }
      eqPin(U.rawIdentity(U.utf8Encode(current)),stage.before_record,"Reverse complete stage result "+stage.label);
    }
    same(current,inverse.pool[b.computed_git_blob].body,"Exact full inverse reconstruction "+pair.role);
  }
  same({pairs:4,stages:stageCount,positions:positionCount},inverse.counts,"All positioned source edits accounted for");
  const pairs=Object.fromEntries(inverse.pairs.map(p=>[p.role,p]));
  eqPin(pairs.native_actual_reader.before_record,input.baseline.reader.record,"Reader donor selected exactly");
  eqPin(pairs.native_actual_reader.after_record,input.selected.verifier.record,"Reader successor selected exactly");
  eqPin(pairs.null_actual_input_template.before_record,input.baseline.template.record,"NULL template donor selected exactly");
  eqPin(pairs.null_actual_input_template.after_record,input.selected.template.record,"NULL template successor selected exactly");
  eqPin(pairs.output_contract.after_record,input.selected.contract.record,"Output contract creation selected exactly");
  eqPin(pairs.intake_recipe.after_record,input.selected.recipe.record,"Recipe creation selected exactly");
  same(section(reader,"  const require =","  require(obj(input)","Reader primitives"),
       section(baseline,"  const require =","  require(obj(input)","Donor primitives"),
       "Byte aliases, canonical fingerprints, exact decimal/exponent and nanosecond primitives are literal");
  same(section(reader,"  const stageRows=",'  const expectedSuccess=',"Reader stage command enumeration"),
       section(baseline,"  const stageRows=",'  const expectedSuccess=',"Donor stage command enumeration"),
       "Serial compile/replay/audit enumeration derives only from frozen selected targets");
  same(section(reader,"  require(obj(input.raw_files)",'  const missingSuccess=',"Reader raw byte authentication"),
       section(baseline,"  require(obj(input.raw_files)",'  const missingSuccess=',"Donor raw byte authentication"),
       "Complete raw-file bijection, bounded canonical chunks, whole hash and lossless JSON primitives literal");
  same(section(reader,"  const needJSON =","  function printed(","Reader process machinery"),
       section(baseline,"  const needJSON =","  function printed(","Donor process machinery"),
       "Exact command/environment/process/resource and original-stream machinery literal");
  Function(reader+";return verifyFoundationHighRay28Actual;");
  checks.push("Selected JavaScript parses without invoking the actual reader");
  has(reader,"function verifyFoundationHighRay28Actual(input, U)","Exact future native entry");
  for(const needle of ["fetch(","XMLHttpRequest","process.spawn","child_process","require("+"\"fs\"","tools.","console."])absent(reader,needle,"No I/O or process capability: "+needle);
  same(Object.keys(template.external_expected),expectedExternal,"Exact22 outer-authority slots");
  check(Object.values(template.external_expected).every(v=>v===null)&&template.raw_files===null,"All current execution and raw data remain NULL");
  check(template.schema==="p196-foundation-high-ray28-actual-input-v1"&&template.source_entry==="verifyFoundationHighRay28Actual","Current input schema and entry");
  eqPin(template.source_verifier,input.selected.verifier.record,"Template selects exact future reader");
  eqPin(template.fixed_scope.record,files["scope.json"].record,"Template exact native scope");
  eqPin(template.fixed_binding_template.record,files["run-binding.inactive.json"].record,"Template exact inactive binding");
  same(template.fixed_scope,files["scope.json"],"Complete pinned scope body in template");
  same(template.fixed_binding_template,files["run-binding.inactive.json"],"Complete inactive binding body in template");
  for(const key of ["fixed_foundation_authority","fixed_admitted25_root","fixed_admitted25_peer"]){
    same(template[key],baselineTemplate[key],"Historical fixed authority body remains byte-identical "+key);auth(template[key],"Fixed authored authority "+key);
  }
  has(reader,'p196-root179-critical-ancestry3-foundation-authority-v1',"Historical authority schema remains literal");
  has(reader,'const value=JSON.parse(w.body)',"Authored historical numeric tags parsed only after whole authentication");
  has(reader,"const a=U.parseLosslessJSON(U.utf8Decode(bytes))","Raw current originals use lossless JSON");

  const c=scope.counts;
  same([c.fresh_modules,c.new_full_endpoints,c.explicit_arguments,c.native_stages],[2,2,28,6],"Exact full28 native scope");
  same([c.retained_parent_objects,c.retained_parent_context_files,c.initial_context_objects,c.initial_context_files,c.final_context_objects,c.final_context_files],[1,2,1,6,3,8],"Exact Foundation-only context evolution");
  same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"One finite1200 group");
  same(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"Zero prior high14/ray14 attempts");
  same(scope.infrastructure,[],"No infrastructure compilation");
  same([...scope.allowed_axioms].sort(),["propext","Classical.choice","Quot.sound"].sort(),"Exact permitted axioms");
  check(scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true&&scope.limits.threads===1&&scope.limits.default_stack_unchanged===true,"8GiB,one CPU,j1 and unchanged stack");
  check(scope.limits.per_audit_wall_seconds===60&&scope.limits.compiler_version_wall_seconds===30&&scope.limits.cleanup_wall_seconds===3,"Finite audit/compiler/cleanup limits");
  same(scope.future_current_execution,null,"Component current execution remains NULL");
  same(scope.future_carrier_authority,null,"Component current carrier authority remains NULL");
  same(scope.future_foundation_copy,null,"Component current Foundation copy remains NULL");
  has(reader,"scope.counts.initial_context_files===6&&scope.counts.final_context_objects===3&&scope.counts.final_context_files===8","Reader exact context counts");
  has(reader,'same(prior,{attempts:0,wall_seconds:0,cpu_seconds:0}',"Reader prior0");
  has(reader,'same(budget,{wall_seconds:1200,cpu_seconds:1200}',"Reader cumulative1200");
  has(producer,'wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))',"Producer wall includes all current group cost");
  has(producer,'cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))',"Producer CPU includes all current group cost");
  has(reader,'r.prior_wall_seconds===0&&r.prior_cpu_seconds===0&&r.wall_cap_seconds===1200&&r.cpu_cap_seconds===1200',"Reader exact prior/cap cost fields");
  has(reader,'cmp(attempt.native_costs.current_wall_seconds,a.native_costs.current_wall_seconds)>=0',"Attempt preserves later genuine wall observation");
  has(reader,'cmp(attempt.native_costs.current_measured_child_cpu_seconds,a.native_costs.current_measured_child_cpu_seconds)>=0',"Attempt preserves later measured child CPU");
  const modules=["P196.Direct196Nongrowth.GroupThreeHighOlderFollowing","P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay"];
  same(scope.targets.map(r=>r.module),modules,"Literal high14 then ray14 modules");
  same(scope.targets.map(r=>r.full_statements.map(s=>s.explicit_arguments)),[[14],[14]],"Two full14 interfaces");
  for(const row of scope.targets){
    same(row.imports,["P196.Foundations.LychrelDigitSums"],"Foundation-only import "+row.module);
    check(row.prior_native_attempts===0&&row.source_native_acceptance===null,"No claimed current target acceptance "+row.module);
    const source=files[row.source.path],audit=files[row.audit.path];check(!!source&&!!audit,"Whole exact source/audit supplied "+row.module);
    eqPin(source.record,row.source,"Exact source pin "+row.module);eqPin(audit.record,row.audit,"Exact audit pin "+row.module);
    const imports=[...source.body.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
    same(imports,row.imports,"Literal source imports "+row.module);
    const sourceQueries=[...source.body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
    const auditQueries=[...audit.body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
    same(sourceQueries,row.source_query_tokens,"Short raw query tokens "+row.module);
    same(row.source_query_tokens.map(q=>row.source_query_namespace+"."+q),row.source_print_names,"Short query resolution "+row.module);
    same(row.source_print_names,row.source_axiom_endpoints,"Literal qualified source observation metadata "+row.module);
    same(auditQueries,row.audit_axiom_endpoints,"Fully qualified imported audit queries "+row.module);
    same(row.audit_axiom_endpoints,row.endpoints,"Audit observation endpoint equality "+row.module);
    check(row.audit_examples===1&&row.primary_explicit_arguments===14&&row.supplemental_explicit_arguments===0&&row.supplemental_statements.length===0,"One complete primary full14 caller "+row.module);
    for(const statement of row.full_statements){
      has(source.body,statement.public_header+statement.header_delimiter,"Exact public type "+statement.endpoint);
      has(audit.body,statement.full_block,"Complete imported call "+statement.endpoint);
      check(statement.argument_names.length===14&&statement.arguments.length===14,"All14 explicit binder types "+statement.endpoint);
      same(statement.full_call,statement.endpoint+" "+statement.argument_names.join(" "),"Full14 call argument order "+statement.endpoint);
      check(statement.audit_git_blob===pin(row.audit).computed_git_blob,"Type record names exact audit bytes "+statement.endpoint);
    }
  }
  has(reader,'same(row.imports,[f.module]',"Reader imports only copied Foundation for both targets");
  has(reader,'row.source_query_tokens.map(token=>row.module+"."+token)',"Reader checks short-to-qualified query semantics");
  has(reader,'same(row.source_print_names,row.source_axiom_endpoints',"Reader preserves qualified dabc print metadata");
  has(reader,'same(row.audit_example_arities,[14]',"Reader exact full14 imported audit arity");
  const bindingKeys=["schema","state","supplier_mode","controller_record","scope_record","foundation_authority","source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","foundation_copy_receipt_record","provider_requests_by_component","accepted_dependency_native_runs","current_native_prior_attempts"];
  same(Object.keys(inactive),bindingKeys,"Literal23 current component binding fields");
  check(Object.values(inactive).filter(v=>v===null).length===14,"Exactly14 inactive runtime slots");
  for(const [field,value]of [["schema","p196-foundation-high-ray28-run-binding-v1"],["state","ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_HIGH_RAY28"],["supplier_mode","COPY_ONE_FOUNDATION_BUILD_HIGH_RAY28"]]){
    has(producer,'binding["'+field+'"] == "'+value+'"',"Producer current binding entry "+field);
    has(reader,'binding.'+field+'==="'+value+'"',"Reader current binding entry "+field);
  }
  has(reader,'keys(binding,Object.keys(inactive)',"Current binding exact inactive field set");
  has(reader,'for(const k of Object.keys(inactive))if(!dynamic.has(k))same(binding[k],inactive[k]',"Current binding immutable static bytes");
  has(reader,JSON.stringify(files["foundation_high_ray28.py"].record),"Reader literal selected controller pin");
  has(reader,JSON.stringify(files["scope.json"].record),"Reader literal selected scope pin");
  has(reader,JSON.stringify(files["run-binding.inactive.json"].record),"Reader literal selected inactive pin");
  for(const key of ["source_commit","base_commit","run_id","job_id","attempt"])has(reader,'"'+key+'"',"Execution binding field "+key);
  has(reader,'for(const k of [...execution,"workflow_name","job_name"])same(binding[k],e[k]',"All current component execution values join external authority");
  has(reader,'for(const k of execution)same(copy[k],e[k]',"Current Foundation copy execution joins same external authority");
  has(reader,'same(binding.root_input_review,e.host_source_review',"Root current source-review join");
  has(reader,'same(binding.current_host_source_review,e.host_source_review',"Current host-source join");
  has(reader,'pinned(e.foundation_copy_original.record,binding.foundation_copy_receipt_record',"Current binding exact whole copy original");
  has(reader,'pinned(binding.current_carrier_record,e.current_carrier_expected',"Current physical carrier is externally fixed");
  has(reader,'keys(e.materialization_paths,["input_root","runtime_root","whole_current_carrier_custody"]',"Exact three externally supplied materialization paths");
  has(reader,'same(binding[k],e.materialization_paths[k]',"No inferred local materialization path");
  const copyKeys=["schema","status","source_commit","base_commit","run_id","job_id","attempt","root_input_review","current_host_source_review","current_carrier_record","historical_compact_record","foundation_authority","copied_files","current_runtime_archive_record","runtime_manifest_sha256","runtime_regular_file_count","current_carrier_fully_authenticated","current_context_fully_authenticated","current_runtime_fully_authenticated","project_objects_installed","project_files_installed","other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","historical_archive_extractions","current_native_prior_attempts","native_acceptance_claimed"];
  same(scope.foundation_copy_contract.required_fields,copyKeys,"Literal30-field direct current Foundation-copy contract");
  same(api.copy_contract,scope.foundation_copy_contract,"Producer API and scope copy contract equal");
  same(contract.separate_host_originals.copy_contract,scope.foundation_copy_contract,"Native contract selects exact30 copy fields");
  has(producer,'set(copy) == set(s["foundation_copy_contract"]["required_fields"])',"Producer rejects incomplete or expanded copy receipt");
  has(reader,'keys(copy,scope.foundation_copy_contract.required_fields',"Reader rejects incomplete or expanded copy receipt");
  const currentCopyPairs=[
    ['copy["historical_compact_record"]','pinned(copy.historical_compact_record,fa.compact_record'],
    ['copy["current_runtime_archive_record"]','pinned(copy.current_runtime_archive_record,scope.exact_runtime_zip_record'],
    ['copy["runtime_manifest_sha256"]','copy.runtime_manifest_sha256===scope.runtime.manifest_sha256'],
    ['copy["runtime_regular_file_count"]','copy.runtime_regular_file_count===scope.runtime.regular_file_count'],
    ['copy["current_carrier_fully_authenticated"] is True','copy.current_carrier_fully_authenticated===true'],
    ['copy["current_context_fully_authenticated"] is True','copy.current_context_fully_authenticated===true'],
    ['copy["current_runtime_fully_authenticated"] is True','copy.current_runtime_fully_authenticated===true']
  ];
  for(const[p,r]of currentCopyPairs){has(producer,p,"Producer direct current copy field "+p);has(reader,r,"Reader direct current copy field "+r);}
  check(pin(scope.exact_runtime_zip_record).computed_git_blob==="8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68"&&scope.exact_runtime_zip_record.bytes===563141676,"Exact direct R95 archive identity");
  check(scope.runtime.regular_file_count===4672&&scope.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9","Exact direct R95 inventory");
  has(reader,'"historical_archive_extractions","current_native_prior_attempts"',"Historical archive extraction and current prior are zero operations");
  absent(reader,"copy.compact_record","No old live compact copy record");
  absent(reader,"copy.compact_fully_authenticated","No claim of current compact archive authentication");
  has(reader,'copy.project_objects_installed===1&&copy.project_files_installed===2&&copy.other_parent_project_objects_installed===0',"Exactly one Foundation pair restored");
  has(reader,'copy.native_acceptance_claimed===false',"Copy supplies no mathematical acceptance");
  check(scope.source_control.historical_compact_reference_only===true,"Historical compact is only provenance");
  const stageNames=[];
  for(let i=0;i<2;i++)for(const[j,kind]of ["compile","replay","audit"].entries())stageNames.push(String(3*i+j+1).padStart(2,"0")+"-"+kind);
  same(stageNames,["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"],"Exact six serial stages");
  same(scope.output_contract.native_stage_prefixes,stageNames,"Scope serial stage output names");
  same(output.stage_order.map(r=>r.name),stageNames,"Full output stage order");
  same(output.stage_order.map(r=>r.module),[modules[0],modules[0],modules[0],modules[1],modules[1],modules[1]],"Stage/target module ownership");
  const rawNames=[];
  for(const name of ["compiler-before-native","compiler-after-native",...stageNames]){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])rawNames.push("stages/"+name+"/"+tail);
    if(name.startsWith("compiler-"))rawNames.push(name+".json");
    else rawNames.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
  }
  rawNames.push("foundation-high-ray28-foundation-validation.json","foundation-high-ray28-acceptance.json","attempt-result.json");
  check(rawNames.length===49&&new Set(rawNames).size===49,"Exact unique49 native success originals");
  same(rawNames,api.output.native_raw_members,"Derived full49 equals literal component API order");
  same(rawNames,output.raw_members,"Derived full49 equals complete original output contract");
  same(rawNames,contract.native_output.success_members,"Derived full49 equals selected actual contract");
  check(output.raw_member_count===49&&output.separate_originals_inside_native49===false,"49 raw excludes separate host originals");
  has(reader,"expectedSuccess.length===49&&new Set(expectedSuccess).size===49","Reader enumerates exact49");
  has(reader,'keys(input.raw_files,Object.keys(e.raw_file_records)',"Extraction-index/raw-map bijection");
  has(reader,'expectedSuccess.includes(name)',"No foreign native raw member");
  has(reader,'if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0',"Incomplete originals cannot enter success");
  has(reader,'Object.keys(raw).length<=49',"Bounded raw member count");
  for(const member of ["foundation-high-ray28-foundation-validation.json","foundation-high-ray28-acceptance.json","attempt-result.json"])has(reader,'"'+member+'"',"Literal producer native receipt "+member);
  for(const value of [api.output.validation_schema,api.output.acceptance_schema,api.output.acceptance_status,api.output.attempt_schema,api.output.failure_status]){has(producer,value,"Literal producer receipt schema/status "+value);has(reader,value,"Matching actual-reader schema/status "+value);}
  same(contract.separate_host_originals.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Two separate exact host original roles");
  check(contract.separate_host_originals.count===2&&contract.separate_host_originals.native_raw_members_added===0,"Separate host records add no native original");
  for(const key of ["host_producer_record","host_binding_export_prefix","host_binding_export_schema","transfer_ids","separate_decoder_record"])same(contract.separate_host_originals[key],null,"Unknown outer framing remains NULL: "+key);

  has(reader,'same(attempted,stageNames.slice(0,attempted.length)',"Only a genuine contiguous attempted prefix");
  has(reader,'attempt.completed_stage_records.length===attempted.length',"Original attempt and stage record count join");
  has(reader,'attempt.completed_prefix_requires_separate_root_and_peer_admission===(attempt.failure!==null)',"Partial prefix needs separate Root and peer admission");
  has(producer,'"completed_prefix_requires_separate_root_and_peer_admission": failure is not None',"Matching literal producer prefix qualification");
  has(reader,'if(p&&p.status==="FAILED")require(r.process===null&&r.context_after===null,',"Failed process cannot invent an embedded process or post-stage epoch");
  has(engine,"process_receipt = None","Engine initializes failed-process receipt NULL");
  has(engine,"after = None","Engine initializes post-stage context NULL");
  check(engine.indexOf("stdout, stderr, process_receipt = self.process(name, command, cap)")<engine.indexOf("after = self.context_snapshot(module if kind == \"compile\" else None)"),"Post-stage epoch exists only after process returns");
  has(reader,'r.error!==null&&i===attempted.length-1',"Failed native stage terminates attempted prefix");
  has(reader,'r.status==="PASS"', "Original passed-stage branch remains explicit");
  has(reader,'p&&p.status==="PASS"&&r.process!==null&&r.context_after!==null&&r.error===null',"Every passed native stage needs clean process and complete epochs");
  has(reader,'same(r.observed_axioms,printed(name,row)',"Exact raw qualified source/audit observations");
  has(reader,'require(r.observed_axioms===null,"Kernel replay does not fabricate axiom prints")',"No replay axiom observation invention");
  has(reader,'keys(out,row.endpoints',"Exactly one fully qualified observed endpoint per current module");
  has(reader,'list.every(x=>scope.allowed_axioms.includes(x))',"No disallowed observed axiom");
  has(reader,'same(stages[String(sr.number-2).padStart(2,"0")+"-compile"].observed_axioms,r.observed_axioms',"Source and imported-audit axiom maps agree");
  has(producer,'observations["compile"] == observations["audit"]',"Producer same source/audit map condition");
  has(reader,'for(const dep of row.imports)same(r.direct_dependency_objects[dep],r.context_before[dep.replace(/\\./g,"/")+".olean"]',"Dependency object uses exact same current epoch");
  has(reader,'same(si.source,r.context_before[row.context_source]',"Original stage input/source epoch join");
  has(reader,'pinned(si.source,row.source',"Selected full source byte identity");
  has(reader,'pinned(r.context_before[row.context_audit],row.audit',"Full imported audit byte identity");
  has(reader,'same(r.process,p',"Embedded and separate original process equality");
  has(reader,'pinned(ref.record,rawPin("stage-results/"+name+".json")',"Attempt stage reference authenticates full original stage bytes");
  has(reader,'if (attempted.length) require(observedCompilers["before-native"]',"No native prefix without strict original before-compiler observation");
  has(reader,'if (observedCompilers["after-native"]) require(attempted.length===6 && Object.values(stages).every(r=>r.status==="PASS")',"Original after-compiler observation requires all six stages passed");
  has(reader,'same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity',"Before/after exact compiler epoch equal");
  has(reader,'cmp(value,previousAggregate)>=0',"Monotone original process aggregate times");
  has(reader,'parent.new_source_audit_files===4',"Four fresh source/audit texts");
  has(reader,'keys(baseEpoch,Object.keys(scope.foundation_context)',"Exactly the two restored Foundation paths");
  has(reader,'same(parent.parent_object_epoch[f.module],baseEpoch[f.context_object]',"Restored Foundation module and file share one actual epoch");
  has(reader,'same(parent.initial_context_records,initial',"Validation and first current native stage share original initial1/6 epoch");
  has(reader,'same(r.context_before,epoch',"Every attempted stage starts at the last completed genuine epoch");
  has(reader,'require(!own(epoch,path)',"No accepted object overwrite");
  has(reader,'keys(after,[...Object.keys(epoch),path]',"Only one new object enters a compile-success context");
  has(reader,'for(const p of Object.keys(epoch))same(after[p],epoch[p]',"Compilation retains complete previous context fingerprints");
  has(reader,'else same(r.context_after,epoch',"Replay and audit preserve the whole same-object context");
  has(reader,'if(r.status!=="PASS")continue;',"A failed stage contributes no reconstructed next epoch");
  has(reader,'require(triple.every(n=>stages[n]&&stages[n].status==="PASS")',"Diagnostic accepted module requires all three genuine passed stages");
  has(reader,'same(f.object,stages[triple[2]].context_after[row.context_object]',"Diagnostic module object equals original audit epoch");
  has(reader,'same(f.full_statements,row.full_statements',"Diagnostic module preserves complete public interface");
  has(reader,'if(e.terminal_outcome==="FAILURE")',"Failure branch is separate");
  has(reader,'status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"',"Any failed batch grants no admission");
  has(reader,'full_component_admission:false',"No implicit partial mathematical admission");
  has(reader,'successful_output_missing_members:missingSuccess',"Missing success originals are reported explicitly");
  has(reader,'all_original_number_tokens:numericTokens',"Complete decimal and nanosecond lexemes retained");
  has(reader,'binary_payloads_acquired_or_authenticated_by_this_verifier:false',"No artifact payload custody claim from textual records");
  has(reader,'host_custody_or_archive_authenticated_by_this_verifier:false',"Outer custody stays outside this native reader");
  has(reader,'require(haveParent&&attempted.length===6&&Object.values(stages).every(r=>r.status==="PASS")',"Full success requires restored Foundation and all six passed stages");
  has(reader,'keys(observedCompilers,["before-native","after-native"]',"Both complete original compiler observations required for success");
  const acceptedCounts={
    fresh_module_count:2,fresh_full_endpoint_count:2,fresh_explicit_arguments:28,
    fresh_primary_explicit_arguments:28,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:2,
    fresh_source_compilations:2,fresh_same_object_replays:2,fresh_full_imported_audits:2,
    retained_parent_objects:1,retained_parent_context_files:2,retained_prefix_recompilations:0,
    retained_prefix_replays:0,retained_prefix_audit_reruns:0,other_parent_project_objects_installed:0,
    final_context_objects:3,final_context_files:8,canonical_ledger_entries_added:0,provider_requests_by_component:0
  };
  const readerCounts=section(reader,"  const expectedCounts=","  for(const[k,v]of Object.entries(expectedCounts))","Reader literal acceptance counts");
  for(const[k,v]of Object.entries(acceptedCounts)){
    has(readerCounts,k+":"+v,"Reader exact success count "+k);
    has(producer,'"'+k+'": '+v,"Producer exact success count "+k);
  }
  has(reader,'same(a.parent_context_epoch,baseEpoch',"Acceptance current Foundation epoch unchanged");
  has(reader,'same(a.final_context_records,finalEpoch',"Acceptance full original final epoch equality");
  has(reader,'Object.keys(finalEpoch).length===8&&Object.keys(finalEpoch).filter(p=>p.endsWith(".olean")).length===3',"Exact3 objects8 files at full success");
  has(reader,'same(a.whole_current_carrier,parent.current_carrier_record',"Whole current carrier fingerprint unchanged");
  has(reader,'same(a.compiler_observations,observedCompilers',"Acceptance joins both complete original compiler observations");
  has(reader,'same(a.current_stage_records,attempt.completed_stage_records',"Acceptance and attempt share all six original stage records");
  has(reader,'keys(a.fresh_modules,targets.map(r=>r.module)',"Exactly two accepted fresh modules");
  has(reader,'same(fresh.object,finalEpoch[row.context_object]',"Every accepted object is the final compiled/replayed/audited object");
  has(reader,'same(fresh.full_statements,row.full_statements',"All full14 types/calls preserved in actual acceptance");
  has(reader,'same(fresh.supplemental_statements,row.supplemental_statements',"No extra interface credit");
  has(reader,'fresh.full_audit_example_count===row.audit_examples&&fresh.primary_explicit_arguments===row.primary_explicit_arguments',"Full imported audit counts match selected metadata");
  has(reader,'same(fresh.source_observed_axioms,stages[String(3*ti+1).padStart(2,"0")+"-compile"].observed_axioms',"Acceptance exact source axiom map");
  has(reader,'same(fresh.observed_axioms,stages[auditName].observed_axioms',"Acceptance exact imported-audit axiom map");
  has(reader,'attempt.status===a.status&&attempt.failure===null&&attempt.last_started_stage==="compiler-after-native"&&attempt.raw_export_errors.length===0',"Final successful attempt and bounded export complete");
  has(reader,'same(attempt.accepted_fresh_modules,a.fresh_modules',"Final accepted map equals attempt original");
  has(reader,'keys(attempt.present_fresh_objects,targets.map(r=>r.module)',"Only exact two new object records present at success");
  has(reader,'full_component_originals_matched:true,full_host_or_archive_admission:false',"Native component match stays conditional on Root host admission");
  has(reader,'explicit_arguments:28,native_stages:6,compiler_observation_count:2',"Actual success return retains full28/6/2 scope");
  has(reader,'parent_context_files:2,initial_context_files:6,final_context_files:8',"Actual success return retains strict2/6/8 context");
  has(reader,'parent_objects:1,final_objects:3',"Actual success object counts");
  has(reader,'aggregate_native_wall_lexeme:numericLexeme(a.native_costs.current_wall_seconds),check_count:checks.length}',"Final count evaluated after numeric normalization");
  absent(reader,"current_native_prior_attempts===1","No ancestry retry debit inherited");
  absent(reader,"retry_history","No unrelated failed-ancestry history in new cohort");
  absent(reader,"Ancestry03","No unrelated failed wrapper input");
  absent(reader,"GroupThreeXPrefixPredecessor","No previously accepted ancestry module installed");
  same(contract.external_expected.required_fields,expectedExternal,"Contract exact22 fields");
  check(contract.external_expected.field_count===22,"Contract22 field count");
  same(contract.external_expected.materialization_path_fields,["input_root","runtime_root","whole_current_carrier_custody"],"Contract exact materialization paths");
  same(recipe.external_expected_required,expectedExternal,"Recipe exact22 fields");
  eqPin(contract.native_reader,input.selected.verifier.record,"Contract exact reader");
  eqPin(contract.input_template,input.selected.template.record,"Contract exact input template");
  eqPin(recipe.reader,input.selected.verifier.record,"Recipe exact reader");
  eqPin(recipe.template,input.selected.template.record,"Recipe exact template");
  eqPin(recipe.contract,input.selected.contract.record,"Recipe exact contract");
  same(contract.scope.prior_native_costs,scope.prior_native_costs,"Contract prior0");
  same(contract.scope.native_group_caps,scope.native_group_caps,"Contract finite1200 group");
  same(contract.runtime_and_foundation.exact_copied_pair,scope.foundation_context,"Contract exact Foundation pair");
  eqPin(contract.runtime_and_foundation.current_runtime_archive_record,scope.exact_runtime_zip_record,"Contract exact directly carried runtime");
  same(contract.runtime_and_foundation.historical_archive_extractions,0,"Contract no historical extraction");
  for(const key of ["current_execution","current_originals","current_host_source","current_carrier","current_admission"])same(contract[key],null,"Contract current authority NULL "+key);
  for(const key of ["future_host_framing","future_separate_decoder","current_execution","current_input","current_result"])same(recipe[key],null,"Recipe current authority NULL "+key);
  for(const[k,v]of Object.entries(recipe.invocation_counts))check(v===0,"Recipe no invocation "+k);
  for(const k of ["actual_invocations","fixture_invocations","decoder_invocations","native_invocations","provider_requests","old_gate_reexecutions"])check(contract[k]===0,"Contract source-only operation "+k);
  check(contract.authorship.author==="ZeroGapReview","Source-author role is explicit");
  const history=input.source_gate_history;
  check(!!history&&history.previous_source_only_invocations===1&&history.previous_actual_invocations===0&&history.selected_candidate_invocations_before_this_input===0,"Source input preserves its earlier source-only check; original-data reader remains uninvoked");
  const oldInput=JSON.parse(auth(history.initial_input,"Complete first source input"));
  auth(history.initial_checker,"Complete first source checker");
  const oldError=JSON.parse(auth(history.initial_error,"Original first source-check error"));
  const correction=JSON.parse(auth(history.template_correction,"Complete NULL-template correction"));
  check(oldError.message==="All current execution and raw data remain NULL"&&oldError.completed_checks===2564,"Exact first checker finding retained");
  eqPin(correction.first_source_check_input,history.initial_input.record,"Correction identifies genuine first source input");
  eqPin(correction.first_source_checker,history.initial_checker.record,"Correction identifies genuine first checker");
  eqPin(correction.first_source_error.record,history.initial_error.record,"Correction identifies genuine first error");
  check(correction.actual_reader_changed===false&&correction.native_changed===false,"Correction changes no native producer or actual reader");
  same(oldInput.selected.verifier,input.selected.verifier,"Actual reader complete bytes unchanged by template correction");
  same(oldInput.producer,input.producer,"All16 producer bodies unchanged by template correction");
  const oldTemplate=JSON.parse(oldInput.selected.template.body),newTemplate=JSON.parse(input.selected.template.body);
  check(oldTemplate.raw_files&&Object.keys(oldTemplate.raw_files).length===0&&newTemplate.raw_files===null,"Unobserved empty map becomes explicit NULL");
  oldTemplate.raw_files=null;same(oldTemplate,newTemplate,"No other selected NULL-template change");
  const oldContract=JSON.parse(oldInput.selected.contract.body);oldContract.input_template=input.selected.template.record;
  same(oldContract,contract,"Contract changes only dependent template byte pin");
  const oldRecipe=JSON.parse(oldInput.selected.recipe.body);oldRecipe.template=input.selected.template.record;oldRecipe.contract=input.selected.contract.record;
  same(oldRecipe,recipe,"Recipe changes only dependent byte pins");
  for(const pair of correction.pairs){auth(pair.before,"Correction complete before "+pair.role);auth(pair.after,"Correction complete after "+pair.role);}
  const selected=Object.fromEntries(Object.entries(input.selected).map(([k,v])=>[k,pin(v.record)]));
  const inputRecord=U.rawIdentity(U.utf8Encode(JSON.stringify(input,null,2)+"\n"));
  return {
    schema:"p196-foundation-high-ray28-native-actual-source-checks-v1",
    status:"PASS_SOURCE_ONLY_NO_CURRENT_INVOCATION",
    entry:"checkFoundationHighRay28NativeActualSource(input,U)",
    selected,input_record:inputRecord,component_index:pin(input.producer.index.record),
    inverse_record:pin(input.inverse.record),inverse_counts:inverse.counts,
    scope:{modules:2,full_endpoints:2,arguments:28,native_stages:6,compiler_observations:2,success_originals:49,separate_host_originals:2,parent_objects:1,parent_files:2,initial_objects:1,initial_files:6,final_objects:3,final_files:8},
    external_expected_count:22,current_external_values:"ALL_NULL",
    native_group_caps:scope.native_group_caps,prior_native_costs:scope.prior_native_costs,
    current_execution:null,current_output:null,current_admission:null,
    operations:{source_checker_invocations_this_call:1,actual_reader_invocations:0,fixture_invocations:0,decoder_invocations:0,native_invocations:0,provider_requests:0,old_source_or_proof_gate_reexecutions:0},
    authorship:input.authorship,checks,check_count:checks.length
  };
}
