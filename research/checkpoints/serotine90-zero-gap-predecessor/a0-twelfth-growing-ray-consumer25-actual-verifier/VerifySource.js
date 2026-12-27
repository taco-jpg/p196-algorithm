/* New source/data/inverse checks only. This function never calls an actual reader, decoder, native tool or fixture. */
function checkA0Consumer25ActualControlsSource(input,U){
  const need=(p,m)=>{if(!p)throw Error("A0 source check: "+m);};
  const checks=[],check=(p,label)=>checks.push({label,pass:!!p});
  const same=(a,b,label)=>check(U.equalLosslessValues(a,b),label);
  const obj=x=>x&&typeof x==="object"&&!Array.isArray(x);
  const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const auth=(w,label)=>{
    need(obj(w)&&typeof w.body==="string",label+" complete body");
    U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes)),pin(w.record),label);
    check(true,label+" full bytes/SHA256/Git identity");return w;
  };
  need(input.schema==="p196-a0-consumer25-actual-controls-source-input-v1","exact source input schema");
  auth(input.byte_utility,"unchanged byte utility");
  check(pin(input.byte_utility.record).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Exact existing byte utility");
  auth(input.inverse,"complete construction inverse");
  const inv=JSON.parse(input.inverse.body),pool={};
  for(const [git,w]of Object.entries(inv.pool)){auth(w,"construction "+git);check(pin(w.record).computed_git_blob===git,"Construction keyed identity");pool[git]=w;}
  for(const [git,w]of Object.entries(input.support_pool)){auth(w,"support "+git);check(pin(w.record).computed_git_blob===git,"Support keyed identity");if(pool[git])same(w,pool[git],"Shared complete body equality");pool[git]=w;}
  const get=(r,label)=>{const w=pool[pin(r).computed_git_blob];need(w,label+" supplied whole body");U.assertIdentity(pin(w.record),pin(r),label);return w;};
  const source=role=>get(input.roles[role],role).body;
  let stages=0,positions=0;
  for(const p of inv.pairs){
    let current=get(p.before,p.role+" original").body;
    for(const stage of p.stages){
      stages++;const before=get(stage.before,p.role+" before").body,after=get(stage.after,p.role+" after").body;
      same(current,before,p.role+" serial construction boundary");
      let forward=before;
      for(const span of [...stage.spans].sort((a,b)=>b.offset-a.offset)){
        positions++;check(Number.isSafeInteger(span.offset)&&span.offset>=0,"Bounded exact edit position");
        same(forward.slice(span.offset,span.offset+span.before.length),span.before,"Exact full before span");
        forward=forward.slice(0,span.offset)+span.after+forward.slice(span.offset+span.before.length);
      }
      same(forward,after,p.role+" forward source reconstruction");
      let reverse=after;
      for(const span of [...stage.spans].sort((a,b)=>b.offset-a.offset)){
        same(reverse.slice(span.offset,span.offset+span.after.length),span.after,"Exact full after span");
        reverse=reverse.slice(0,span.offset)+span.before+reverse.slice(span.offset+span.after.length);
      }
      same(reverse,before,p.role+" inverse source reconstruction");current=after;
    }
    same(current,get(p.after,p.role+" selected").body,p.role+" final complete source identity");
  }
  same(inv.pairs.map(p=>p.role),["native_reader","null_template","contract","recipe"],"Exactly four independently recoverable source derivations");
  same(inv.counts,{pairs:4,stages,positions,complete_pool_bodies:Object.keys(inv.pool).length},"Complete observed inverse counts");
  const reader=source("reader"),template=JSON.parse(source("template")),contract=JSON.parse(source("contract")),recipe=JSON.parse(source("recipe"));
  const producer=source("controller"),scope=JSON.parse(source("scope")),inactive=JSON.parse(source("inactive"));
  const api=JSON.parse(source("api")),output=JSON.parse(source("output_contract")),index=JSON.parse(source("component_index"));
  const lean=source("target_source"),audit=source("target_audit"),engine=source("engine"),exporter=source("exporter");
  const row=scope.targets[0],donor=source("donor_reader");
  check(typeof Function(reader+";return verifyA0Consumer25Actual;")==="function","Selected reader source parses without invocation");
  const lo=donor.indexOf("  const require ="),hi=donor.indexOf('  require(obj(input) && input.schema ===');
  check(lo>=0&&hi>lo&&reader.includes(donor.slice(lo,hi)),"Literal donor byte/lossless numeric/fingerprint primitives preserved");
  for(const token of ["verifyFoundation222Actual","foundation_copy_original","current_carrier_expected",
    "compiler-before-native","compiler-after-native","foundation222-acceptance.json","availableGroupWall","availableGroupCPU"])
    check(!reader.includes(token),"Excluded donor-only scope/order field: "+token);
  check(!/\b(?:fetch|XMLHttpRequest|require\s*\(\s*['"](?:fs|child_process)|subprocess|execSync)\b/.test(reader),"Pure reader has no provider/native/local-process interface");
  check(!reader.includes("verifyA0Consumer25Actual(input,U);"),"Actual reader never recursively invokes itself");
  function literalArray(text,startAt){
    const begin=text.indexOf("[",startAt);need(begin>=0,"array start");let depth=0,quote=null,escaped=false;
    for(let i=begin;i<text.length;i++){
      const c=text[i];
      if(quote){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c===quote)quote=null;continue;}
      if(c==='"'||c==="'"){quote=c;continue;}
      if(c==="[")depth++;else if(c==="]"&&--depth===0)return JSON.parse(text.slice(begin,i+1));
    }
    throw Error("Unclosed source array");
  }
  const array=name=>{const m=reader.indexOf("const "+name+"=")>=0?reader.indexOf("const "+name+"="):reader.indexOf("const "+name+" =");need(m>=0,"reader array "+name);return literalArray(reader,m);};
  function pyKeys(text,anchor){
    const a=text.indexOf(anchor);need(a>=0,"producer dictionary anchor "+anchor);const start=text.indexOf("{",a);need(start>=0,"producer dictionary");
    let depth=0,quote=null,escaped=false,quotedStart=0;const result=[];
    for(let i=start;i<text.length;i++){
      const c=text[i];
      if(quote){
        if(escaped){escaped=false;continue;}
        if(c==="\\"){escaped=true;continue;}
        if(c===quote){
          if(depth===1&&/^\s*:/.test(text.slice(i+1))){
            const token=text.slice(quotedStart,i+1);
            need(quote==='"',"double-quoted producer dictionary key");result.push(JSON.parse(token));
          }
          quote=null;
        }
        continue;
      }
      if(c==='"'||c==="'"){quote=c;quotedStart=i;continue;}
      if(c==="{")depth++;else if(c==="}"&&--depth===0)return result;
    }
    throw Error("Unclosed producer dictionary "+anchor);
  }
  const keyset=(a,b,label)=>same([...a].sort(),[...b].sort(),label);
  const bindingAt=producer.indexOf("BINDING_KEYS ="),validationAt=producer.indexOf("VALIDATION_KEYS =");
  same(literalArray(producer,bindingAt),scope.binding_keys,"Native source/scope exact22 binding fields");
  same(literalArray(producer,validationAt),scope.host_input_validation.required_fields,"Native source/scope exact22 current117th validation fields");
  keyset(Object.keys(inactive),scope.binding_keys,"Literal inactive binding field set");
  same(api.binding_keys,scope.binding_keys,"API and producer binding fields");
  same(api.host_input_validation.required_fields,scope.host_input_validation.required_fields,"API and producer current117th fields");
  const processStart=pyKeys(producer,"        start = {");
  keyset(array("startFields"),processStart,"Exact producer process-start dictionary versus new reader");
  const processLiteral=pyKeys(producer,'        rec = {**start,');
  keyset([...array("startFields"),...array("resultExtraFields")],[...processStart,...processLiteral.filter(k=>!["schema","status"].includes(k))],"Exact extended producer process-result dictionary versus reader");
  keyset(array("stageFields"),pyKeys(producer,'        receipt = {"schema": "p196-a0-consumer25-native-stage-v1"'),"Exact native stage receipt dictionary");
  keyset(array("inputFields"),pyKeys(producer,'        g.write_json(self.evidence / "stage-inputs"'),"Exact original stage-input dictionary");
  keyset(array("attemptFields"),pyKeys(producer,'        result = {"schema": "p196-a0-consumer25-attempt-v1"'),"Exact final attempt dictionary");
  const runtimeCheck=reader.indexOf("function checkRuntimeReceipt()");
  keyset(literalArray(reader,reader.indexOf("keys(r,",runtimeCheck)),
    pyKeys(producer,'        runtime_receipt = {"schema": "p196-a0-consumer25-original-runtime-validation-v1"'),
    "Exact runtime-original validation receipt fields");
  const parentCheck=reader.indexOf("function checkParentReceipt()");
  keyset(literalArray(reader,reader.indexOf("keys(p,",parentCheck)),
    pyKeys(producer,'        receipt = {"schema": "p196-a0-consumer25-exact39-parent-validation-v1"'),
    "Exact accepted39 parent receipt fields");
  const costsCheck=reader.indexOf("function costs(");
  keyset(literalArray(reader,reader.indexOf("keys(c,",costsCheck)),
    pyKeys(producer,"    def measured_costs("),"Exact measured cost dictionary");
  const acceptanceCheck=reader.indexOf('const a=needJSON("a0-consumer25-acceptance.json")');
  keyset(literalArray(reader,reader.indexOf("keys(a,",acceptanceCheck)),
    pyKeys(producer,'        receipt = {"schema": "p196-a0-consumer25-scoped-acceptance-v1"'),
    "Exact current acceptance dictionary");
  const acceptedCheck=reader.indexOf("const acceptedCurrent=");
  keyset(literalArray(reader,reader.indexOf("keys(acceptedCurrent,",acceptedCheck)),
    pyKeys(producer,'        self.accepted[row["module"]] = {'),
    "Exact accepted full13/full12 module record dictionary");
  same(scope.counts,{accepted_pairs:39,accepted_context_objects:39,accepted_context_files:78,accepted_sidecar_files:38,
    new_source_audit_files:2,initial_context_objects:39,initial_context_files:80,final_context_objects:40,final_context_files:81,
    new_modules:1,new_endpoints:2,explicit_arguments:25,native_stages:3,accepted_dependency_native_calls:0},
    "Exact frozen A0 counts");
  check(scope.targets.length===1&&scope.infrastructure.length===0,"Only one new consumer and no support target");
  same(scope.stage_order.map(s=>s.kind),["compile","audit","replay"],"Distinct original compile→full audit→official replay order");
  same(scope.stage_order.map(s=>s.name),["01_compile_consumer","02_full13_full12_audit","03_default_official_replay"],"Exact original plan stage names");
  same(row.audit_example_arities,[13,12],"Exact two full audit arities");
  same(row.full_statements.map(f=>f.explicit_arguments),[13,12],"Exact complete full13/full12 statement metadata");
  check(row.namespace==="Direct196Overflow.AZeroTwelfthGrowingRayExclusion"&&row.module==="P196.Direct196Overflow.AZeroTwelfthGrowingRayExclusion","Actual declaration namespace is not the import module");
  for(const f of row.full_statements){
    check(lean.split(f.public_header+" := by").length===2,"Literal public header "+f.endpoint);
    check(audit.split(f.full_block).length===2,"Literal complete imported caller "+f.endpoint);
    check(f.argument_names.length===f.explicit_arguments,"Full explicit argument vector "+f.endpoint);
    check(f.full_call.split(/\s+/).filter(Boolean).length>=f.explicit_arguments+1,"Complete named application "+f.endpoint);
  }
  const sourceQueries=[...lean.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  const auditQueries=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  same(sourceQueries,row.source_query_tokens,"Unchanged literal source query tokens");
  same(auditQueries,row.audit_query_tokens,"Unchanged literal imported-audit query tokens");
  same(sourceQueries.map(x=>row.namespace+"."+x),row.endpoints,"Both complete source axiom observations");
  same(auditQueries.map(x=>row.namespace+"."+x),row.endpoints,"Both complete imported-audit axiom observations");
  const nativeNames=[];
  for(const s of scope.stage_order){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])nativeNames.push("stages/"+s.name+"/"+tail);
    nativeNames.push("stage-inputs/"+s.name+".json","stage-results/"+s.name+".json");
  }
  nativeNames.push(...scope.output_contract.summary_members,...scope.output_contract.auxiliary_receipt_members);
  check(nativeNames.length===24&&new Set(nativeNames).size===24,"Derived18 stage files+4 summaries+2 auxiliary receipts");
  same([...nativeNames].sort(),output.success_originals.map(x=>x.member).sort(),"Literal producer OutputContract exact24 set");
  same(nativeNames,contract.current_original_transport.native_members,"New actual contract exact24 sequence");
  same(nativeNames,recipe.raw_originals,"New current recipe exact24 sequence");
  check(scope.exporter_limits.raw_export_max_files===24&&scope.exporter_limits.raw_export_chunk_bytes===32768,"Literal original exporter file/chunk bounds");
  for(const marker of ["ORIGINAL18_NATIVE_RAW_BEGIN","ORIGINAL18_NATIVE_RAW_CHUNK","ORIGINAL18_NATIVE_RAW_COMPLETE","ORIGINAL18_NATIVE_RAW_MISSING"])
    check(exporter.includes(marker),"Literal native raw framing "+marker);
  check(exporter.includes('for member in ("compiler-before-native.json"')&&producer.includes('and len(self.raw_exporter.completed) == 24'),"Inherited collector does not invent absent compiler receipts; final complete24 is explicit");
  const expected=template.external_expected,external=array("externalFields");
  same(Object.keys(expected),external,"Exact22 NULL external bridge order");
  same(external,contract.external_expected_required,"External bridge contract");
  same(external,recipe.external_expected_required,"External bridge recipe");
  check(external.length===22&&Object.values(expected).every(x=>x===null)&&template.raw_files===null,"No current execution or original fixture");
  check(template.schema==="p196-a0-consumer25-actual-input-v1"&&template.source_entry==="verifyA0Consumer25Actual","Exact input and entry schema");
  U.assertIdentity(pin(template.source_verifier),pin(input.roles.reader),"Template selected actual reader");check(true,"Template selected reader pin");
  for(const [field,role]of [["fixed_scope","scope"],["fixed_binding_template","inactive"],["fixed_target_source","target_source"],["fixed_target_audit","target_audit"]]){
    auth(template[field],"Template whole "+field);same(template[field].body,source(role),"Template exact selected "+field);
  }
  for(const [role,item]of Object.entries(scope.authorities)){
    const fixed=template.fixed_authorities[role];auth(fixed,"Template immutable "+role);U.assertIdentity(pin(fixed.record),pin(item),"Template authority");
    check(true,"Current native template immutable authority pin "+role);
  }
  keyset(Object.keys(template.fixed_authorities),Object.keys(scope.authorities),"Exactly five fixed authority wrappers");
  const original38=JSON.parse(template.fixed_authorities.accepted38_manifest.body);
  const publication=JSON.parse(template.fixed_authorities.accepted38_publication_index.body);
  const generic=JSON.parse(template.fixed_authorities.adoption399.body);
  const pairs={},sidecars={};
  for(const r of original38.records){
    const base=r.module.replace(/\./g,"/");pairs[base+".lean"]=pin(r.source);
    for(const o of r.objects)(o.path.endsWith(".olean")?pairs:sidecars)[base+(o.path.endsWith(".olean")?".olean":".ilean")]=pin(o);
  }
  const gm="P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay",gb=gm.replace(/\./g,"/");
  pairs[gb+".lean"]=pin(generic.accepted_context[gb+".lean"]);pairs[gb+".olean"]=pin(generic.accepted_context[gb+".olean"]);
  check(Object.keys(pairs).length===78&&Object.keys(sidecars).length===38,"Existing exact39 pairs and separate38 sidecars");
  for(const [p,r]of Object.entries(pairs))same(pin(scope.accepted_context[p]),r,"Exact original accepted member "+p);
  for(const [p,r]of Object.entries(sidecars))same(pin(scope.accepted_sidecar_custody[p]),r,"Exact separately retained original sidecar "+p);
  for(const r of publication.selection.records){
    const p=r.module.replace(/\./g,"/")+"."+r.extension;
    same({bytes:r.bytes,computed_git_blob:r.git_blob_identity,sha256:r.sha256},
      r.extension==="ilean"?sidecars[p]:pairs[p],"Exact38 DATA publication row "+p);
  }
  same([...scope.direct_input_paths].sort(),[...Object.keys(pairs).map(p=>"context/"+p),...Object.keys(sidecars).map(p=>"sidecars/"+p),"authority/host-input-validation.json"].sort(),"Exact116 DATA paths plus genuine117th validation");
  check(scope.direct_input_paths.length===117&&new Set(scope.direct_input_paths).size===117,"No duplicate or invented direct input path");
  const requiredFragments=[
    'require(obj(e),"Missing current externally authenticated host authority")',
    'binding.root_source_review,e.host_source_review','binding.current_host_source_review,e.host_source_review',
    'validation.root_host_source_review,e.host_source_review','["input_root","runtime_root","custody_files"]',
    'same(binding.custody_files,e.materialization_paths.custody_files','validation.protected_custody_files,binding.custody_files',
    'require(physicalCovered','binding.physical_transport_record,e.physical_transport_expected',
    'binding.host_input_validation_record,e.host_input_validation_original.record',
    'validation.accepted_source_object_pairs===39','validation.sidecars_outside_native_context===38',
    'validation.current_native_attempts===0','validation.native_acceptance_claimed===false',
    'scope.runtime.regular_file_count===4672','r.compiler_version_processes===0&&r.tool_builds===0&&r.compatibility_inferred===false',
    'r.checker_source_commit===scope.runtime.checker_commit',
    'require(expectedSuccess.length===24','expectedSuccess.includes(name)','p.bytes<=U.LIMITS.raw_bytes',
    'part.offset===offset','piece.length<=32768','U.rawIdentity(bytes),p,name+" whole exact original"',
    'U.parseLosslessJSON(U.utf8Decode(bytes))','a.number_tokens','fingerprint(p[key],name+" "+key,16777216)',
    'p.raw_streams_complete===(!p.timed_out','p.rss_limit_exceeded===(p.sampled_rss_peak_bytes>3221225472)',
    'p.native_process_started','env.NO_COLOR==="1"','env.PATH===runtime+"/runtime/toolchain/bin:"+e.os_defpath',
    'start.aggregate_active_limit_seconds===180','start.sampled_rss_limit_bytes===3221225472',
    'start.virtual_memory_bytes===8589934592','start.cleanup_limit_seconds===5',
    'literal("0.2")','literal("0.05")','floatToken(180-finiteFloat(start.aggregate_active_seconds_before))',
    'floatToken(finiteFloat(start.aggregate_active_seconds_before)+finiteFloat(p.active_seconds))',
    'between(p.aggregate_active_seconds,0,180','between(p.cleanup_seconds,0,5',
    'c.prior_consumer_attempts===0','between(c.aggregate_measured_child_cpu_seconds,0,180',
    'same(q.context_before,previousContext','same(q.direct_dependency_objects,direct',
    'same(r.process,p','same(r.context_after,previousContext','same(r.context_after[row.context_object],newObject',
    'parseAxioms(s.name','same(axiomMaps.compile,axiomMaps.audit',
    'aux.native_context_installations===0&&aux.mathematical_acceptance_claimed===false',
    '["consumer_ilean"]:["audit_olean","audit_ilean"]','require(r.observed_axioms===null',
    'same(attempt.process_records,processResults','same(attempt.accepted_fresh_modules,a.accepted_fresh_modules',
    'same(acceptedCurrent.full_statements,row.full_statements','same(attempt.present_fresh_objects[row.module],newObject',
    'QUALIFIED_A0_CONSUMER25_FAILURE_OR_INCOMPLETE_NO_ADMISSION',
    'stage.process===null&&stage.context_after===null','native_success_predicates_completed:false',
    'completed_scope_admission:false','MATCHED_A0_CONSUMER25_FULL13_FULL12_ORIGINALS_PENDING_ROOT_AND_PEER_ADMISSION',
    'new_global_resolution:false'
  ];
  for(const fragment of requiredFragments)check(reader.includes(fragment),"Required current original-validation control: "+fragment);
  check(!reader.includes("between(p.aggregate_wall_seconds,0,180"),"Diagnostic wall clock is not silently substituted for active-time cap");
  check(reader.includes('[checker,"--verbose",row.module]')&&!reader.includes('"--version"'),"Only one default official replay; zero version calls");
  check(reader.indexOf('if(e.terminal_outcome==="FAILURE")')<reader.indexOf('const runtimeReceipt=checkRuntimeReceipt(),parent='),"Failure diagnostic returns before success-only originals are required");
  check((reader.match(/checks,check_count:checks\.length\s*\n\s*};/g)||[]).length===2,"Both result check counts are evaluated after all checking calls");
  check(reader.includes("return JSON.parse(wrapper.body)")&&reader.includes('return hashText(wrapper.body,wrapper.record,label).value'),"Pinned authored wrappers and actual originals use separate parsers");
  check(source("generic_decoder").includes('fileBytes:8388608,totalBytes:25165824')&&source("generic_decoder").includes('logBytes:33554432'),"Unchanged generic decoder finite transport caps");
  same(contract.current_original_transport.unchanged_generic_decoder_limits,{file_bytes:8388608,total_recovered_bytes:25165824,original_log_bytes:33554432},"Transport qualification preserves actual generic decoder ceilings");
  check(contract.current_original_transport.unchanged_generic_decoder_qualification.includes("COMPLETE")&&
    recipe.decoder_handoff.required_status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS","Successful bridge requires complete genuine raw decoder result");
  for(const r of [contract.selected.reader,recipe.reader])U.assertIdentity(pin(r),pin(input.roles.reader),"Selected reader metadata");
  for(const r of [contract.selected.template,recipe.template])U.assertIdentity(pin(r),pin(input.roles.template),"Selected template metadata");
  U.assertIdentity(pin(recipe.contract),pin(input.roles.contract),"Final exact recipe contract");check(true,"Final selected metadata pin chain");
  for(const [role,selected]of Object.entries(api.selected)){
    const mapped={controller:"controller",scope:"scope",inactive:"inactive",source:"target_source",audit:"target_audit",exporter:"exporter"}[role];
    if(mapped){U.assertIdentity(pin(selected),pin(input.roles[mapped]),"Unchanged native API selection");check(true,"Exact native selected "+role);}
  }
  for(const [path,record]of Object.entries(input.runtime_files)){
    const wrapper=get(record,"selected native runtime "+path);const row=index.publication.files.find(r=>r.runtime&&r.path.endsWith("/"+path));
    check(!!row,"Supplied runtime row exists in original component index: "+path);
    if(row){U.assertIdentity(pin(row.record),pin(wrapper.record),"Original runtime row");check(true,"Literal original runtime byte identity: "+path);}
  }
  check(Object.keys(input.runtime_files).length===12,"All twelve unchanged native runtime bodies recoverable");
  for(const [name,n]of Object.entries(input.operations))check(n===0,"No unauthorized operation: "+name);
  check(input.authorship.disclosed===true&&input.authorship.self_independent_review_claimed===false,"Authored current controls and prior infrastructure work disclosed");
  const failures=checks.filter(c=>!c.pass);
  return {schema:"p196-a0-consumer25-actual-controls-source-checks-v1",
    status:failures.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY_A0_CONSUMER25_ACTUAL_CONTROLS",
    selected:input.roles,inverse_counts:inv.counts,
    scope:{modules:1,full_endpoints:2,arguments:25,stages:3,raw_originals:24,separate_originals:2,direct_inputs:117,current_external_nulls:22},
    current_actual:null,actual_reader_invocations:0,decoder_invocations:0,fixture_invocations:0,native_invocations:0,
    old_source_gate_invocations:0,source_syntax_only:true,failures,checks,check_count:checks.length};
}
