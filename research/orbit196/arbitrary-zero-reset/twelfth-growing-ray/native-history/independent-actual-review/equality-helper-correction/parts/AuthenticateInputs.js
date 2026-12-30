function prepareA0IndependentReview(I,U){
  const FIXED={"native_reader":{"bytes":64097,"computed_git_blob":"ce48733a054ded2eaff032ea9da04e7a9ef16975","sha256":"b37bc9bcb0a9ca631e6f228059472db33a62fd2573961df6fbae0d9808a3bda6"},"native_template":{"bytes":277630,"computed_git_blob":"e66319fa732fe1ddd11d92cfdfe5be2031092d64","sha256":"ea375454a2b2bf0bf3ed8370907169bcfa29d79441d030f0196e32792528596b"},"outer_reader":{"bytes":58635,"computed_git_blob":"c1e633506556fe6bed6f7c46f8986b1d07cb72c2","sha256":"6e130fd0e49493330c8c928fc28fe1629ce8fd2186caea510344220f57865702"},"outer_template":{"bytes":441221,"computed_git_blob":"602d0c4d8c8bb67ecc75e20fb458d6bd4f80bdd4","sha256":"fd5ef46b515ca465241fd6c7724523fad3fdda11d6ddf2a322a8833ce5928f0d"}};
  const checks=[],obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x),own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const ok=(x,m)=>{if(!x)throw Error(m);checks.push(m);};
  // Comparison copies preserve every original tagged token; no original object is mutated.
  const canon=(x,comparison=false)=>{
    let nodes=0;
    const need=(p,m)=>{if(!p)throw Error("A0 equality helper: "+m);};
    const numberView=v=>{
      let source;
      if(typeof v==="number"){
        need(Number.isFinite(v)&&!Object.is(v,-0)&&(!Number.isInteger(v)||Number.isSafeInteger(v)),"finite exact ordinary numeric value");
        source=JSON.stringify(v);
      }else{
        need(Object.keys(v).length===2&&own(v,U.NUMBER_TAG)&&own(v,"source")&&typeof v.source==="string","complete lossless numeric tag");
        source=v.source;
        const parsed=U.parseLosslessJSON(source).value;
        need(obj(parsed)&&parsed[U.NUMBER_TAG]===v[U.NUMBER_TAG]&&parsed.source===source,"authentic lossless numeric tag shape");
      }
      if(!comparison)return typeof v==="number"&&!Number.isSafeInteger(v)?U.parseLosslessJSON(source).value:v;
      const m=/^(-?)(0|[1-9][0-9]*)(?:\.([0-9]+))?(?:[eE]([+-]?[0-9]+))?$/.exec(source);
      need(m&&source.length<=U.LIMITS.number_token_code_units,"bounded exact numeric source");
      const fraction=m[3]||"",digits=(m[2]+fraction).replace(/^0+/,"");
      let key;
      if(!digits)key=m[1]?"-0":"0";
      else{
        const trailing=/0*$/.exec(digits)[0].length;
        const coefficient=trailing?digits.slice(0,-trailing):digits;
        const exponent=BigInt(m[4]||"0")-BigInt(fraction.length)+BigInt(trailing);
        key=m[1]+coefficient+"e"+exponent.toString();
      }
      return {[U.NUMBER_TAG]:"comparison-only-exact-decimal",source:key};
    };
    const visit=(v,depth)=>{
      need(depth<=U.LIMITS.comparison_depth&&++nodes<=U.LIMITS.comparison_nodes,"comparison traversal bounds");
      if(v===null||typeof v==="string"||typeof v==="boolean")return v;
      if(typeof v==="number")return numberView(v);
      need(v!==null&&typeof v==="object"&&(Array.isArray(v)||[Object.prototype,null].includes(Object.getPrototypeOf(v))),"JSON value only");
      if(Array.isArray(v))return Array.from({length:v.length},(_,i)=>{need(own(v,i),"dense JSON array");return visit(v[i],depth+1);});
      if(own(v,U.NUMBER_TAG))return numberView(v);
      return Object.fromEntries(Object.entries(v).map(([k,value])=>[k,visit(value,depth+1)]));
    };
    return visit(x,0);
  };
  const eq=(a,b,m)=>ok(U.equalLosslessValues(canon(a,true),canon(b,true)),m);
  const keys=(x,ks,m)=>{ok(obj(x),m+" object");eq(Object.keys(x).sort(),ks.slice().sort(),m+" exact fields");};
  const rec=r=>{
    ok(obj(r)&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256),"Complete byte/SHA record");
    const g=r.computed_git_blob||r.git_blob;ok(/^[0-9a-f]{40}$/.test(g),"Complete Git record");
    if(own(r,"computed_git_blob")&&own(r,"git_blob"))ok(r.computed_git_blob===r.git_blob,"Consistent Git aliases");
    if(own(r,"size"))ok(r.size===r.bytes,"Consistent bytes/size");
    return {bytes:r.bytes,computed_git_blob:g,sha256:r.sha256};
  };
  const pin=(a,b,m)=>{U.assertIdentity(rec(a),rec(b),m);checks.push(m);};
  const text=(w,m)=>{
    ok(obj(w)&&typeof w.body==="string",m+" whole text wrapper");
    pin(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record,m+" complete original bytes");
    return w.body;
  };
  const orig=(w,m)=>U.parseLosslessJSON(text(w,m)).value;
  const authored=(w,p,m)=>{pin(w.record,p,m+" exact selected identity");return JSON.parse(text(w,m));};
  const projection=m=>Object.fromEntries(Object.entries(m).map(([p,r])=>[p,rec(r)]));
  const safe=p=>typeof p==="string"&&p.startsWith("/")&&!p.endsWith("/")&&!p.includes("\\")&&p.split("/").slice(1).every(s=>s&&s!=="."&&s!=="..");
  const overlap=(a,b)=>a===b||a.startsWith(b+"/")||b.startsWith(a+"/");
  ok(I&&I.schema==="p196-a0-consumer25-independent-actual-input-v1","Independent full-success input");
  keys(I.fixed_sources,Object.keys(FIXED),"Four complete immutable source wrappers");
  const f={};for(const [k,p]of Object.entries(FIXED)){pin(I.fixed_sources[k].record,p,"Fixed "+k);const s=text(I.fixed_sources[k],"Fixed "+k);f[k]=k.endsWith("template")?JSON.parse(s):s;}
  const nt=f.native_template,ot=f.outer_template,scope=JSON.parse(nt.fixed_scope.body),row=scope.targets[0],spec=JSON.parse(ot.fixed.host_spec.body);
  const roles=["native_input","native_result","outer_input","outer_result","evidence_index"],extra=["original_log","terminal_run","terminal_jobs","artifacts_metadata","native_decoder_result","binding_decoder_result","activation","root_source_review","fresh_clearance"];
  keys(I.actual,roles,"Five complete genuine current wrappers");keys(I.expected_records,roles.concat(extra),"Exact Root supplied record manifest");Object.values(I.expected_records).forEach(rec);
  const N=authored(I.actual.native_input,I.expected_records.native_input,"Native input"),NR=authored(I.actual.native_result,I.expected_records.native_result,"Native result"),O=authored(I.actual.outer_input,I.expected_records.outer_input,"Outer input"),OR=authored(I.actual.outer_result,I.expected_records.outer_result,"Outer result"),index=authored(I.actual.evidence_index,I.expected_records.evidence_index,"Root evidence inventory");
  ok(obj(index)&&typeof index.schema==="string"&&index.schema.length>0,"Complete authored Root inventory authenticated without assuming a missing schema");
  const E=I.expected_execution,ek=["source_commit","base_commit","run_id","job_id","attempt"];keys(E,ek.concat("terminal_outcome"),"Observed six-field execution");
  ok(/^[0-9a-f]{40}$/.test(E.source_commit)&&/^[0-9a-f]{40}$/.test(E.base_commit)&&E.source_commit!==E.base_commit&&Number.isSafeInteger(E.run_id)&&E.run_id>0&&Number.isSafeInteger(E.job_id)&&E.job_id>0&&E.attempt===1&&E.terminal_outcome==="SUCCESS","Only genuine complete SUCCESS enters this independent admission gate");
  const E5=Object.fromEntries(ek.map(k=>[k,E[k]]));
  eq(O.execution,E,"Outer input current execution");eq(OR.execution,E,"Outer result current execution");eq(NR.current_execution,E5,"Native result current execution");
  for(const k of ["fixed_scope","fixed_binding_template","fixed_target_source","fixed_target_audit","fixed_authorities"])eq(N[k],nt[k],"Native immutable "+k);
  eq(O.fixed,ot.fixed,"Outer immutable source selection");eq(N.source_verifier,FIXED.native_reader,"Selected native reader");eq(O.source_verifier,FIXED.outer_reader,"Selected outer reader");
  ok(NR.schema==="p196-a0-consumer25-actual-result-v1"&&NR.status==="MATCHED_A0_CONSUMER25_FULL13_FULL12_ORIGINALS_PENDING_ROOT_AND_PEER_ADMISSION"&&NR.native_success_predicates_completed===true&&NR.completed_scope_admission===false,"Native result is a complete candidate pending independent admission");
  ok(OR.schema==="p196-a0-consumer25-runtime408-actual-host-review-v1"&&OR.status==="MATCHED_CURRENT_A0_CONSUMER25_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION"&&OR.native_verifier_ready===true&&OR.complete_native24===true&&OR.complete_binding_validation_export===true&&OR.mathematical_admission===false,"Outer complete success does not grant mathematical credit");
  eq(NR.check_count,NR.checks.length,"Native saved check count");eq(OR.check_count,OR.checks.length,"Outer saved check count");
  for(const [field,role]of [["original_log","original_log"],["terminal_run","terminal_run"],["terminal_jobs","terminal_jobs"],["artifacts_metadata_original","artifacts_metadata"],["native_decoder","native_decoder_result"],["binding_decoder","binding_decoder_result"],["activation","activation"],["root_source_review","root_source_review"],["fresh_clearance","fresh_clearance"]])pin(O[field].record,I.expected_records[role],"Current saved role "+role);
  ok(rec(O.original_log.record).computed_git_blob==="00c188260e7e16c50cd0e4c01b56e213b4dc9b27"&&rec(O.native_decoder.record).computed_git_blob==="05639d48a57ff118121c0e32ff1f64b1579b0bb1","Root-announced sole LOG and existing generic extraction unchanged");
  text(O.original_log,"Whole original LOG, authenticated without decoding");
  const run=orig(O.terminal_run,"Terminal run"),jobs=orig(O.terminal_jobs,"Terminal jobs"),artifacts=orig(O.artifacts_metadata_original,"Artifact metadata");
  ok(run.id===E.run_id&&run.head_sha===E.source_commit&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="success"&&run.name===spec.workflow.name&&run.path===spec.workflow.active_path,"Terminal successful run/source/workflow join");
  ok(jobs.total_count===1&&jobs.jobs.length===1,"One exact original terminal job");const job=jobs.jobs[0];
  ok(job.id===E.job_id&&job.run_id===E.run_id&&job.head_sha===E.source_commit&&job.run_attempt===1&&job.status==="completed"&&job.conclusion==="success"&&job.name===spec.workflow.job_name&&job.workflow_name===spec.workflow.name,"Terminal successful job/source/run join");
  for(const title of ["Checkout exact isolated sources","Verify exact39 DATA and runtime-only parent authority before any request","Authenticate one runtime compact and run only the A0 full25 consumer","Export originals and retire only authenticated runtime scratch","Preserve whole runtime carrier and complete current A0 evidence"]){const a=job.steps.filter(s=>s.name===title);ok(a.length===1&&a[0].status==="completed"&&a[0].conclusion==="success","Genuine completed workflow step "+title);}
  const activation=orig(O.activation,"Current activation"),inactive=JSON.parse(ot.fixed.inactive_activation.body),approval=orig(O.root_source_review,"Root source approval"),clearance=orig(O.fresh_clearance,"First intake clearance");
  ok(approval.base_commit===E.base_commit&&clearance.base_commit===E.base_commit,"Approval and clearance exact clean base");
  eq(activation,{...inactive,state:"ROOT_BOUND_EXACT39_RUNTIME_FOR_A0_CONSUMER25",base_commit:E.base_commit,root_host_review:rec(O.root_source_review.record).computed_git_blob,fresh_carrier_clearance:rec(O.fresh_clearance.record).computed_git_blob},"Only authorized activation changes");
  eq(O.activation_delta.parents,[E.base_commit],"Single clean-base parent");ok(O.activation_delta.source_commit===E.source_commit&&O.activation_delta.changes.length===2,"Current two-path activation commit");
  const ad=O.activation_delta.changes,w=ad.find(x=>x.path===spec.workflow.active_path),b=ad.find(x=>x.path===spec.workflow.activation_path);
  ok(w&&w.before===null&&w.after.sha===rec(ot.fixed.host_workflow.record).computed_git_blob&&b&&b.before.sha===rec(ot.fixed.inactive_activation.record).computed_git_blob&&b.after.sha===rec(O.activation.record).computed_git_blob,"Exact reviewed workflow and activation-only paths");
  ok(O.original_log_acquisition_requests===1&&OR.original_log_acquisition_requests===1&&O.current_output_archive_body_requests===0&&O.current_output_archive_bodies_held===false,"One preserved LOG acquisition and no current output archive acquisition");
  const e=N.external_expected;keys(e,Object.keys(nt.external_expected),"Exact22 external native bridge");ok(Object.keys(e).length===22&&Object.values(e).every(v=>v!==null),"All22 genuine external fields");
  eq(e,{...OR.native_input_bridge,host_actual_output_review:rec(I.actual.outer_result.record).computed_git_blob},"Exact outer bridge plus only the saved outer-result identity");
  for(const k of ek.concat("terminal_outcome"))eq(e[k],E[k],"Native current execution "+k);
  pin(e.host_controller_record,ot.fixed.host_source.record,"Selected outer controller");pin(e.host_run_binding_record,O.activation.record,"Host binding is outer activation");pin(e.original_job_log_record,O.original_log.record,"Same original LOG");
  ok(e.host_source_review===rec(O.root_source_review.record).computed_git_blob&&e.workflow_name===spec.workflow.name&&e.job_name===spec.workflow.job_key,"Source review and job-key bridge roles");
  ok(safe(e.runner_temp)&&e.runner_temp===O.runner_temp&&typeof e.os_defpath==="string"&&e.os_defpath.length>0&&e.os_defpath===O.os_defpath,"Genuine observed runner paths");
  const binding=orig(e.component_binding_original,"Component binding"),validation=orig(e.host_input_validation_original,"Protected117th input validation");
  keys(binding,scope.binding_keys,"Exact22 component-binding keys");keys(validation,scope.host_input_validation.required_fields,"Exact22 validation keys");
  ok(binding.schema==="p196-a0-consumer25-run-binding-v1"&&binding.state==="ROOT_BOUND_EXACT39_AND_RUNTIME_FOR_A0_CONSUMER25"&&binding.supplier_mode==="COPY_EXACT39_NO_ACCEPTED_NATIVE_WORK","Exact39 copy-only native binding");
  ok(validation.schema===scope.host_input_validation.schema&&validation.status===scope.host_input_validation.status,"Exact117th original schema/status");
  for(const k of ek.concat("workflow_name","job_name"))eq(binding[k],e[k],"Binding current execution "+k);
  eq(validation.current_execution,E5,"117th current execution");pin(binding.controller_record,ot.fixed.native_controller.record,"Selected native controller");pin(binding.scope_record,nt.fixed_scope.record,"Selected native scope");pin(binding.host_input_validation_record,e.host_input_validation_original.record,"Native binding protects whole117th original");
  for(const r of [binding.root_source_review,binding.current_host_source_review,validation.root_host_source_review])ok(r===e.host_source_review,"Same current Root source approval");
  for(const k of ["provider_requests_by_component","accepted_dependency_native_calls","current_native_prior_attempts"])ok(binding[k]===0,"Binding zero extra work "+k);
  const accepted=projection(scope.accepted_context),sidecars=projection(scope.accepted_sidecar_custody);
  ok(Object.keys(accepted).length===78&&Object.keys(sidecars).length===38&&scope.direct_input_count===117,"Exact39 pairs plus38 separate sidecars plus117th validation");
  eq(projection(validation.accepted_context_identity),accepted,"117th exact78 accepted byte identities");eq(projection(validation.accepted_sidecar_identity),sidecars,"117th exact38 separate sidecars");
  ok(validation.all_direct_inputs_authenticated===true&&validation.accepted_source_object_pairs===39&&validation.sidecars_outside_native_context===38&&validation.accepted_dependency_native_calls===0&&validation.provider_requests_by_component===0&&validation.current_native_attempts===0&&validation.native_acceptance_claimed===false,"117th observations authenticate DATA only");
  const authorityFields={accepted38_manifest_record:"accepted38_manifest",accepted38_admission_record:"accepted38_admission",accepted38_publication_record:"accepted38_publication_index",generic399_admission_record:"adoption399"};
  for(const [field,role]of Object.entries(authorityFields)){pin(validation[field],scope.authorities[role],"117th parent authority "+role);pin(U.rawIdentity(U.utf8Encode(N.fixed_authorities[role].body,33554432)),scope.authorities[role],"Complete immutable parent authority "+role);}
  const work=e.runner_temp+"/"+scope.paths.work_directory,runtime=binding.runtime_root,cwd=work+"/context",evidence=work+"/evidence";
  eq(e.materialization_paths,{input_root:binding.input_root,runtime_root:runtime,custody_files:binding.custody_files},"Exact materialization and custody map");
  ok(safe(binding.input_root)&&safe(runtime)&&runtime!==binding.input_root&&!overlap(work,runtime)&&!overlap(work,binding.input_root),"Input/runtime outside fresh native work");
  pin(binding.physical_transport_record,e.physical_transport_expected,"Physical current transport");pin(validation.physical_transport_record,e.physical_transport_expected,"117th physical transport");eq(validation.protected_custody_files,binding.custody_files,"Whole protected custody list");
  ok(binding.custody_files.length>0&&binding.custody_files.length<=8,"Finite protected custody list");let physical=false;const seen=new Set();
  for(const c of binding.custody_files){keys(c,["path","record","role"],"Protected custody item");ok(safe(c.path)&&!overlap(work,c.path)&&!seen.has(c.path)&&typeof c.role==="string"&&c.role.length>0&&c.record.bytes>0&&c.record.bytes<=scope.limits.carrier_max_bytes,"Owned bounded protected file");seen.add(c.path);if(U.equalLosslessValues(rec(c.record),rec(e.physical_transport_expected)))physical=true;}
  ok(physical,"Physical transport is protected");
  const generic=orig(O.native_decoder,"Saved generic decoder result"),separate=orig(O.binding_decoder,"Saved separate decoder result");
  pin(generic.original_log,O.original_log.record,"Generic result same LOG");pin(separate.original_log,O.original_log.record,"Separate result same LOG");
  ok(generic.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&generic.file_count===24&&generic.files.length===24&&generic.errors.length===0&&generic.missing_members.length===0&&generic.incomplete_transfers.length===0&&generic.summary_checks.every(x=>x.valid===true&&x.unrecovered_completed_members.length===0),"Complete saved native24 extraction");
  ok(separate.files.length===2&&separate.incomplete.length===0&&separate.native_raw_members_added===0&&separate.native_acceptance===false&&separate.missing_bytes_synthesized===0,"Two separate originals, no added native or synthesized byte");
  const members=[];for(const s of scope.stage_order){for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+s.name+"/"+t);members.push("stage-inputs/"+s.name+".json","stage-results/"+s.name+".json");}
  members.push("a0-consumer25-parent-validation.json","runtime-original-validation.json","a0-consumer25-acceptance.json","attempt-result.json","auxiliary-products/01_compile_consumer.json","auxiliary-products/02_full13_full12_audit.json");
  keys(N.raw_files,members,"Exact native24 member set");keys(e.raw_file_records,members,"Exact external24 record set");eq(generic.files.map(x=>x.member).sort(),members.slice().sort(),"Saved decoder member bijection");
  const raw={},values={},numericTokens={},originalRecords={};
  for(const name of members){
    const x=N.raw_files[name],p=rec(x.record),g=generic.files.find(y=>y.member===name);let bytes;
    ok(p.bytes<=8388608,"Bounded whole original "+name);
    if(own(x,"base64")){ok(!own(x,"parts"),"One canonical raw form "+name);bytes=U.decodeCanonicalBase64(x.base64);}
    else{ok(Array.isArray(x.parts)&&x.parts.length<=512,"Bounded ordered parts "+name);bytes=new Uint8Array(p.bytes);let off=0;for(const part of x.parts){ok(part.offset===off,"Contiguous original part "+name);const z=U.decodeCanonicalBase64(part.base64);pin(U.rawIdentity(z),part.record,"Original part bytes "+name);ok(z.length>0&&z.length<=32768&&off+z.length<=p.bytes,"Bounded part range "+name);bytes.set(z,off);off+=z.length;}ok(off===p.bytes,"Complete original range "+name);}
    pin(U.rawIdentity(bytes),p,"Whole original native bytes "+name);pin(p,e.raw_file_records[name],"External original identity "+name);pin(p,g.record,"Saved decoder original identity "+name);
    ok(U.equalBytes(bytes,U.decodeCanonicalBase64(g.base64)),"Same genuine bytes as saved decoder "+name);
    raw[name]=bytes;originalRecords[name]=p;if(name.endsWith(".json")){const q=U.parseLosslessJSON(U.utf8Decode(bytes));values[name]=q.value;numericTokens[name]=q.number_tokens;}
  }
  const sb=Object.fromEntries(separate.files.map(x=>[x.member,x]));
  keys(sb,["receipts/current-component-binding.json","receipts/host-input-validation.original.json"],"Exact two separate member names");
  for(const [name,w]of [["receipts/current-component-binding.json",e.component_binding_original],["receipts/host-input-validation.original.json",e.host_input_validation_original]]){pin(sb[name].record,w.record,"Separate identity "+name);ok(U.equalBytes(U.utf8Encode(sb[name].body),U.utf8Encode(w.body)),"Whole separate bytes "+name);}
  eq(projection(NR.original_raw_records),originalRecords,"Native result exact original map");eq(projection(OR.native_raw_records),originalRecords,"Outer result exact original map");
  return {I,U,FIXED,checks,ok,eq,keys,rec,pin,orig,projection,canon,obj,own,nt,ot,N,NR,O,OR,E,E5,e,scope,row,spec,binding,validation,accepted,sidecars,authorityFields,work,runtime,cwd,evidence,raw,values,numericTokens,originalRecords,artifacts};
}
