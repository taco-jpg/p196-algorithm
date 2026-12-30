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

function inspectA0IndependentOriginals(C){
  const {I,U,FIXED,checks,ok,eq,keys,rec,pin,projection,canon,own,nt,ot,N,NR,O,OR,E,E5,e,scope,row,spec,binding,validation,accepted,sidecars,authorityFields,runtime,cwd,evidence,raw,values,numericTokens,originalRecords,artifacts}=C;
  const token=x=>{
    if(typeof x==="number"){ok(Number.isSafeInteger(x)&&!Object.is(x,-0),"Exact untagged integer");return String(x);}
    ok(x&&typeof x.source==="string"&&typeof x[U.NUMBER_TAG]==="string","Preserved lossless numeric token");return x.source;
  };
  const ratio=x=>{const s=token(x),m=/^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(s);ok(m&&s.length<=128,"Bounded exact decimal");const e=Number(m[4]||0)-(m[3]||"").length;ok(Number.isSafeInteger(e)&&Math.abs(e)<=128,"Bounded decimal exponent");let n=BigInt(m[2]+(m[3]||""));if(m[1])n=-n;return e>=0?[n*10n**BigInt(e),1n]:[n,10n**BigInt(-e)];};
  const cmp=(a,b)=>{const x=ratio(a),y=ratio(b),d=x[0]*y[1]-y[0]*x[1];return d<0n?-1:d>0n?1:0;};
  const bound=(x,a,b,m)=>ok(cmp(x,a)>=0&&cmp(x,b)<=0,m);
  const fp=(r,m)=>{keys(r,["bytes","sha256","git_blob","device","inode","mode","size","mtime_ns","ctime_ns","links"],m+" complete epoch");rec(r);for(const k of ["device","inode","mode","size","mtime_ns","ctime_ns","links"])ok(/^\d+$/.test(token(r[k])),m+" exact "+k);ok((r.mode&0o170000)===0o100000&&(r.mode&0o222)===0,m+" read-only regular file");};
  const context=(m,p,label)=>{keys(m,Object.keys(p),label+" members");for(const [name,r]of Object.entries(m)){fp(r,label+" "+name);pin(r,p[name],label+" original bytes "+name);}};
  const parent=values["a0-consumer25-parent-validation.json"],rt=values["runtime-original-validation.json"],a=values["a0-consumer25-acceptance.json"],attempt=values["attempt-result.json"];
  ok(parent.schema==="p196-a0-consumer25-exact39-parent-validation-v1"&&parent.status==="EXACT39_PAIRS_AND38_SEPARATE_SIDECARS_RESTORED","Genuine exact39 restoration receipt");
  eq(parent.current_execution,E5,"Parent current execution");pin(parent.input_validation_record,e.host_input_validation_original.record,"Parent protects whole117th original");
  eq(projection(parent.accepted_context_identity),accepted,"Parent exact78 byte map");eq(projection(parent.accepted_sidecar_identity),sidecars,"Parent separate38 sidecar map");
  context(parent.restored_context_epoch,accepted,"Fresh39/78 restoration");
  const initialPins={...accepted,[row.context_source]:rec(row.source),[row.context_audit]:rec(row.audit)};
  context(parent.initial_context_epoch,initialPins,"Strict initial39/80");
  for(const name of Object.keys(accepted))eq(parent.initial_context_epoch[name],parent.restored_context_epoch[name],"Accepted epoch unchanged on source/audit installation "+name);
  const objectNames=Object.keys(accepted).filter(n=>n.endsWith(".olean")).map(n=>n.slice(0,-6).replace(/\//g,"."));
  keys(parent.restored_object_epoch,objectNames,"Exactly39 restored object registry");
  for(const name of objectNames)eq(parent.restored_object_epoch[name],parent.restored_context_epoch[name.replace(/\./g,"/")+".olean"],"Same restored object/context epoch "+name);
  for(const [field,role]of Object.entries(authorityFields))pin(parent[field],scope.authorities[role],"Parent immutable authority "+role);
  ok(parent.accepted_dependency_native_calls===0&&parent.sidecar_context_installations===0&&parent.provider_requests_by_component===0&&parent.canonical_ledger_written===false,"No accepted dependency native work, sidecar installation or canonical ledger");
  pin(parent.physical_transport_record,e.physical_transport_expected,"Parent exact physical current transport");
  const cores=Object.fromEntries(scope.runtime.required_original_core.map(x=>[x.role,rec(x)]));
  eq(projection(rt.core_records),cores,"Native exact original runtime cores");eq(projection(validation.runtime_core_records),cores,"117th exact runtime cores");eq(projection(parent.runtime_core_records),cores,"Parent exact runtime cores");
  ok(rt.schema==="p196-a0-consumer25-original-runtime-validation-v1"&&rt.status==="EXACT_R95_TREE_AND_ORIGINAL_RUNTIME36_CORE_BYTES_AUTHENTICATED"&&rt.manifest_record.sha256===scope.runtime.manifest_sha256&&rt.checker_source_commit===scope.runtime.checker_commit&&rt.compiler_version_processes===0&&rt.tool_builds===0&&rt.compatibility_inferred===false,"Full actual R95 and original-core authentication, not inferred compatibility or version process");
  pin(rt.manifest_record,validation.runtime_manifest_record,"Runtime manifest joins117th");eq(rt.manifest_record,parent.runtime_manifest_record,"Same runtime manifest epoch");
  eq(row.full_statements.map(f=>f.explicit_arguments),[13,12],"Exact complete13/12 argument counts");ok(row.primary_explicit_arguments===25&&row.audit_example_arities.join(",")==="13,12","Exactly25 explicit caller arguments");
  for(const f of row.full_statements){ok(nt.fixed_target_source.body.split(f.public_header+" := by").length===2,"Complete literal public type "+f.endpoint);ok(nt.fixed_target_audit.body.split(f.full_block).length===2,"Complete literal imported caller "+f.endpoint);}
  eq([...nt.fixed_target_source.body.matchAll(/^import (.+)$/gm)].map(m=>m[1]),row.imports,"Only literal two source imports");
  eq([...nt.fixed_target_audit.body.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[row.module],"Full audit imports only current consumer");
  const cmds=[
    [runtime+"/"+scope.runtime.lean_relative_path,"-DwarningAsError=true","-DElab.async=false","-o",cwd+"/"+row.context_object,"-i",evidence+"/"+scope.auxiliary_products.compile_ilean,row.context_source],
    [runtime+"/"+scope.runtime.lean_relative_path,"-DwarningAsError=true","-DElab.async=false","-o",evidence+"/"+scope.auxiliary_products.audit_olean,"-i",evidence+"/"+scope.auxiliary_products.audit_ilean,row.context_audit],
    [runtime+"/"+scope.runtime.checker_relative_path,"--verbose",row.module]
  ];
  eq(scope.stage_order.map(s=>[s.name,s.kind]),[["01_compile_consumer","compile"],["02_full13_full12_audit","audit"],["03_default_official_replay","replay"]],"Only compile, full imported audit, official replay");
  const direct=Object.fromEntries(row.imports.map(m=>[m,parent.restored_object_epoch[m]]));ok(Object.values(direct).every(Boolean)&&Object.keys(direct).length===2,"Both direct imports are already accepted objects");
  let before=parent.initial_context_epoch,active=0,cpu=180,wall=0,newObject=null,env0=null,affinity=null;
  const processes=[],stages=[],auxiliaries={},axioms={};
  function axiomMap(name){
    const t=U.utf8Decode(raw["stages/"+name+"/stdout.bin"])+"\n"+U.utf8Decode(raw["stages/"+name+"/stderr.bin"]),m={};
    for(const x of t.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)){ok(!own(m,x[1]),"Unique printed endpoint "+x[1]);m[x[1]]=x[2].split(",").map(s=>s.trim()).filter(Boolean).sort();}
    for(const x of t.matchAll(/'([^']+)' does not depend on any axioms/g)){ok(!own(m,x[1]),"Unique axiom-free endpoint "+x[1]);m[x[1]]=[];}
    keys(m,row.endpoints,"Complete genuine two-endpoint query map");for(const [ep,as]of Object.entries(m))ok(as.every(x=>scope.allowed_axioms.includes(x))&&new Set(as).size===as.length,"Only ordinary distinct axioms "+ep);
    return m;
  }
  for(let k=0;k<3;k++){
    const s=scope.stage_order[k],prefix="stages/"+s.name+"/",start=values[prefix+"started.json"],p=values[prefix+"process-result.json"],si=values["stage-inputs/"+s.name+".json"],sr=values["stage-results/"+s.name+".json"];
    ok(start.schema==="p196-original18-owned-stage-start-v1"&&start.status==="STARTED"&&p.schema==="p196-original18-owned-stage-result-v1"&&p.status==="PASS","Original started/PASS process "+s.name);
    for(const field of Object.keys(start))if(field!=="schema"&&field!=="status")eq(start[field],p[field],"Original start/result "+s.name+" "+field);
    eq(start.command,cmds[k],"Exact current-only command "+s.name);ok(start.name===s.name&&start.cwd===cwd&&start.source_commit===E.source_commit&&start.raw_stdout==="stdout.bin"&&start.raw_stderr==="stderr.bin","Current process paths/source/streams "+s.name);
    const env=start.environment;
    eq(Object.fromEntries(["LEAN_PATH","LEAN_SYSROOT","PATH","LC_ALL","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE","TMPDIR","NO_COLOR"].map(x=>[x,env[x]])),{LEAN_PATH:cwd,LEAN_SYSROOT:runtime+"/runtime/toolchain",PATH:runtime+"/runtime/toolchain/bin:"+e.os_defpath,LC_ALL:"C",LEAN_NUM_THREADS:"1",KERNEL_REPLAY_JOBS:"1",KERNEL_REPLAY_BATCH_SIZE:"1",TMPDIR:e.runner_temp,NO_COLOR:"1"},"Exact serial runtime environment "+s.name);
    if(env0===null)env0=env;else eq(env,env0,"Unchanged native environment "+s.name);
    ok(start.cpu_affinity.length===1&&Number.isSafeInteger(start.cpu_affinity[0])&&start.cpu_affinity[0]>=0&&start.virtual_memory_bytes===8589934592&&start.default_stack_unchanged===true,"One CPU,8GiB address-space and original stack "+s.name);
    if(affinity===null)affinity=start.cpu_affinity;else eq(start.cpu_affinity,affinity,"Same one CPU "+s.name);
    ok(start.aggregate_active_limit_seconds===180&&start.sampled_rss_limit_bytes===3221225472&&start.cleanup_limit_seconds===5,"Fixed180-active/3GiB-RSS/5-cleanup bounds "+s.name);
    eq(start.active_stop_headroom_seconds,canon(0.2),"Exact active headroom "+s.name);eq(start.rss_sample_interval_seconds,canon(0.05),"Exact RSS sample interval "+s.name);
    eq(start.aggregate_active_seconds_before,active,"Active budget never resets "+s.name);
    bound(start.cpu_remaining_seconds,1,180,"Bounded remaining CPU "+s.name);ok(cmp(start.cpu_remaining_seconds,cpu)<=0,"CPU budget monotone "+s.name);
    bound(start.overall_remaining_seconds,canon(0.2),180,"Bounded active remaining "+s.name);
    const nBefore=Number(token(start.aggregate_active_seconds_before)),remaining=180-nBefore;
    eq(start.overall_remaining_seconds,canon(remaining),"Original binary64 remaining subtraction "+s.name);
    eq(start.timeout_seconds,canon(Math.min(remaining-0.2,180)),"Original binary64 timeout with headroom "+s.name);
    ok(p.returncode===0&&p.native_process_started===true&&p.raw_streams_complete===true&&p.timed_out===false&&p.interrupted_signal===null&&p.stream_limit_exceeded===false&&p.residual_group_after_leader_exit===false&&p.cleanup_error===null&&p.failure===null&&p.warning_seen===false&&p.rss_limit_exceeded===false,"No partial/failed process hidden by PASS "+s.name);
    bound(p.active_seconds,0,180,"Measured stage active bound "+s.name);bound(p.cleanup_seconds,0,5,"Measured cleanup bound "+s.name);bound(p.aggregate_active_seconds,0,180,"Measured cumulative active bound "+s.name);
    eq(p.aggregate_active_seconds,canon(nBefore+Number(token(p.active_seconds))),"Original binary64 cumulative update "+s.name);
    ok(cmp(p.aggregate_wall_seconds,wall)>=0&&cmp(p.elapsed_seconds,p.active_seconds)>=0&&cmp(p.elapsed_seconds,p.cleanup_seconds)>=0,"Original wall/active/cleanup relationships "+s.name);
    ok(Number.isSafeInteger(p.sampled_rss_peak_bytes)&&p.sampled_rss_peak_bytes>=0&&p.sampled_rss_peak_bytes<=3221225472&&Number.isSafeInteger(p.rss_samples)&&p.rss_samples>=0,"Original sampled RSS within cap "+s.name);
    for(const tail of ["stdout","stderr"]){pin(p[tail],originalRecords[prefix+tail+".bin"],"Whole genuine "+s.name+" "+tail);ok(!/\bwarning\s*:|\bsorryAx\b|declaration uses ['"]sorry/im.test(U.utf8Decode(raw[prefix+tail+".bin"])),"No warning or failed-elaboration axiom in "+s.name+" "+tail);}
    for(const q of [si,sr]){ok(q.module===row.module&&q.classification==="NEW_SOURCE"&&q.kind===s.kind&&q.original_plan_job===s.name,"Only current consumer stage "+s.name);eq(q.context_before,before,"Original serial before epoch "+s.name);eq(q.direct_dependency_objects,direct,"Exact accepted direct-import epochs "+s.name);}
    eq(si.source,parent.initial_context_epoch[row.context_source],"Exact target source epoch "+s.name);
    ok(si.full_interface_count===(s.kind==="audit"?2:null)&&si.new_mathematical_credit===null,"Only full audit has two caller interfaces "+s.name);
    ok(sr.schema==="p196-a0-consumer25-native-stage-v1"&&sr.status==="PASS"&&sr.error===null&&sr.canonical_replay_key===null&&sr.ledger_written===false&&sr.trace_synthesized===false&&sr.accepted_dependency_native_calls===0,"Stage PASS without dependency native work or invented ledger "+s.name);
    eq(sr.command,cmds[k],"Exact stage command "+s.name);eq(sr.process,p,"Embedded process is complete same original "+s.name);
    if(k===0){
      ok(!own(before,row.context_object),"Consumer object absent before sole compilation");newObject=sr.context_after[row.context_object];
      context(sr.context_after,{...projection(before),[row.context_object]:rec(newObject)},"Sole compiled object addition");ok(newObject.bytes>0,"Nonempty compiled consumer object");
      for(const path of Object.keys(before))eq(sr.context_after[path],before[path],"Compilation preserves old epoch "+path);
    }else{eq(sr.context_after,before,"Audit/official replay preserves all source/object epochs "+s.name);eq(sr.context_after[row.context_object],newObject,"Same exact compiled object "+s.name);}
    if(s.kind==="replay"){ok(sr.observed_axioms===null,"Official replay invents no query observation");eq(sr.auxiliary_products,{},"Replay has no auxiliary compilation");}
    else{
      const am=axiomMap(s.name),aux=values["auxiliary-products/"+s.name+".json"];eq(sr.observed_axioms,am,"Genuine printed axioms match stage "+s.name);axioms[s.kind]=am;
      ok(aux.schema==="p196-a0-consumer25-auxiliary-products-v1"&&aux.stage===s.name&&aux.native_context_installations===0&&aux.mathematical_acceptance_claimed===false,"Auxiliary receipt outside mathematical context "+s.name);
      keys(aux.products,k===0?["consumer_ilean"]:["audit_olean","audit_ilean"],"Exact auxiliary product roles "+s.name);
      for(const [role,r]of Object.entries(aux.products)){fp(r,"Auxiliary "+role);ok(r.bytes>0,"Nonempty auxiliary "+role);}
      eq(sr.auxiliary_products,aux.products,"Auxiliary original equals stage product map "+s.name);auxiliaries[s.name]=aux;
    }
    before=sr.context_after;active=p.aggregate_active_seconds;cpu=start.cpu_remaining_seconds;wall=p.aggregate_wall_seconds;processes.push(p);
    stages.push({name:s.name,module:row.module,kind:s.kind,classification:"NEW_SOURCE",status:"PASS",record:originalRecords["stage-results/"+s.name+".json"]});
  }
  eq(axioms.compile,axioms.audit,"Complete source and imported-audit axiom maps agree");
  ok(Object.keys(before).length===81&&Object.keys(before).filter(n=>n.endsWith(".olean")).length===40,"Final40 objects/81files");
  for(const path of Object.keys(parent.restored_context_epoch))eq(before[path],parent.restored_context_epoch[path],"All accepted39 epochs unchanged through official replay "+path);
  const success="A0_CONSUMER25_COMPLETE_TWO_ENDPOINTS_ACCEPTED";
  ok(a.schema==="p196-a0-consumer25-scoped-acceptance-v1"&&a.status===success&&attempt.schema==="p196-a0-consumer25-attempt-v1"&&attempt.status===success&&attempt.failure===null&&attempt.last_started_stage==="03_default_official_replay"&&attempt.raw_export_errors.length===0,"Complete original acceptance/attempt; no failed prefix credited");
  eq(a.current_execution,E5,"Acceptance execution");eq(attempt.current_execution,E5,"Attempt execution");eq(a.counts,scope.counts,"Acceptance exact scope");eq(attempt.counts,scope.counts,"Attempt exact scope");eq(a.stage_order,scope.stage_order,"Acceptance three-call order");
  eq(a.accepted_parent_context,parent.restored_context_epoch,"Acceptance unchanged78 parent epochs");eq(a.accepted_parent_objects,parent.restored_object_epoch,"Acceptance unchanged39 parent objects");eq(a.initial_context,parent.initial_context_epoch,"Acceptance initial39/80");eq(a.final_context,before,"Acceptance final40/81");eq(a.runtime_manifest_record,rt.manifest_record,"Acceptance original runtime epoch");
  for(const r of [a,attempt]){pin(r.input_validation_record,e.host_input_validation_original.record,"Original receipt protects117th");ok(r.accepted_dependency_native_calls===0&&r.compiler_version_processes===0&&r.provider_requests_by_component===0&&r.canonical_ledger_written===false,"Receipt has zero extra native/provider/ledger work");}
  pin(a.controller_record,binding.controller_record,"Acceptance exact controller");pin(a.scope_record,nt.fixed_scope.record,"Acceptance exact scope");pin(a.physical_transport_record,e.physical_transport_expected,"Acceptance physical transport");
  ok(a.source_namespace===row.namespace&&a.source_and_audit_bytes_unchanged===true&&a.new_global_resolution===false,"Exact source namespace/bytes and scoped result");
  keys(a.accepted_fresh_modules,[row.module],"Only one new current module");const m=a.accepted_fresh_modules[row.module];
  ok(m.status==="EXACT_SOURCE_FULL13_FULL12_AUDIT_SAME_OBJECT_OFFICIAL_REPLAY_ACCEPTED"&&m.full_audit_example_count===2&&m.explicit_arguments===25&&m.canonical_replay_key===null&&m.ledger_written===false,"Two full endpoints accepted by exact source/audit/same-object replay");
  pin(m.source,row.source,"Accepted exact literal source");eq(m.object,newObject,"Accepted exact generated object");eq(m.endpoints,row.endpoints,"Exact two public names");eq(m.full_statements,row.full_statements,"Exact complete types and full imported callers");eq(m.source_observed_axioms,axioms.compile,"Accepted source observations");eq(m.observed_axioms,axioms.audit,"Accepted imported-audit observations");
  eq(attempt.accepted_fresh_modules,a.accepted_fresh_modules,"Attempt same full admitted candidate");keys(attempt.present_fresh_objects,[row.module],"Attempt only current object");eq(attempt.present_fresh_objects[row.module],newObject,"Final same-object epoch");
  for(const r of [a,attempt]){
    ok(r.completed_stage_records.length===3,"Exactly three completed original stage records");for(let k=0;k<3;k++){const q=r.completed_stage_records[k];for(const f of ["name","module","kind","classification","status"])eq(q[f],stages[k][f],"Original ordered stage record "+f);pin(q.record,stages[k].record,"Exact original stage-result byte identity");}
    eq(r.auxiliary_records,auxiliaries,"Both complete auxiliary original receipts");const c=r.native_costs;
    ok(c.attempted_consumer_calls===3&&c.prior_consumer_attempts===0&&c.accepted_dependency_native_calls===0&&c.active_cap_seconds===180&&c.sampled_rss_limit_bytes===3221225472&&c.address_space_limit_bytes===8589934592&&c.cleanup_limit_seconds_per_call===5,"Exact three-call finite cost envelope");
    bound(c.aggregate_measured_child_cpu_seconds,0,180,"Measured cumulative child CPU within180");eq(c.aggregate_active_seconds,active,"Measured active total equals three genuine processes");
  }
  eq(attempt.process_records,processes,"Attempt retains all three complete process originals");ok(cmp(attempt.native_costs.aggregate_measured_child_cpu_seconds,a.native_costs.aggregate_measured_child_cpu_seconds)>=0,"Later CPU observation does not reset");
  eq(NR.final_context,before,"Native reader same final epoch");eq(NR.new_object_record,newObject,"Native reader same current object");eq(NR.full_statements,row.full_statements,"Native reader same full types");eq(NR.source_observed_axioms,axioms.compile,"Native reader source map");eq(NR.observed_axioms,axioms.audit,"Native reader audit map");eq(NR.native_costs,a.native_costs,"Native reader original cost tokens");eq(NR.attempt_native_costs,attempt.native_costs,"Native reader later original cost tokens");
  ok(NR.native_raw_file_count===24&&NR.separate_original_count===2&&NR.explicit_arguments===25&&NR.object_payload_locally_acquired===false&&NR.native_calls_by_verifier===0&&NR.provider_requests_by_verifier===0&&NR.accepted_dependency_native_calls===0&&NR.compiler_version_processes===0&&NR.new_global_resolution===false,"Native reader preserves exact scope and no-extra-work qualifications");
  pin(NR.component_binding_original_record,e.component_binding_original.record,"Native reader genuine binding");pin(NR.host_input_validation_original_record,e.host_input_validation_original.record,"Native reader genuine117th validation");
  ok(OR.complete_custody===true&&OR.whole_current_runtime_artifact_verified===true&&OR.exact_runtime_archive_verified===true&&OR.current_output_archive_body_requests===0&&OR.current_output_archive_bodies_held===false,"Complete outer custody remains distinct from unheld new output payload");
  eq(OR.observed_request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Exact observed one-time runtime intake counters");
  const artifact=OR.current_primary_artifact,ar=artifacts.artifacts.filter(x=>x.id===artifact.id);
  ok(ar.length===1&&ar[0].size_in_bytes===artifact.bytes&&ar[0].digest==="sha256:"+artifact.sha256&&ar[0].name===artifact.name&&ar[0].workflow_run.id===E.run_id&&ar[0].workflow_run.head_sha===E.source_commit,"Current output artifact exact metadata/source/run joins");
  return {
    schema:"p196-a0-consumer25-independent-actual-review-v1",status:"INDEPENDENT_ADMITTED_A0_CONSUMER25_TWO_FULL_ENDPOINTS",
    execution:E,source_records:FIXED,evidence_index_record:rec(I.actual.evidence_index.record),
    input_records:Object.fromEntries(Object.entries(I.actual).map(([k,v])=>[k,rec(v.record)])),
    original_log_record:rec(O.original_log.record),original_native_records:originalRecords,
    separate_original_records:{"receipts/current-component-binding.json":rec(e.component_binding_original.record),"receipts/host-input-validation.original.json":rec(e.host_input_validation_original.record)},
    selected_source:rec(row.source),selected_audit:rec(row.audit),selected_object:rec(newObject),selected_object_epoch:newObject,
    full_endpoints:row.endpoints,full_statements:row.full_statements,full_argument_counts:[13,12],explicit_arguments:25,
    original_parent_record:originalRecords["a0-consumer25-parent-validation.json"],original_acceptance_record:originalRecords["a0-consumer25-acceptance.json"],original_attempt_record:originalRecords["attempt-result.json"],original_final_stage_record:originalRecords["stage-results/03_default_official_replay.json"],
    complete_original_final_epoch:before,reusable_context:projection(before),reusable_counts:{objects:40,files:81},separate_sidecar_custody:sidecars,sidecar_context_installations:0,
    source_observed_axioms:axioms.compile,imported_audit_observed_axioms:axioms.audit,official_replay_same_object:true,
    native_costs:a.native_costs,attempt_native_costs:attempt.native_costs,lossless_original_number_tokens:numericTokens,
    runtime_original_record:originalRecords["runtime-original-validation.json"],runtime_validation:rt,
    physical_transport_record:rec(e.physical_transport_expected),protected_custody_files:binding.custody_files,current_output_artifact:artifact,current_complete_binding_record:rec(OR.current_complete_binding_record),
    accepted_dependency_native_calls:0,compiler_version_processes:0,native_calls_by_independent_reviewer:0,original_acquisitions_by_independent_reviewer:0,decoder_invocations_by_independent_reviewer:0,root_reader_reinvocations:0,
    object_payload_locally_acquired:false,source_and_audit_bodies_authenticated:true,new_global_resolution:false,
    authorship_disclosure:"The reviewer previously reviewed the native component source and ed100 native actual-reader source, but did not author their mathematics, controller or reader. This check independently joins complete genuine saved originals without replaying those readers or accepted native work.",
    qualification:"Only the two full13/full12 endpoints are admitted. The current object and full final epoch are worker-authenticated observations joined to genuine originals; the reviewer has not acquired or rehashed the output binary. Historical39 objects and38 sidecars remain unchanged custody. No global result, historical re-admission, missing original, extra process or version observation is inferred.",
    checks,check_count:checks.length
  };
}

function reviewA0Consumer25IndependentActual(input,U){return inspectA0IndependentOriginals(prepareA0IndependentReview(input,U));}
