/* Focused source/data/inverse gate. This never invokes any actual reader, decoder or native producer. */
function checkActual196Last1OuterControlsSource(I,U){
 const checks=[],need=(v,m)=>{if(!v)throw Error("Last1 outer source gate: "+m);checks.push(m);};
 const same=(a,b,m)=>need(U.equalLosslessValues(a,b),m),own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k);
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 const body=role=>{need(own(I.roles,role),"Source role "+role);const p=I.roles[role];need(own(I.pool,p.computed_git_blob),"Whole pooled role "+role);return I.pool[p.computed_git_blob].body;};
 const json=role=>JSON.parse(body(role));
 function exact(role,git){need(I.roles[role].computed_git_blob===git,"Literal selection "+role);}
 function literal(source,decl){const start=source.indexOf(decl);need(start>=0&&source.indexOf(decl,start+decl.length)<0,"Unique source declaration "+decl);const at=start+decl.length;let p=at,depth=0,quoted=false,escape=false;for(;p<source.length;p++){const c=source[p];if(quoted){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quoted=false;continue;}if(c==='"'){quoted=true;continue;}if(c==="{"||c==="[")depth++;if(c==="}"||c==="]"){depth--;if(depth===0)return JSON.parse(source.slice(at,p+1));}}throw Error("Unclosed literal "+decl);}
 function objectKeys(source,start,end){
  const a=source.indexOf(start);need(a>=0,"Concrete constructor "+start);const z=source.indexOf(end,a+start.length);need(z>a,"Concrete constructor end "+end);const t=source.slice(a+start.length,z),keys=[];let brace=1,paren=0,bracket=0;
  for(let i=0;i<t.length;i++){const c=t[i];if(c==='"'||c==="'"){const quote=c;let k="",j=i+1;for(;j<t.length;j++){if(t[j]==="\\"){k+=t[j]+t[++j];continue;}if(t[j]===quote)break;k+=t[j];}let n=j+1;while(/\s/.test(t[n]||"")&&n<t.length)n++;if(brace===1&&paren===0&&bracket===0&&t[n]===":")keys.push(k);i=j;continue;}if(c==="{")brace++;else if(c==="}")brace--;else if(c==="(")paren++;else if(c===")")paren--;else if(c==="[")bracket++;else if(c==="]")bracket--;else if(brace===1&&paren===0&&bracket===0&&/[A-Za-z_$]/.test(c)){let j=i+1;while(/[A-Za-z0-9_$]/.test(t[j]||"")&&j<t.length)j++;let n=j;while(/\s/.test(t[n]||"")&&n<t.length)n++;if(t[n]===":")keys.push(t.slice(i,j));i=j-1;}}
  return keys;
 }
 need(I.schema==="p196-actual196-last1-outer-controls-complete-source-input-v1"&&I.status==="SOURCE_ONLY_NO_CURRENT_EXECUTION_OR_FIXTURE","Source-only complete input schema/status");
 need(I.producer_author_gate_replayed===false&&Object.values(I.author_boundary).every(v=>v===0),"No actual, decoder, native, provider, fixture or old source-gate invocation");
 for(const [git,w]of Object.entries(I.pool)){need(typeof w.body==="string"&&w.record.computed_git_blob===git,"Whole pooled body "+git);U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record,"Pooled source");checks.push("Whole byte-authenticated source "+git);}
 for(const [role,r]of Object.entries(I.roles))same(I.pool[r.computed_git_blob].record,r,"Role and complete pool identity "+role);
 U.assertIdentity(U.rawIdentity(U.utf8Encode(I.utility.body,33554432)),I.utility.record,"Exact public utility");need(I.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Literal existing lossless utility");
 const selected={host_source:"4f245468d8a9133b48d14684b5a69be88ba8685f",host_spec:"96bb08b38b059c9d605946ce5e5dfeffbe0d7645",host_workflow:"a795ae8eb3c1a55176079ef5f4c513bc1a239e10",inactive_activation:"9ec4d031641f5280c42b08f097e26efecb742f0f",native_controller:"1abc9365ef175eaecf4037e65558a28f0d5900c7",native_scope:"63e313bab947d0d8f40047ca36205fc5c691e192",native_inactive:"a491117bd2acd4dbc62238e81d1560a3e3038174",parent_authority:"013d2e9b0ca67af8319e961f829375a7b59cd75c",accepted395_authority:"b6ef1562475604b15296a2a87ff3b8bedb1c5e94"};
 for(const [role,git]of Object.entries(selected))exact(role,git);
 for(const [role,git]of Object.entries({binding_decoder:"a13a1027d628436e2c24ef7b6be74045f9343b6c",generic_decoder:"f0b23dd08e96aaad9b3dd705396340ac211bfee1",native_reader:"31695476311a5b74fef74067fe6604b6be8eb070",native_template:"6d7241602b371fc59f0818560806a3b01546baa8",native_recipe:"e53c37d4d3171d932d9d274d005bba4136be944e",host_api:"a37c2c89100c8525c49a9c9deb984eeef6fe9e8e",donor_reader:"d6017b3c033e5c151c28e099d0460dc47315d08b",donor_template:"374946503bc1a2505febbb6594a717127d249b77"}))exact(role,git);
 const spec=json("host_spec"),scope=json("native_scope"),activation=json("inactive_activation"),inactiveNative=json("native_inactive"),api=json("host_api"),parent=json("parent_authority"),past=json("accepted395_authority"),T=json("outer_template"),RT=json("ray_template"),C=json("contract"),R=json("recipe"),NT=json("native_template");
 const H=body("host_source"),N=body("native_controller"),O=body("outer_reader"),D=body("ray_decoder"),B=body("binding_decoder");
 new Function(O+";return verifyActual196Last1AfterFull28Outer;");
 new Function(D+";return decodeAccepted399RayOleanOriginal;");
 checks.push("Only JS syntax construction; neither reader body invoked");
 need(spec.schema==="p196-actual196-last1-after-full28-host-spec-v1"&&spec.state==="ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1","Literal operative source state");
 need(H.includes('spec["state"] == "ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1"')&&H.includes('activation["state"] == "ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1"'),"Both selected entry state predicates match");
 need(activation.state==="INACTIVE_SOURCE_ONLY"&&["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>activation[k]===null)&&Object.values(spec.future).every(v=>v===null),"No unobserved current activation/output bound");
 same(literal(O,"const FIXED="),Object.fromEntries(Object.keys(selected).map(k=>[k,I.roles[k]])),"Actual outer exact nine-role byte constants");
 same(literal(O,"const PARENT_REPORTED="),spec.parent,"Every parent role and original artifact name matches selected producer");
 need(spec.parent.artifact_name==="foundation-high-ray28-current395-52159488051-1"&&spec.parent.artifact.id===17995883372&&spec.parent.artifact.bytes===3680759268,"Correct distinct physical399 subject");
 same(parent.current_output_artifact,{...spec.parent.artifact,name:spec.parent.artifact_name},"Whole genuine399 adoption artifact join");
 same(parent.current_complete_binding_record,spec.parent.primary_binding_record,"Whole genuine399 original binding join");
 same(parent.execution,{...Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,spec.parent[k]])),terminal_outcome:"SUCCESS"},"Current parent execution uses genuine success");
 same(past.execution,scope.parent395.execution,"Historical395 failure provenance remains separate");
 same(past.cumulative_conservative_debit,scope.prior_native_costs,"Ancestry4/231/157 historical debit");
 same(scope.prior_native_costs,{attempts:4,wall_seconds:231,cpu_seconds:157},"Fixed original ancestry cumulative charge");
 same(spec.native_prior_debits,scope.prior_native_costs,"Exact host/native debit");
 same(spec.native_group_caps,scope.native_group_caps,"Exact host/native group caps");same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Unchanged finite1200 limits");
 same(spec.native_limits,scope.limits,"All literal per-process limits");same(spec.runtime,scope.runtime,"All literal R95 fields");
 need(scope.targets.length===1&&scope.targets[0].full_statements.length===1&&scope.targets[0].full_statements[0].explicit_arguments===5,"Single full5 target");
 same(spec.component.native_counts,scope.counts,"Whole native count table");
 same([scope.counts.retained_parent_objects,scope.counts.retained_parent_context_files,scope.counts.initial_context_objects,scope.counts.initial_context_files,scope.counts.final_context_objects,scope.counts.final_context_files],[3,8,3,10,4,11],"Exact accepted/initial/final project context");
 need(scope.counts.native_stages===3&&scope.output_contract.success_raw_members===31&&scope.output_contract.separate_host_originals===2,"Exact31+2 and three native stages");
 same(spec.component.binding_keys,Object.keys(inactiveNative),"Exact24 binding key order");
 need(spec.component.binding_keys.length===24&&spec.component.direct_input_paths.length===13&&new Set(spec.component.direct_input_paths).size===13,"Fixed native24/direct13");
 const madeBinding=objectKeys(H,"        binding = {","        require(set(binding)");
 same(madeBinding.slice().sort(),spec.component.binding_keys.slice().sort(),"Actual producer binding constructor exact24");
 const madeValidation=objectKeys(H,"        validation = {",'        member = "receipts/host-accepted395-input-validation.json"');
 same(madeValidation.slice().sort(),spec.host_input_validation_contract.required_fields.slice().sort(),"Actual producer validation constructor exact37");
 same(spec.host_input_validation_contract.required_fields,scope.host_input_validation_contract.required_fields,"Host/native exact37 schema fields");
 same(api.input_validation,spec.host_input_validation_contract,"Underscore input_validation API key is literal");
 need(O.includes("same(r.original_stage03_context,oldStage.context_after")&&O.includes("same(r.parent_execution,physicalParent")&&O.includes("same(r.accepted395_execution,scope.parent395.execution"),"Lossless original395 versus current physical399 role joins");
 need(O.includes("host_input_validation_original:{record:validationOriginal.record,body:validationOriginal.body}")&&!O.includes("foundation_copy_original:"),"Native bridge uses the complete validation original, no donor Foundation-copy field");
 const bridge=objectKeys(O,"const bridge=nativeReady?{","}:null;");
 same(bridge.slice().sort(),Object.keys(NT.external_expected).slice().sort(),"Exact22 native bridge keys");
 need(bridge.length===22&&O.includes("host_run_binding_record:norm(I.activation.record)")&&O.includes("job_name:spec.workflow.job_key"),"Activation record and workflow job key are operative bridge roles");
 need(O.includes("host_actual_output_review:null")&&NT.external_expected.host_actual_output_review===null,"Whole saved actual outer result must supply future admission bridge identity");
 for(const [k,v]of Object.entries(NT.external_expected))need(v===null,"Native template current field NULL "+k);
 need(NT.raw_files===null,"Native raw originals not fabricated");
 same(T.fixed,Object.fromEntries(Object.keys(selected).map(k=>[k,I.pool[I.roles[k].computed_git_blob]])),"Outer template full fixed source bodies");
 same(T.historical.stage03,I.pool[spec.accepted395.stage03_record.computed_git_blob],"Whole original395 stage03 body retained");
 same(T.decoder_sources.binding,I.pool[I.roles.binding_decoder.computed_git_blob],"Root separate decoder exact full source");
 same(T.decoder_sources.ray,I.pool[I.roles.ray_decoder.computed_git_blob],"Separate binary reader exact full source");
 for(const k of ["execution","runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","ray_decoder","artifacts_metadata_original","original_log_acquisition_requests","current_output_archive_body_requests","current_output_archive_bodies_held"])need(T[k]===null,"Outer current original remains NULL "+k);
 need(RT.original_log===null&&Object.values(RT.expected).every(v=>v===null),"Separate ray input remains NULL");
 same(T.source_verifier,I.roles.outer_reader,"Template selects exact reader");same(RT.decoder,I.roles.ray_decoder,"Ray template selects exact decoder");
 const knownSource=new Map(I.producer_runtime_files.map(r=>[r.path,r.record]));
 need(I.producer_runtime_files.length===37&&knownSource.size===37&&spec.source_files.length===33&&spec.source_file_count===33&&spec.source_preflight_count===36&&spec.source_runtime_file_count===37,"Complete37 runtime/36 preflight/33 supplied closure");
 for(const r of I.producer_runtime_files){need(I.pool[r.pool_key]!==undefined,"Complete runtime body "+r.path);same(I.pool[r.pool_key].record,r.record,"Runtime identity "+r.path);}
 for(const r of spec.source_files){need(knownSource.has(r.path),"Supplied source path "+r.path);same(knownSource.get(r.path),r.record,"Exact supplied source identity "+r.path);}
 need(H.includes('selected_files":len(source["source_records"])')&&O.includes("s.selected_files===36")&&O.includes("s.selected_files===spec.source_preflight_count"),"Concrete source marker count join");
 for(const title of api.workflow_steps)need(body("host_workflow").includes(title),"Literal selected workflow step "+title);
 const expectedRaw=[...scope.output_contract.extra_native_members];
 for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;expectedRaw.push(n+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedRaw.push("stages/"+n+"/"+tail);}
 for(const n of scope.output_contract.native_stage_prefixes){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedRaw.push("stages/"+n+"/"+tail);for(const p of ["stage-inputs","stage-results"])expectedRaw.push(p+"/"+n+".json");}
 need(expectedRaw.length===31&&new Set(expectedRaw).size===31,"Exact31 success member set derived from producer");
 need(O.includes("for(let i=1;i<=3;i++)")&&O.includes("expectedNative.length===31")&&O.includes('["before-native","after-native"]')&&O.includes("native.files.length<=31"),"Actual transport reader exact three-stage/both-compiler native31 bounds");
 for(const n of scope.output_contract.extra_native_members)need(O.includes(n)&&N.includes(n),"Exact extra native original "+n);
 need(!O.includes("completeNative49")&&!O.includes("foundation_copy_original")&&!O.includes('i<=6'),"Removed donor49/two-module/copy bridge assumptions");
 for(const name of ["ACTUAL196_LAST1_SOURCE","ACTUAL196_LAST1_CUSTODY","ACTUAL196_LAST1_HOST_FAILURE"])need(H.includes(name)&&O.includes(name),"Exact original current host marker "+name);
 need(N.includes("ACTUAL196_LAST1_ATTEMPT")&&O.includes('marker("ACTUAL196_LAST1_ATTEMPT")'),"Exact native attempt marker");
 for(const k of ["current_input_validation_record","current_carrier_record","current_physical_parent_execution","new_source_audit_files"])need(O.includes("parentNative."+k),"Current parent validation output joins "+k);
 const nativeHelper=I.pool[spec.component.parent_helper.computed_git_blob].body;
 for(const k of ["current_input_validation_record","current_physical_parent_execution"])need(nativeHelper.includes('"'+k+'"'),"Actual helper emits "+k);
 need(N.includes('"new_source_audit_files": 2')&&N.includes('"current_carrier_record": self.carrier_record'),"Controller emits native parent adaptation fields");
 for(const k of ["current_input_validation_record","whole_current_carrier","full28_native_costs_included","continuation395_native_history"])need(N.includes('"'+k+'"')&&O.includes(k),"Exact current attempt/acceptance key "+k);
 same(C.root_approval.selected,literal(O,"const FIXED="),"Root approval has exact selected source roles");
 need(C.root_approval.schema==="p196-root179-actual196-last1-complete-source-approval-v1"&&C.root_approval.status==="ROOT_SOURCE_APPROVED_FOR_SINGLE_ACTIVATION"&&O.includes(C.root_approval.schema),"Agreed source-approval contract");
 need(C.fresh_clearance.schema==="p196-root179-actual196-last1-current399-first-intake-clearance-v1"&&C.fresh_clearance.status==="FRESH_METADATA_CONFIRMED_ORIGINAL399_UNREQUESTED"&&O.includes(C.fresh_clearance.schema),"Agreed fresh first-intake clearance");
 same(C.fresh_clearance.parent_artifact,spec.parent.artifact,"Fresh clearance exact current399 only");same(C.fresh_clearance.parent_authority_record,spec.parent.runtime_authority_record,"Clearance exact399 Root authority");
 need(C.fresh_clearance.base_commit===null&&O.includes("clearance.base_commit===e.base_commit"),"Dynamic future clean base, never guessed source identity");
 same(C.native_bridge.fields,Object.keys(NT.external_expected),"Declared exact native22 interface");
 for(const [name,record]of Object.entries(C.selected))if(I.roles[name])same(record,I.roles[name],"Contract selected "+name);
 need(C.current_execution_and_materialization.execution===null&&C.current_execution_and_materialization.all_current_originals===null,"Contract no future observations");
 const cfg=spec.ray_binary_export,fixedRay=literal(D,"const FIXED=");
 same(fixedRay.config,cfg,"Binary reader whole literal exporter policy");same(fixedRay.parent_artifact,spec.parent.artifact,"Binary reader current parent descriptor");same(fixedRay.parent_root,spec.current399_context_custody.root_record,"Binary reader exact final399 Root");same(fixedRay.parent_peer,spec.current399_context_custody.peer_record,"Binary reader exact final399 peer");
 need(cfg.record.bytes===602216&&cfg.record.computed_git_blob==="c8b6795efb31e5be4b10d73fafafc27c185ab55f"&&cfg.record.sha256==="cff119123094709c374f006a5255ea666c1781b357fd114863ea7478d89a8253","Exact already-admitted ray binary identity");
 need(Math.ceil(cfg.record.bytes/cfg.chunk_raw_bytes)===50&&cfg.record.bytes-49*cfg.chunk_raw_bytes===104,"Exact50 chunks with104-byte final extent");
 need(cfg.transfer_id===9700000000&&cfg.raw_byte_cap===1048576&&cfg.console_byte_cap===2097152&&cfg.chunk_raw_bytes===12288&&cfg.chunk_base64_bytes===16384&&cfg.wall_seconds===20&&cfg.maximum_files===1,"Literal finite ray delivery bounds");
 same(api.ray_binary_export,cfg,"Producer API exact ray policy");
 const rayHeader=literal(D,'const headerKeys=');
 same(rayHeader,api.ray_binary_frames.header_fields,"Binary reader exact17 BEGIN header fields");
 need(rayHeader.length===17&&D.includes('keys(v,[...headerKeys,"status"],"binary COMPLETE")'),"Exact COMPLETE adds only status");
 const emittedRay=objectKeys(H,'            header = {"schema":cfg["schema"],**source,','            emit("BEGIN",header)');
 same(["schema","source_commit","run_id","attempt",...emittedRay].filter((x,i,a)=>a.indexOf(x)===i).sort(),rayHeader.slice().sort(),"Actual producer ray header plus three environment source fields");
 const rayReportStart='  keys(report,',rayReport=literal(D,rayReportStart);
 const emittedReport=objectKeys(H,'    report = {"schema":cfg["schema"],"status":\n        "COMPLETE_AUTHENTICATED_ACCEPTED_RAY_OLEAN_BYTES"','    record = new_json(out/cfg["receipt"],report,out)');
 same(["schema","status","source_commit","run_id","attempt",...emittedReport].filter((x,i,a)=>a.indexOf(x)===i).sort(),rayReport.slice().sort(),"Actual producer whole ray report field set");
 need(!D.includes("utf8Decode(")&&D.includes("U.encodeCanonicalBase64(raw)")&&D.includes("U.decodeCanonicalBase64(v.base64)"),"Binary is canonical base64 only, never UTF8 decoded");
 need(D.includes('U.assertIdentity(U.rawIdentity(raw),cfg.record')&&D.includes("complete original header equals BEGIN")&&D.includes("strict serial binary chunk index/count"),"Exact complete binary hash, provenance and ordered chunks");
 need(D.includes('U.assertIdentity(logRecord,norm(expected.log_record)')&&D.includes('expected.require_complete==="boolean"'),"Explicit whole LOG and diagnostic/complete requirement");
 need(D.includes("report.raw_frame_console_bytes===frameBytes-size")&&D.includes("frames.length<53")&&D.includes("frameBytes<=cfg.console_byte_cap"),"Exact binary frame count/console accounting");
 need(D.includes("report.current_execution===null")&&D.includes("PRESENT_ACCEPTED_RAY_ORIGINAL_ONLY_NO_COMPLETE_DELIVERY_CLAIM")&&D.includes("missing_bytes_synthesized:0"),"Honest missing and partial original delivery semantics");
 need(O.includes("ray.delivery_complete===rayComplete")&&O.includes('req(rayComplete,"Successful whole custody includes requested exact admitted ray binary delivery")'),"Outer success joins separately authenticated binary delivery");
 need(O.includes("decoder_invocations_by_verifier:0")&&O.includes("mathematical_admission:false")&&O.includes("additional_native_members:0")&&O.includes("additional_binding_members:0"),"No outer decoder execution or new mathematical/native credit");
 need(B.includes("expected.log_record")&&B.includes("BOTH_CURRENT_BINDING_AND_INPUT_VALIDATION_ORIGINALS_EXPORTED")&&B.includes("9600000000"),"Root decoder exact mandatory original LOG/roles/IDs");
 for(const n of spec.host_binding_export.members)need(B.includes(n)&&O.includes(n),"Exact separate member "+n);
 for(const step of R.steps.filter(s=>s.expression)){need(step.expression.includes("input.original_log.body"),"Recipe passes actual LOG body "+step.order);if(step.order===2)need(step.expression.includes("expectedLog: input.original_log.record"),"Generic LOG pin option");else need(step.expression.includes("log_record: input.original_log.record"),"Separate exact log_record option "+step.order);}
 need(R.current_execution===null&&R.current_original_log===null&&R.current_output_artifacts===null&&R.current_native_result===null,"Recipe retains all actual originals unbound");
 U.assertIdentity(U.rawIdentity(U.utf8Encode(I.inverse.body,33554432)),I.inverse.record,"Whole new inverse");
 const inv=JSON.parse(I.inverse.body);need(inv.pair_count===6&&inv.pairs.length===6,"Complete six source derivations");
 let spans=0;
 for(const pair of inv.pairs){
  const before=pair.before?I.pool[pair.before.computed_git_blob].body:"",after=I.pool[pair.after.computed_git_blob].body;
  if(pair.before)same(I.pool[pair.before.computed_git_blob].record,pair.before,"Whole inverse before "+pair.role);same(I.pool[pair.after.computed_git_blob].record,pair.after,"Whole inverse after "+pair.role);
  let forward="",backward="",bi=0,ai=0;
  for(const h of pair.spans){
   need(Number.isSafeInteger(h.before_offset)&&Number.isSafeInteger(h.after_offset)&&h.before_offset>=bi&&h.after_offset>=ai,"Nonoverlapping positioned span "+pair.role);
   need(before.slice(h.before_offset,h.before_offset+h.deleted.length)===h.deleted&&after.slice(h.after_offset,h.after_offset+h.inserted.length)===h.inserted,"Exact deleted/inserted whole source span "+pair.role);
   need(U.utf8Encode(before.slice(0,h.before_offset),33554432).length===h.before_byte_offset&&U.utf8Encode(after.slice(0,h.after_offset),33554432).length===h.after_byte_offset,"Exact UTF8 and code-unit positions "+pair.role);
   forward+=before.slice(bi,h.before_offset)+h.inserted;backward+=after.slice(ai,h.after_offset)+h.deleted;
   bi=h.before_offset+h.deleted.length;ai=h.after_offset+h.inserted.length;spans++;
  }
  forward+=before.slice(bi);backward+=after.slice(ai);need(forward===after&&backward===before,"Whole forward and inverse byte-preserving reconstruction "+pair.role);
 }
 need(spans===inv.span_count&&spans===95,"Exact all95 reversible source positions");
 same(inv.unchanged.native_reader,I.roles.native_reader,"Native reader stays literal");same(inv.unchanged.native_template,I.roles.native_template,"Native template stays literal");same(inv.unchanged.root_binding_decoder,I.roles.binding_decoder,"Root decoder stays literal");
 return{schema:"p196-actual196-last1-outer-controls-author-source-checks-v1",status:"PASS_SOURCE_ONLY_ACTUAL_AND_DECODER_UNINVOKED",checks,check_count:checks.length,selected:Object.fromEntries(["outer_reader","outer_template","ray_decoder","ray_template","contract","recipe"].map(k=>[k,I.roles[k]])),producer:spec.parent,context:{accepted:[3,8],initial:[3,10],final:[4,11]},native_originals:31,separate_originals:2,ray_binary_bytes:602216,ray_binary_chunks:50,source_preflight_files:36,runtime_files:37,source_pool_bodies:Object.keys(I.pool).length,inverse_pairs:6,inverse_spans:spans,future_current_fields_null:true,actual_reader_invocations:0,decoder_invocations:0,fixture_invocations:0,native_invocations:0,provider_original_requests:0,archive_requests:0,ref_mutations:0,historical_source_gates_replayed:0,authorship_disclosure:"CurrentGaps authored the new outer controls and separate ray decoder, and the previously reviewed last1 native producer. Root authored the retained binding decoder; StripStatesReview authored the outer runtime; ZeroGapReview authored the unchanged native actual reader. This gate is author source validation, not independent review or actual execution."};
}
