function checkFoundationHighRay28OuterControlsSource(I,U){
const checks=[];const ok=(v,m)=>{if(!v)throw Error("Full28 outer source: "+m);checks.push(m);};
const same=(a,b,m)=>ok(U.equalLosslessValues(a,b),m);
const pin=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const hash=b=>U.rawIdentity(U.utf8Encode(b,33554432));
ok(I.schema==="p196-foundation-high-ray28-actual-outer-source-input-v1","Exact complete source-input schema");
U.assertIdentity(hash(I.inverse.body),pin(I.inverse.record),"Complete source inverse bytes");
const inverse=JSON.parse(I.inverse.body),pool={...inverse.pool,...I.support_pool};
for(const [key,w]of Object.entries(pool)){U.assertIdentity(hash(w.body),pin(w.record),"Whole pooled body "+key);ok(hash(w.body).computed_git_blob===key,"Pool key is exact Git identity "+key);}
function read(role){const p=I.roles[role];ok(!!p,"Declared source role "+role);const w=pool[pin(p).computed_git_blob];ok(w&&typeof w.body==="string","Complete source body "+role);U.assertIdentity(hash(w.body),pin(p),"Selected source "+role);return w;}
const V=read("outer_verifier").body,D=read("binding_decoder").body,T=JSON.parse(read("actual_template").body),C=JSON.parse(read("contract").body),R=JSON.parse(read("recipe").body);
const H=read("fixed_host_source").body,S=JSON.parse(read("fixed_host_spec").body),W=read("fixed_host_workflow").body,A=JSON.parse(read("fixed_inactive_activation").body);
const NC=read("fixed_native_controller").body,NS=JSON.parse(read("fixed_native_scope").body),NB=JSON.parse(read("fixed_native_inactive").body),PA=JSON.parse(read("fixed_parent_authority").body),FA=JSON.parse(read("fixed_foundation_authority").body);
const API=JSON.parse(read("native_api").body),NO=JSON.parse(read("native_output_contract").body),NT=JSON.parse(read("native_actual_template").body);
const O=read("donor_outer").body,OD=read("donor_binding_decoder").body,G=read("generic_decoder").body;
const fixed=JSON.parse(V.match(/^const FIXED=(\{.*\});$/m)[1]),reported=JSON.parse(V.match(/^const PARENT_REPORTED=(\{.*\});$/m)[1]);
same(Object.keys(fixed).sort(),Object.keys(T.fixed).sort(),"Exact nine fixed source roles");
for(const [role,record]of Object.entries(fixed)){U.assertIdentity(record,pin(I.roles["fixed_"+role]),"Reader fixed source "+role);U.assertIdentity(hash(T.fixed[role].body),record,"Template whole selected source "+role);}
same(reported,I.known_past_metadata,"Exact reported parent metadata is preserved separately from unheld archive payload");
ok(fixed.host_source.computed_git_blob==="370b1217e3700efbd092e22e9d20400907122165"&&fixed.host_spec.computed_git_blob==="8c8e9c1559b234d56fe4bebdcef3ac72221f2968"&&fixed.parent_authority.computed_git_blob==="8413018e368d9c2ec3210c096802906d55b34f51","Exact final authority-bound producer");
Function(V);Function(D);Function(G);ok(true,"Selected JavaScript definitions parse without invoking any actual reader or decoder");

ok(inverse.pairs.length===5&&inverse.coordinate_system==="ECMASCRIPT_UTF16_OFFSETS","Full five-pair source inverse");
let stageCount=0,positionCount=0;
for(const pair of inverse.pairs){
 ok(pair.stages.length>0,"Nonempty ordered source construction "+pair.role);
 let current=pool[pin(pair.before).computed_git_blob].body;
 for(const stage of pair.stages){
  same(hash(current),pin(stage.before),"Exact before body "+pair.role+"/"+stage.stage);
  const after=pool[pin(stage.after).computed_git_blob].body;
  let forward=current,backward=after;
  for(const p of [...stage.positions].reverse()){
   ok(forward.slice(p.before_offset,p.before_offset+p.removed.length)===p.removed,"Forward positioned source span "+pair.role+"/"+stage.stage);
   forward=forward.slice(0,p.before_offset)+p.inserted+forward.slice(p.before_offset+p.removed.length);
   ok(backward.slice(p.after_offset,p.after_offset+p.inserted.length)===p.inserted,"Inverse positioned source span "+pair.role+"/"+stage.stage);
   backward=backward.slice(0,p.after_offset)+p.removed+backward.slice(p.after_offset+p.inserted.length);
  }
  ok(forward===after&&backward===current,"Complete reversible source stage "+pair.role+"/"+stage.stage);
  current=after;stageCount++;positionCount+=stage.positions.length;
 }
 same(hash(current),pin(pair.after),"Exact selected full body "+pair.role);
 same(pin(pair.after),pin(I.roles[pair.role]),"Inverse selects complete output role "+pair.role);
}
same(inverse.counts,{pairs:5,stages:stageCount,positions:positionCount,complete_pool_bodies:Object.keys(inverse.pool).length},"Exact declared complete inverse totals");
ok(stageCount===30&&positionCount===140,"Preserved complete draft and final source construction");
ok(I.construction_notes.length===1&&I.construction_notes[0].selected_source_mutated===false,"Pre-invocation construction expectation correction retained");
for(const [k,v]of Object.entries(I.operations))ok(v===0,"No forbidden source-stage invocation "+k);
ok(I.source_checker_invocations_before_this_gate===2&&I.prior_source_failures.length===2,"Two preserved source-only failures: parent-name source defect and RegExp.exec checker false positive");
ok(I.authorship.independent_review_of_this_packet===false&&I.authorship.prior_involvement.includes("Full28 native component author"),"Source authorship and prior producer involvement disclosed");
const rows=I.producer_runtime_files,byPath=Object.fromEntries(rows.map(r=>[r.path,r.record]));
ok(rows.length===28&&Object.keys(byPath).length===28,"Complete28-file producer runtime path bijection");
for(const row of rows){const w=pool[pin(row.record).computed_git_blob];ok(w&&hash(w.body).computed_git_blob===pin(row.record).computed_git_blob,"Exact runtime body "+row.path);}
ok(S.source_files.length===24&&S.source_preflight_count===27,"24 supplied sources and27 preflight records");
for(const row of S.source_files)U.assertIdentity(pin(byPath[row.path]),pin(row),"Supplied source row "+row.path);
for(const [path,role]of [[S.workflow.controller_path,"host_source"],[S.workflow.spec_path,"host_spec"],[S.workflow.inactive_path,"host_workflow"],[S.workflow.activation_path,"inactive_activation"]])U.assertIdentity(pin(byPath[path]),fixed[role],"Exact producer own role "+role);
ok(H.includes('SPEC_GIT = "'+fixed.host_spec.computed_git_blob+'"'),"Host embeds exact selected specification");
ok(W.includes(fixed.host_source.computed_git_blob)&&W.includes(fixed.host_spec.computed_git_blob),"Workflow pins selected host and specification");
same({controller_git_blob:A.controller_git_blob,spec_git_blob:A.spec_git_blob,workflow_git_blob:A.workflow_git_blob},{controller_git_blob:fixed.host_source.computed_git_blob,spec_git_blob:fixed.host_spec.computed_git_blob,workflow_git_blob:fixed.host_workflow.computed_git_blob},"Inactive exact dependent source pins");

ok(S.state==="ROOT_BOUND_CURRENT395_RUNTIME_FOR_HIGH_RAY28"&&S.root_authority_source_pending===false&&S.component_source_files_pending===false,"Selected entry applicability matches bound parent state");
ok(H.includes('spec["state"] == "ROOT_BOUND_CURRENT395_RUNTIME_FOR_HIGH_RAY28"'),"Literal producer entry predicate uses the selected state");
same(PA.current_execution,reported.execution,"Genuine parent execution from preserved original observation");
same(PA.primary_artifact,{...S.parent.artifact,name:S.parent.artifact_name},"Authority named-artifact versus transport three-field role");
same(S.parent.artifact,reported.artifact,"Exact reported parent transport subject");
same(pin(S.parent.runtime_authority_record),fixed.parent_authority,"Operative runtime-authority field");
ok(PA.source_preflight_record===null&&PA.host_result_record===null,"Unheld parent source/result records remain NULL");
ok(H.includes('a["source_preflight_record"] is None')&&H.includes('a["host_result_record"] is None'),"Producer explicitly preserves artifact-only record boundary");
for(const key of ["primary_binding_record","terminal_jobs_record","artifact_metadata_record","current_input_validation_record"])same(pin(PA[key]),pin(reported[key]),"Parent exact observed receipt "+key);
same(pin(PA.original_parent_activation_record),pin(reported.activation_record),"Exact original parent activation");
ok(PA.payload_files===389&&PA.regular_files===390&&S.parent.payload_files===389&&S.parent.regular_files===390,"Exact current395389+binding inventory");
same(PA.producer,Object.fromEntries(["host","spec","workflow","source_records"].map(k=>[k,S.producer[k]])),"Whole past producer dictionary matches authority");
ok(S.producer.source_records[S.producer.workflow.inactive_path].computed_git_blob==="597eb1ee3ef6c2f24a57fad2b57a96a64bbd84ab","Past workflow identity is the source row, not the workflow metadata dictionary");
ok(!H.includes('producer["workflow"]["computed_git_blob"]')&&H.includes('producer["source_records"][producer["workflow"]["inactive_path"]]'),"Closed workflow metadata versus byte-record seam");
ok(!V.includes("p.recovery_authority_record")&&!V.includes("p.root_admission_record")&&V.includes("p.runtime_authority_record"),"No inherited wrong parent authority selector");
ok(!V.includes("I.bound_sources")&&!Object.prototype.hasOwnProperty.call(T,"bound_sources"),"Final actual reader permits no open producer substitution");
for(const[k,v]of Object.entries(T.execution))ok(v===null,"Future current execution NULL "+k);
for(const key of ["runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original"])ok(T[key]===null,"Genuine current original remains absent "+key);
ok(T.original_log_acquisition_requests===0&&T.current_output_archive_body_requests===0&&T.current_output_archive_bodies_held===false,"Source template performs no original acquisition");
for(const[k,v]of Object.entries(S.future))ok(v===null,"Runtime future execution/output NULL "+k);
for(const key of ["base_commit","root_host_review","fresh_carrier_clearance"])ok(A[key]===null,"Inactive current authority NULL "+key);
const cp=PA.completed_prefix,policy=S.parent_context_custody.completed_prefix_contract;
same(Object.keys(cp).sort(),policy.required_fields.slice().sort(),"Exact completed-prefix authority block");
ok(cp.accepted_objects===3&&cp.accepted_files===8&&Object.keys(cp.accepted_context).length===8,"Separate historical accepted8 context");
const stageBytes=U.utf8Encode(cp.original_stage03_body,33554432);U.assertIdentity(U.rawIdentity(stageBytes),pin(cp.original_stage03_record),"Whole raw historical stage03 retained");
const stage=U.parseLosslessJSON(cp.original_stage03_body).value;
ok(Object.keys(stage.context_after).length===10,"Complete lossless original ten-file epoch");
for(const[name,r]of Object.entries(cp.accepted_context))same(pin(r),pin(stage.context_after[name]),"Historical byte projection only "+name);
same(Object.keys(stage.context_after).filter(n=>!Object.prototype.hasOwnProperty.call(cp.accepted_context,n)).sort(),cp.excluded_uncompiled_context_paths.slice().sort(),"Only two original pending wrapper text paths excluded");
same(cp.cumulative_native_prior_costs,{attempts:4,wall_seconds:231,cpu_seconds:157},"Parent ancestry cumulative history retained separately");
ok(S.parent_context_custody.installed_into_new_native_context===false&&S.parent_context_custody.native_admission_claimed===false,"No parent prefix installation or new acceptance");

same(NS.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"Literal new full28 prior0");
same(S.native_prior_debits,NS.prior_native_costs,"Historical ancestry debit never enters full28");
same(NS.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Literal1200 group caps");
same(S.native_group_caps,NS.native_group_caps,"Host/native cap equality");
same(S.native_limits,NS.limits,"Process limits remain exact");
same(S.runtime,NS.runtime,"Exact R95 runtime");
same(FA.runtime,NS.runtime,"Existing Foundation compatibility runtime");
same(pin(S.runtime_archive_record),pin(NS.exact_runtime_zip_record),"Direct runtime ZIP exact identity");
same(S.foundation.context,NS.foundation_context,"Only Foundation source/object copied");
same(S.component.native_counts,NS.counts,"Whole native count table literal");
same([NS.counts.fresh_modules,NS.counts.new_full_endpoints,NS.counts.explicit_arguments,NS.counts.native_stages],[2,2,28,6],"Exact two full14/six-stage scope");
same([NS.counts.retained_parent_objects,NS.counts.retained_parent_context_files,NS.counts.initial_context_objects,NS.counts.initial_context_files,NS.counts.final_context_objects,NS.counts.final_context_files],[1,2,1,6,3,8],"Strict1/2 to1/6 to3/8");
same(Object.keys(NB).sort(),S.component.binding_keys.slice().sort(),"Exact23 native binding keys");
ok(S.component.binding_keys.length===23&&V.includes("Object.keys(b).length===23"),"No donor24-field inheritance");
same(NS.foundation_copy_contract,Object.fromEntries(["schema","status","required_fields","qualification"].map(k=>[k,S.foundation_copy_contract[k]])),"Exact copy30 contract");
ok(NS.foundation_copy_contract.required_fields.length===30,"Copy30 field count");
for(const key of NS.foundation_copy_contract.required_fields)ok(V.includes(key),"Reader covers copy field "+key);
ok(V.includes("r.current_runtime_archive_record")&&V.includes("r.historical_compact_record")&&!V.includes("r.compact_fully_authenticated"),"Direct runtime versus historical compact provenance");
const names=[...NS.output_contract.extra_native_members];
for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;names.push(n+".json");for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])names.push("stages/"+n+"/"+t);}
for(let i=1;i<=6;i++){const n=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])names.push("stages/"+n+"/"+t);for(const d of ["stage-inputs","stage-results"])names.push(d+"/"+n+".json");}
same(names.slice().sort(),C.native.exact_member_names.slice().sort(),"Exact49 originals from literal producer");
ok(names.length===49&&new Set(names).size===49&&V.includes("i<=6")&&V.includes("native.files.length<=49"),"Six fresh stage bundles and both compiler observations");
for(const n of NS.output_contract.extra_native_members)ok(V.includes(n)&&NC.includes(n),"Native extra receipt "+n);
same(C.bridge_keys,Object.keys(NT.external_expected),"Exact22-field separate native bridge");
ok(Object.keys(NT.external_expected).length===22&&Object.values(NT.external_expected).every(v=>v===null)&&NT.raw_files===null,"Native template remains entirely uninvoked and NULL-current");
for(const key of Object.keys(NT.external_expected))ok(V.includes(key+":"),"Exact bridge external "+key);
ok(V.includes("host_actual_output_review:null"),"Actual Root outer review remains a later bridge prerequisite");

let expectedDecoder=OD;
for(const[a,b]of [["decodeCriticalAncestry3BindingCopyOriginals","decodeFoundationHighRay28BindingCopyOriginals"],["Critical ancestry3 binding and copy originals: ","Foundation high14 ray14 binding and copy originals: "],["ANCESTRY3_HOST_BINDING","HIGH_RAY28_HOST_BINDING"],["9100000000","9500000000"],["p196-critical-ancestry3-host-original-binding-copy-export-v1","p196-foundation-high-ray28-host-original-binding-copy-export-v1"],["p196-critical-ancestry3-host-binding-copy-originals-decoded-v1","p196-foundation-high-ray28-host-binding-copy-originals-decoded-v1"]])expectedDecoder=expectedDecoder.split(a).join(b);
ok(D===expectedDecoder,"Separate decoder is the exact six-literal donor adaptation");
const cfg=S.host_binding_export;
same(cfg.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Exact two separate original roles");
ok(cfg.prefix==="HIGH_RAY28_HOST_BINDING"&&cfg.first_transfer_id===9500000000&&cfg.schema==="p196-foundation-high-ray28-host-original-binding-copy-export-v1","Exact framing namespace and transfer slots");
same([cfg.chunk_raw_bytes,cfg.chunk_base64_bytes,cfg.per_file_bytes,cfg.total_original_bytes,cfg.console_bytes,cfg.wall_seconds],[12288,16384,1048576,2097152,4194304,20],"Unchanged finite separate export limits");
ok(D.includes(cfg.prefix)&&D.includes(cfg.schema)&&D.includes("9500000000")&&V.includes(cfg.prefix)&&V.includes("String(e.run_id)"),"Reader/decoder/environment-string producer joins");
ok(V.includes("BOTH_CURRENT_BINDING_AND_FOUNDATION_COPY_ORIGINALS_EXPORTED")&&H.includes("BOTH_CURRENT_BINDING_AND_FOUNDATION_COPY_ORIGINALS_EXPORTED"),"Exact complete export status");
ok(V.includes("ONLY_GENUINELY_COMPLETE_BINDING_COPY_ORIGINALS_RETURNED")&&D.includes("ONLY_GENUINELY_COMPLETE_BINDING_COPY_ORIGINALS_RETURNED"),"Honest incomplete export status");
same(C.original_transport.separate,cfg,"Output contract binds whole literal exporter contract");
ok(R.exact_call_sources.separate.includes("input.original_log.body")&&R.exact_call_sources.separate.includes("log_record: input.original_log.record"),"Recipe closes both prior missing-log-record/wrapper mistakes");
ok(R.exact_call_sources.generic.includes("expectedLog: input.original_log.record")&&R.exact_call_sources.generic.includes("expectedChunkBytes: 32768")&&!R.exact_call_sources.generic.includes("expectedFiles"),"Generic decode preserves partial originals before success count checks");
ok(G.includes('need(options.expectedLog,')&&G.includes("expectedChunkBytes"),"Recipe matches the unchanged generic decoder API");
const cut=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i+a.length);ok(i>=0&&j>i,"Complete source comparison span "+a);return s.slice(i,j);};
same(cut(V,"const expectedNative=","const exportCfg="),cut(O,"const expectedNative=","const exportCfg="),"Native49 raw original recovery loop remains literal donor machinery");
for(const n of ["norm","text","code","authored","replaceOnce"]){const a="function "+n+"(",i=O.indexOf(a),j=O.indexOf("\n}\n",i)+3;ok(i>=0&&j>i&&V.includes(O.slice(i,j)),"Literal original-byte helper "+n);}
ok(V.includes("U.parseLosslessJSON")&&V.includes("JSON.parse(p.body)")&&V.includes("U.equalBytes(reconstructed,bytes)"),"Lossless native bodies, authenticated authored wrappers and exact separate byte reconstruction");
for(const name of ["HIGH_RAY28_SOURCE","HIGH_RAY28_CUSTODY","HIGH_RAY28_HOST_FAILURE"])ok(H.includes(name)&&V.includes(name),"Exact host marker "+name);
ok(NC.includes("FOUNDATION_HIGH_RAY28_ATTEMPT")&&V.includes("FOUNDATION_HIGH_RAY28_ATTEMPT"),"Native marker stays distinct from host prefix");
ok(V.includes('primary.name==="foundation-high-ray28-current395-"')&&W.includes("name: foundation-high-ray28-current395-"),"Exact single-primary upload name");
ok(V.includes("artifacts.total_count<=1")&&!W.includes("continue-on-error"),"No invented optional companion route");

same(C.current_source_approval.selected,fixed,"Root approval must bind exact nine selected source records");
ok(C.current_source_approval.schema==="p196-root179-high-ray28-complete-source-approval-v1"&&V.includes(C.current_source_approval.schema),"Exact Root approval schema");
ok(C.first_intake_clearance.schema==="p196-root179-high-ray28-current395-first-intake-clearance-v1"&&V.includes(C.first_intake_clearance.schema),"Exact fresh clearance schema");
ok(V.includes("delta.length===2")&&V.includes("activeRow.before===null")&&V.includes("norm(I.fixed.inactive_activation.record).computed_git_blob"),"Exact two-path activation joins");
ok(V.includes('actualPathsObserved||e.terminal_outcome==="FAILURE"'),"Unavailable original paths remain explicit on failure");
ok(V.includes('nativeReady&&completeNative49')&&V.includes('attempt.failure===null')&&V.includes("c.parent_context_custody_files===10"),"Success needs complete native and separate originals plus exact external custody");
ok(V.includes("OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION")&&V.includes("mathematical_admission:false")&&V.includes("current_project_object_admission:false"),"Failure and host-only success grant no mathematical/object admission");
ok(V.includes("current_output_archive_body_requests:0")&&V.includes("parent_completed_prefix_payload_read_by_this_verifier:false"),"No current output or parent binary payload acquisition claim");
ok(!/(?:^|[^.\w])(?:fetch|exec|spawn|readFile|writeFile)\s*\(/m.test(V+D)&&!/\b(?:tools|child_process|subprocess)\s*[.[]/.test(V+D),"Actual readers contain no provider, process or file action; RegExp.exec parsing is permitted");
same(pin(T.source_verifier),pin(I.roles.outer_verifier),"Template exact selected verifier metadata");
same(pin(C.selected.outer_verifier),pin(I.roles.outer_verifier),"Contract selected outer reader");
same(pin(C.selected.actual_template),pin(I.roles.actual_template),"Contract selected actual template");
same(pin(C.selected.binding_decoder),pin(I.roles.binding_decoder),"Contract selected separate decoder");
same(pin(R.selected.outer_verifier),pin(I.roles.outer_verifier),"Recipe exact reader");
same(pin(R.selected.input_template),pin(I.roles.actual_template),"Recipe exact template");
same(pin(R.selected.contract),pin(I.roles.contract),"Recipe exact current contract");
ok(C.operations.actual_reader_invocations===0&&C.operations.decoder_invocations===0&&C.operations.synthetic_fixtures===0,"Contract explicitly records source-only operation boundary");
return {schema:"p196-foundation-high-ray28-actual-outer-source-checks-v1",source_gate_ordinal:3,prior_source_failures:I.prior_source_failures,status:"PASS_SOURCE_DATA_INVERSE_ONLY_CURRENT_UNINVOKED",checks,check_count:checks.length,selected:{outer_verifier:I.roles.outer_verifier,actual_template:I.roles.actual_template,binding_decoder:I.roles.binding_decoder,contract:I.roles.contract,recipe:I.roles.recipe},producer:fixed,source_runtime_files:28,preflight_sources:27,source_supplied_files:24,counts:{modules:2,endpoints:2,arguments:28,native_stages:6,native_success_originals:49,separate_originals:2,binding_fields:23,copy_fields:30},full_inverse:inverse.counts,prior_costs:NS.prior_native_costs,parent_history:cp.cumulative_native_prior_costs,operations:I.operations,authorship:I.authorship,qualification:"Author source-only gate. No actual input, fixture, decoder, native entry, provider original, archive or old gate was invoked. Independent review and genuine future actual admission remain separate."};
}
