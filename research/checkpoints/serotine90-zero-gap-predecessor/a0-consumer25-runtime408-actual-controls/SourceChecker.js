/* Focused source inspection only. This checker never calls an actual-output reader or decoder. */
function checkA0Consumer25Runtime408OuterControlsSource(I,U){
"use strict";
const checks=[];function req(v,name){checks.push({name,pass:!!v});}
function canonicalSource(v){if(Array.isArray(v))return "["+v.map(canonicalSource).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonicalSource(v[k])).join(",")+"}";return JSON.stringify(v);}
const same=(a,b,name)=>req(canonicalSource(a)===canonicalSource(b),name),pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
function whole(g){const w=I.pool[g];req(w&&typeof w.body==="string","Complete source body "+g);U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes)),pin(w.record),"Source "+g);req(pin(w.record).computed_git_blob===g,"Whole source Git key "+g);return w;}
const json=g=>JSON.parse(whole(g).body);
const has=(body,text,label)=>req(body.includes(text),label);
const no=(body,text,label)=>req(!body.includes(text),label);
function constant(body,name){const re=new RegExp("^const "+name+"=(\\{[^\\n]*\\});$","m"),m=re.exec(body);req(m!==null,"Literal complete "+name+" source constant");return JSON.parse(m[1]);}
function between(body,start,end,label){const p=body.indexOf(start),q=body.indexOf(end,p+start.length);req(p>=0&&q>p&&body.indexOf(start,p+1)<0,label+" bounded unique span");return body.slice(p+start.length,q);}
function objectFields(body){
 const parts=[];let start=0,quote=null,escape=false,depth=0;
 for(let i=0;i<body.length;i++){const c=body[i];if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}if(c==="'"||c==='"'||c.charCodeAt(0)===96){quote=c;continue;}if("({[".includes(c))depth++;else if(")}]".includes(c))depth--;else if(c===","&&depth===0){parts.push(body.slice(start,i));start=i+1;}if(depth<0)req(false,"Source object lexical depth");}
 parts.push(body.slice(start));req(quote===null&&depth===0,"Closed source object literal");
 return parts.filter(p=>p.trim()).map(p=>{const m=/^\s*([A-Za-z_$][\w$]*)\s*:/.exec(p);req(m!==null,"Explicit native bridge property");return m[1];});
}
req(I.schema==="p196-a0-consumer25-runtime408-outer-controls-source-input-v1","Exact source-only input schema");
for(const g of Object.keys(I.pool))whole(g);
const S=I.selected,F=I.fixed,D=I.dependencies;
const reader=whole(S.reader).body,template=json(S.template),decoder=whole(S.binding_decoder).body,contract=json(S.contract),recipe=json(S.recipe);
const host=whole(F.host_source).body,spec=json(F.host_spec),workflow=whole(F.host_workflow).body,inactive=json(F.inactive_activation),scope=json(F.native_scope),nativeInactive=json(F.native_inactive),api=json(F.host_api),authority=json(F.parent_authority);
const nativeTemplate=json(D.native_template),nativeContract=json(D.native_contract),nativeAPI=json(D.native_api),nativeOutput=json(D.native_output_contract);
req(F.host_source==="7523bdaa88f248c462d7122ce10600ca7cedda9a"&&F.host_spec==="6f85dc5509b5e2422bdc6f91ced44f5c75e81424"&&F.host_workflow==="700d3204f148e99ae683b56741d4ff8779ffa037"&&F.inactive_activation==="4e48dc61b01567a5f0cebb5090a69f650f232fd1","Exact closed genuine408-bound quartet");
req(F.native_controller==="b5958bebc2cab6a3dc424e3c3837adc16b37759c"&&F.native_scope==="27536e0efefdad42b9f2862750c263f943280f0e"&&F.native_inactive==="9e3fcfa852f8d975c85fa4acca20b72f4855ca37","Literal fixed A0 producer");
req(D.native_reader==="ed100e12cf53718c7b5151908e71d0e11b0a5670"&&D.native_template==="39030815c2f0326167fb04f3ed1077aee6ca42ef"&&D.generic_decoder==="f0b23dd08e96aaad9b3dd705396340ac211bfee1","Closed native actual controls and generic decoder unchanged");
req(F.parent_authority==="85ff0b43d7ba754e9198fb71efd02ab73673de05"&&F.host_api==="a7e5c58541d903b51dd931b5659274a3fcf9f2c2","Exact parent and HostAPI");
same(constant(reader,"FIXED"),Object.fromEntries(Object.entries(F).map(([k,g])=>[k,whole(g).record])),"Reader exact nine source-role identities");
same(constant(reader,"PARENT"),spec.parent,"Reader preserves every declared historical parent role");
same(constant(reader,"PROTOCOL"),{generic_decoder:whole(D.generic_decoder).record,binding_decoder:whole(S.binding_decoder).record,native_reader:whole(D.native_reader).record,native_template:whole(D.native_template).record},"Reader exact unchanged generic/native and selected separate decoder");
same(Object.keys(template.fixed).sort(),Object.keys(F).sort(),"Template nine fixed source wrappers");
for(const [role,g]of Object.entries(F)){same(template.fixed[role],whole(g),"Whole selected template source "+role);}
req(template.schema==="p196-a0-consumer25-runtime408-actual-host-input-v1"&&template.status==="SOURCE_ONLY_NO_CURRENT_ACTUAL_ORIGINALS","Inactive actual input schema/status");
same(template.source_verifier,whole(S.reader).record,"Template exact selected reader");
req(template.source_entry==="verifyA0Consumer25Runtime408Outer(I,U)","Exact outer entry");
const nullFields=["runner_temp","os_defpath","terminal_run","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original"];
for(const k of nullFields)req(template[k]===null,"No invented current original "+k);
same(template.execution,{source_commit:null,base_commit:null,run_id:null,job_id:null,attempt:null,terminal_outcome:null},"All six current execution fields NULL");
req(template.original_log_acquisition_requests===0&&template.current_output_archive_body_requests===0&&template.current_output_archive_bodies_held===false,"No current source-template acquisition");
same(spec.parent.artifact,authority.artifact,"Exact past runtime wrapper");
same(authority.execution,Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,spec.parent[k]])),"Exact past runtime execution");
req(authority.artifact.id===18004760272&&authority.artifact.bytes===634719345&&authority.archive_requests_before_current_host===0&&authority.native_acceptance_claimed===false,"Genuine past408 runtime-only authority");
req(Object.keys(authority).length===19&&spec.parent_authority_contract.exact_fields.length===19,"Literal nineteen-field parent schema, irrespective of older descriptive count");
same(Object.keys(authority).sort(),spec.parent_authority_contract.exact_fields.slice().sort(),"Exact declared parent authority key set");
req(spec.state==="ROOT_BOUND_FUTURE177_RUNTIME_COMPACT_FOR_A0_CONSUMER25"&&spec.source_file_count===48&&spec.source_preflight_count===51&&spec.source_files.length===48,"Exact bound host entry and source counts");
req(api.source_closure.runtime_files===52&&inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.base_commit===null&&inactive.root_host_review===null&&inactive.fresh_carrier_clearance===null,"Runtime52 and current activation remain inactive");
for(const k of ["state","schema"])has(reader,'spec.'+k+'==='+JSON.stringify(spec[k]),"Reader literal selected spec "+k);
same(scope.counts,{accepted_pairs:39,accepted_context_objects:39,accepted_context_files:78,accepted_sidecar_files:38,new_source_audit_files:2,initial_context_objects:39,initial_context_files:80,final_context_objects:40,final_context_files:81,new_modules:1,new_endpoints:2,explicit_arguments:25,native_stages:3,accepted_dependency_native_calls:0},"Frozen exact39/78 to39/80 to40/81 native scope");
same(scope.stage_order,[{name:"01_compile_consumer",kind:"compile",original_kind:"source"},{name:"02_full13_full12_audit",kind:"audit",original_kind:"audit"},{name:"03_default_official_replay",kind:"replay",original_kind:"replay"}],"Distinct compile/audit/replay order");
same(scope.targets[0].full_statements.map(f=>f.explicit_arguments),[13,12],"Both fully applied supplied interfaces");
same(spec.component.stage_order,scope.stage_order,"Host invokes unchanged order");
same(scope.prior_native_costs,{attempts:0,active_seconds:0},"Fixed prior0");
req(scope.limits.aggregate_active_seconds===180&&scope.limits.overall_cpu_seconds===180&&scope.limits.sampled_rss_bytes===3221225472&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.cleanup_wall_seconds===5,"Unchanged finite process envelope");
same(scope.limits,spec.component.native_limits,"Full original native limit dictionary");
for(const k of ["extra_native_processes","compiler_version_processes","support_calls","history_calls"])req(scope[k]===0,"No extra accepted/support/version native call "+k);
const nativeMembers=[];for(const stage of scope.stage_order){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])nativeMembers.push("stages/"+stage.name+"/"+tail);nativeMembers.push("stage-inputs/"+stage.name+".json","stage-results/"+stage.name+".json");}
nativeMembers.push(...scope.output_contract.summary_members,...scope.output_contract.auxiliary_receipt_members);
same(nativeMembers,spec.native_success_members,"Derived18 stage files plus six receipts equals literal24");
same(nativeMembers,api.native_output.members,"Host API24 member set and order");
same(nativeMembers,nativeContract.current_original_transport.native_members,"Closed native reader24 exact membership");
req(nativeMembers.length===24&&new Set(nativeMembers).size===24&&scope.output_contract.compiler_observation_processes===0,"No inherited compiler bundles or177 counts");
same(api.host_binding_export,spec.host_binding_export,"Host exporter/API exact dictionary");
same(spec.host_binding_export.members,["receipts/current-component-binding.json","receipts/host-input-validation.original.json"],"Only current binding and genuine117th originals");
req(spec.host_binding_export.members.every(m=>!nativeMembers.includes(m)),"Native24 and host2 remain disjoint");
req(spec.host_binding_export.prefix==="A0_CONSUMER25_HOST_BINDING"&&spec.host_binding_export.first_transfer_id===10000000000&&spec.host_binding_export.chunk_raw_bytes===12288&&spec.host_binding_export.chunk_base64_bytes===16384&&spec.host_binding_export.per_file_bytes===1048576&&spec.host_binding_export.total_original_bytes===2097152&&spec.host_binding_export.console_bytes===4194304&&spec.host_binding_export.wall_seconds===20,"Literal bounded separate stream");
for(const source of [host,decoder])for(const token of [spec.host_binding_export.prefix,spec.host_binding_export.schema,...spec.host_binding_export.members])has(source,token,"Whole producer/decoder protocol "+token);
for(const token of [spec.host_binding_export.prefix,...spec.host_binding_export.members])has(reader,token,"Outer literal protocol "+token);
has(reader,"b.schema===exportCfg.schema","Outer binds frame schema to frozen exporter");
has(reader,"same(U.parseLosslessJSON(JSON.stringify(scope.limits)).value,U.parseLosslessJSON(JSON.stringify(spec.component.native_limits)).value,\"Unchanged finite native process limits\");","Only fixed authored fractional limits are normalized for lossless comparison");
has(host,"BOTH_CURRENT_BINDING_AND_HOST_INPUT_VALIDATION_ORIGINALS_EXPORTED","Literal source exporter success status");
has(decoder,"BOTH_CURRENT_BINDING_AND_HOST_INPUT_VALIDATION_ORIGINALS_EXPORTED","Separate decoder source exporter status");
has(reader,"BOTH_CURRENT_BINDING_AND_HOST_INPUT_VALIDATION_ORIGINALS_EXPORTED","Outer checks original exporter status");
has(decoder,"const slot=v.transfer_id-10000000000;","Exact new A0 transfer base");
has(decoder,"U.assertIdentity(U.rawIdentity(logBytes),normalize(expected.log_record)","Decoder authenticates supplied whole LOG");
has(decoder,"U.decodeCanonicalBase64(v.base64)","Decoder uses canonical original chunks");
has(decoder,"U.parseLosslessJSON(body)","Separate original JSON preserves exact numbers");
has(decoder,"if(expected.require_both===true)","Failure-preserving scan does not require synthetic missing originals");
no(decoder,"ACTUAL196_LAST1_HOST_BINDING","No old last1 framing retained");
no(decoder,"9600000000","No old last1 transfer IDs retained");
no(decoder,"receipts/host-accepted395-input-validation.json","No old last1 validation member retained");
const bridge=between(reader,"const bridge=nativeReady?{","}:null;","Native bridge constructor"),bridgeFields=objectFields(bridge);
same(bridgeFields,Object.keys(nativeTemplate.external_expected),"Exact unchanged22 native external fields in order");
same(bridgeFields,api.native_external_expected_fields,"Host and closed native bridge fields");
same(bridgeFields,contract.native_bridge.exact_fields,"Contract exact native bridge");
req(bridgeFields.length===22&&bridgeFields.includes("host_input_validation_original")&&!bridgeFields.includes("foundation_copy_original"),"Correct117th validation role");
for(const k of Object.keys(nativeTemplate.external_expected))req(nativeTemplate.external_expected[k]===null,"Closed native template remains NULL "+k);
req(nativeTemplate.raw_files===null,"Closed native raw originals remain NULL");
for(const token of ["host_run_binding_record:norm(I.activation.record)","job_name:spec.workflow.job_key","host_actual_output_review:null","physical_transport_expected:physicalTransport","materialization_paths:materialization","host_input_validation_original:{record:inputValidationOriginal.record,body:inputValidationOriginal.body}"])has(bridge,token,"Exact native bridge source expression "+token);
same(spec.component.binding_keys,scope.binding_keys,"Host/native22 binding API");
same(Object.keys(nativeInactive).sort(),scope.binding_keys.slice().sort(),"Unchanged native inactive22 shape");
same(spec.component.host_validation,scope.host_input_validation,"Whole current117th contract");
req(scope.host_input_validation.required_fields.length===22&&scope.direct_input_count===117,"116 DATA plus current22-field authority");
for(const token of ["same(byteMap(v.accepted_context_identity),byteMap(scope.accepted_context)","same(byteMap(v.accepted_sidecar_identity),byteMap(scope.accepted_sidecar_custody)","same(v.current_execution,exec5(e)","v.root_host_source_review===norm(I.root_source_review.record).computed_git_blob","nativePin(b.host_input_validation_record)"])has(reader,token,"Current copied-input original join "+token);

const custody=between(reader,"const expectedCustody=physical=>{","let physicalTransport=null","Seven-custody constructor");
const roles=[...custody.matchAll(/role:"([^"]+)"/g)].map(m=>m[1]);
same(roles,["WHOLE_GENUINE_RUNTIME_COMPACT_PROVIDER_ARTIFACT","EXACT_ORIGINAL_R95_ZIP","COMPLETE_SELECTED38_DATA_REASSEMBLY","COMPLETE_ACCEPTED_RAY_TRANSPORT","GENUINE_COMPACT_CREATION_ORIGINAL","GENUINE_COMPLETE_COMPACT_BINDING","GENUINE_COMPLETE_PRIMARY_BINDING"],"Seven distinct bounded custody roles");
for(const role of roles)has(host,role,"Producer emits exact custody role "+role);
for(const token of ["record:nativePin(physical)","spec.runtime_archive_record","spec.data.selected38_archive","spec.data.ray_transport.record","p.creation_record","p.compact_binding_record","p.primary_binding_record"])has(custody,token,"Genuine custody identity role "+token);
same(contract.native_bridge.materialization_paths.keys,["input_root","runtime_root","custody_files"],"Native materialization API has exact three roles");
req(contract.native_bridge.materialization_paths.custody_file_count===7&&contract.native_bridge.materialization_paths.all_from_actual_originals_or_checked_exact_host_constructor===true,"Seven original protected custody files");
req(contract.output_policy.primary_only===true&&contract.output_policy.optional_companion_created===false,"Primary-only output, no invented new compact");
for(const token of ["const compactMarker=","completeNative121","foundation_copy_original:","whole_current_carrier_custody:","native_raw_files:nativeFiles","new_native_attempts:0"])no(reader,token,"No inherited or duplicated scope "+token);
has(reader,"a0-consumer25-exact39-","Exact current primary name prefix");
has(reader,"Artifact ID is","Primary identity joined to whole original upload LOG");
for(const token of ["run.id","run.head_sha","run.path","job.id","job.run_id","job.name","job.workflow_name"])has(reader,token,"Current terminal metadata role "+token);
const steps=["Checkout exact isolated sources","Verify exact39 DATA and runtime-only parent authority before any request","Authenticate one runtime compact and run only the A0 full25 consumer","Export originals and retire only authenticated runtime scratch","Preserve whole runtime carrier and complete current A0 evidence"];
for(const step of steps){has(workflow,step,"Producer workflow step "+step);has(reader,step,"Outer workflow step "+step);}
const sourceApproval=contract.source_approval_contract,clearance=contract.first_intake_clearance_contract;
same(sourceApproval.selected,Object.fromEntries(Object.entries(F).map(([k,g])=>[k,whole(g).record])),"Exact nine-role source approval");
same(sourceApproval.source_counts,{supplied:48,preflight:51,runtime:52},"Source approval source-count contract");
req(sourceApproval.schema==="p196-root179-a0-consumer25-complete-source-approval-v1"&&sourceApproval.status==="ROOT_SOURCE_APPROVED_FOR_SINGLE_ACTIVATION"&&sourceApproval.base_commit===null&&sourceApproval.native_runs===0&&sourceApproval.original_archive_requests===0,"Dynamic exact clean base and source-only approval");
req(clearance.schema==="p196-root179-a0-consumer25-runtime408-first-intake-clearance-v1"&&clearance.status==="FRESH_METADATA_CONFIRMED_ORIGINAL408_RUNTIME_COMPACT_UNREQUESTED"&&clearance.base_commit===null&&clearance.archive_body_held===false&&clearance.original_archive_requests_before_activation===0,"Distinct fresh first-intake clearance");
same(clearance.parent_artifact,spec.parent.artifact,"Clearance exact parent wrapper");
same(clearance.parent_authority_record,whole(F.parent_authority).record,"Clearance exact authority");
for(const token of [sourceApproval.schema,sourceApproval.status,clearance.schema,clearance.status,"ROOT_BOUND_EXACT39_RUNTIME_FOR_A0_CONSUMER25"])has(reader,token,"Source/clearance/activation predicate "+token);
function pythonKeys(body,start,end,label){return [...between(body,start,end,label).matchAll(/"([A-Za-z_][A-Za-z0-9_]*)"\s*:/g)].map(m=>m[1]);}
function readerKeys(start,end,label){return JSON.parse("["+between(reader,start,end,label)+"]");}
const sourceKeys=pythonKeys(host,'print("A0_CONSUMER25_SOURCE "+json.dumps({','sort_keys=True),flush=True)',"Producer source marker constructor");
same(readerKeys("fields(s,[",'],"Literal source marker");',"Outer source marker field constructor"),sourceKeys,"All literal source marker keys");
req(sourceKeys.length===16,"Source marker16 fields");
const custodyKeys=pythonKeys(host,'print("A0_CONSUMER25_CUSTODY "+json.dumps({','sort_keys=True,separators=',"Producer custody marker constructor");
same(readerKeys("fields(c,[",'],"Literal custody marker");',"Outer custody marker field constructor"),custodyKeys,"All literal custody marker keys");
req(custodyKeys.length===10,"Custody marker10 fields");
const attemptKeys=pythonKeys(whole(F.native_controller).body,'print("A0_CONSUMER25_ATTEMPT " + json.dumps({','}, sort_keys=True), flush=True)',"Native attempt marker constructor");
same(readerKeys("fields(am,[",'],"Literal native attempt marker");',"Outer native attempt marker field constructor"),attemptKeys,"All literal native attempt marker keys");
req(attemptKeys.length===7,"Native attempt marker7 fields");
for(const status of ["COMPLETE_OUTPUT_INVENTORY","PARTIAL_DIAGNOSTIC_CUSTODY_NO_ACCEPTANCE"]){has(host,status,"Producer custody status "+status);has(reader,status,"Outer custody status "+status);}
for(const token of ["U.parseLosslessJSON(U.utf8Decode(raw)).value","same(begin,complete","U.equalBytes(reconstructed,bytes)","missing_success_native_members:expectedNative.filter","missing_separate_originals:exportCfg.members.filter","observed_request_counts:c?c.request_counts:null","host_actual_output_review:null","checks,check_count:checks.length"])has(reader,token,"Original/lossless/partial result boundary "+token);
req(reader.lastIndexOf("check_count:checks.length")>reader.lastIndexOf("norm("),"Return check_count follows all check-producing normalization");
has(reader,"const bridge=nativeReady?{","Missing required current originals cannot produce bridge");
has(reader,'status:fullHostCandidate?"MATCHED_CURRENT_A0_CONSUMER25_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION":"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_A0_ADMISSION"',"Separate full and diagnostic outer statuses");
for(const k of ["current_execution","current_original_LOG","current_metadata","current_output_artifact","current_actual_result","current_native_result","current_admission"])req(contract[k]===null,"Contract future value remains NULL "+k);
req(recipe.current_input===null&&recipe.current_result===null,"Recipe does not supply an actual input/result");
for(const [k,v]of Object.entries(contract.invocations))req(v===0,"No selected source invocation "+k);
for(const [k,v]of Object.entries(recipe.invocations))req(v===0,"No recipe invocation "+k);
for(const [k,g]of Object.entries({reader:S.reader,template:S.template,binding_decoder:S.binding_decoder,generic_decoder:D.generic_decoder,native_reader:D.native_reader,native_template:D.native_template})){same(contract.selected[k],whole(g).record,"Contract selected dependency "+k);same(recipe.selected[k],whole(g).record,"Recipe selected dependency "+k);}
same(recipe.contract,whole(S.contract).record,"Recipe exact selected contract");
const stepsText=recipe.steps.join("\n");
for(const token of ["original_log.body","log_record:original_log.record,require_both:false","/runtime/toolchain/bin:","Object.fromEntries(decoded.files.map(f => [f.member,{record:f.record,base64:f.base64}]))"])has(stepsText,token,"Literal original-input recipe "+token);
req(contract.decoder_bounds.generic_file_bytes===8388608&&contract.decoder_bounds.generic_total_recovered_bytes===25165824&&contract.decoder_bounds.whole_LOG_bytes===33554432&&contract.decoder_bounds.native_worker_per_stream_bytes===16777216&&contract.decoder_bounds.bounds_not_relaxed===true,"Generic8/24/32MiB versus worker16MiB retained");
req(contract.raw_original_map_handoff.outer_result_repeats_base64_payload===false,"Native canonical originals reused from saved generic result without duplicate large output");
const observedApproval=json(I.source_applicability.root_source_approval),observedClearance=json(I.source_applicability.fresh_clearance);
req(observedApproval.schema===sourceApproval.schema&&observedApproval.status===sourceApproval.status,"Existing authored Root approval schema/status applies");
same(observedApproval.selected,sourceApproval.selected,"Existing authored Root approval exact nine roles");
same(observedApproval.source_counts,sourceApproval.source_counts,"Existing authored Root approval source counts");
req(observedApproval.native_runs===0&&observedApproval.original_archive_requests===0&&/^[0-9a-f]{40}$/.test(observedApproval.base_commit),"Existing Root approval source-only current clean base");
req(observedClearance.schema===clearance.schema&&observedClearance.status===clearance.status&&observedClearance.base_commit===observedApproval.base_commit&&observedClearance.original_archive_requests_before_activation===0&&observedClearance.archive_body_held===false,"Existing fresh-clearance fields apply");
same(observedClearance.parent_artifact,clearance.parent_artifact,"Existing fresh clearance exact historical wrapper");
same(observedClearance.parent_authority_record,clearance.parent_authority_record,"Existing fresh clearance authority");
req(observedApproval.physical_source_closure.length===52,"Existing source approval reports complete52-path physical closure");
new Function(reader);req(true,"Selected outer declaration syntax parses without invocation");
new Function(decoder);req(true,"Selected separate decoder declaration syntax parses without invocation");
let stages=0,positions=0;
for(const pair of I.inverse.pairs){
 let current=pair.before_ref===null?"":whole(pair.before_ref).body,original=current;
 for(const stage of pair.stages){
  req(stage.before_ref===null?current==="":current===whole(stage.before_ref).body,"Inverse stage whole before "+pair.role);
  const ascending=stage.spans.slice().sort((a,b)=>a.offset-b.offset),before=current;
  for(let i=0;i<ascending.length;i++){const span=ascending[i];req(Number.isInteger(span.offset)&&span.offset>=0&&typeof span.before==="string"&&typeof span.after==="string"&&before.slice(span.offset,span.offset+span.before.length)===span.before,"Exact positioned before span "+pair.role);if(i)req(ascending[i-1].offset+ascending[i-1].before.length<=span.offset,"Nonoverlapping spans "+pair.role);}
  for(const span of ascending.slice().reverse())current=current.slice(0,span.offset)+span.after+current.slice(span.offset+span.before.length);
  req(current===whole(stage.after_ref).body,"Forward exact complete after "+pair.role);
  let shift=0;const reverse=ascending.map(span=>{const x={offset:span.offset+shift,before:span.after,after:span.before};shift+=span.after.length-span.before.length;return x;});
  let restored=current;for(const span of reverse.reverse()){req(restored.slice(span.offset,span.offset+span.before.length)===span.before,"Exact reverse positioned span "+pair.role);restored=restored.slice(0,span.offset)+span.after+restored.slice(span.offset+span.before.length);}
  req(restored===before,"Whole inverse roundtrip "+pair.role);stages++;positions+=ascending.length;
 }
 req(current===whole(pair.after_ref).body,"Pair selected whole source "+pair.role);
 req(pair.before_ref===null?original==="":original===whole(pair.before_ref).body,"Pair preserved complete donor "+pair.role);
}
req(I.inverse.pair_count===I.inverse.pairs.length&&I.inverse.stage_count===stages&&I.inverse.position_count===positions,"All inverse pair/stage/position totals");
for(const [k,v]of Object.entries(I.operations))req(v===0,"Source-only operation count "+k);
req(I.current_execution===null&&I.current_actual_result===null,"Source input has no current execution or actual result");
const selected=Object.fromEntries(Object.entries(S).map(([k,g])=>[k,whole(g).record]));
return {schema:"p196-a0-consumer25-runtime408-outer-controls-source-checks-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY_A0_OUTER_NATIVE24_PLUS_TWO_CURRENT_ORIGINALS_UNBOUND":"FAILED_FOCUSED_SOURCE_PREDICATES",selected,source_counts:{supplied:48,preflight:51,runtime:52},native_members:nativeMembers,native_member_count:24,separate_members:spec.host_binding_export.members,native_external_fields:bridgeFields,protected_custody_files:7,parent_authority_fields:19,current_original_null_fields:nullFields,current_execution:null,current_actual_result:null,inverse:{pairs:I.inverse.pairs.length,stages,positions},JavaScript_source_parse_checks_without_invocation:2,actual_reader_invocations:0,decoder_invocations:0,fixture_invocations:0,native_invocations:0,provider_invocations:0,old_gate_invocations:0,failed_checks:checks.filter(c=>!c.pass),checks,check_count:checks.length};
}
