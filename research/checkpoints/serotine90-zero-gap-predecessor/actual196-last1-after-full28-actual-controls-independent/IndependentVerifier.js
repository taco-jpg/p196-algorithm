function checkLast1OuterIndependentSource(P,U){
const checks=[];function req(v,m){if(!v)throw Error("Last1 outer independent source: "+m);checks.push(m);}
const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
function whole(w,label){req(w&&typeof w.body==="string"&&w.record,label+" complete body");U.assertIdentity(id(w.body),w.record,label);return w.body;}
function obj(w,label){return JSON.parse(whole(w,label));}
req(P.schema==="p196-last1-outer-controls-independent-complete-source-input-v1","Exact independent source-input schema");
U.assertIdentity(id(JSON.stringify(P.correction,null,2)+"\n"),P.correction_input_record,"Complete correction input reconstruction");
req(P.correction_input_record.computed_git_blob==="7c84983a4fcbda80ee33a935c798654ac75ef00a","Exact correction input selected");
const C=P.correction,I=obj(C.base_source_input,"Complete original author source input"),A=obj(P.final_author_index,"Final sole author index");
req(C.base_source_input.record.computed_git_blob==="ef5eeb7087097de41cdff56832c7ef88cc817674","Original source input retained literally");
req(P.final_author_index.record.computed_git_blob==="ba7f3eee1c2129074b99ee67f8cfbacdf4b77fc0","Corrected sole author consolidation");
const baseIndex=obj(C.base_index,"Original author index");
req(C.base_index.record.computed_git_blob==="160f30d7cd5b3121a5c3d7bcefed171984956cc1","Original799 index remains history");
const pool={...I.pool,...C.pool};
for(const [git,w]of Object.entries(pool)){const got=id(w.body);U.assertIdentity(got,w.record,"Full pooled source");req(got.computed_git_blob===git,"Complete body pool "+git);}
req(Object.keys(I.pool).length===50&&Object.keys(C.pool).length===4,"Complete historical and corrected body pools");
function source(role){const pin=C.selected[role]||I.roles[role];req(pin&&pool[pin.computed_git_blob],"Selected role "+role);U.assertIdentity(pool[pin.computed_git_blob].record,pin,role);return pool[pin.computed_git_blob].body;}
function json(role){return JSON.parse(source(role));}
const S=source("outer_reader"),R=source("ray_decoder"),B=source("binding_decoder"),H=source("host_source"),W=source("host_workflow");
const T=json("outer_template"),RT=json("ray_template"),NT=json("native_template"),api=json("host_api"),spec=json("host_spec"),scope=json("native_scope"),contract=json("contract"),recipe=json("recipe");
const inv=obj(I.inverse,"Complete original six-pair inverse"),fix=obj(C.inverse,"Complete four-pair correction inverse");
function inverse(V,label,pairs,spans){
 req(V.pairs.length===pairs&&V.pairs.reduce((n,p)=>n+p.spans.length,0)===spans,label+" exact pair/span counts");
 for(const p of V.pairs){
  const before=p.before?pool[p.before.computed_git_blob].body:"",after=pool[p.after.computed_git_blob].body;
  let forward=before,reverse=after,valid=true;
  for(const s of p.spans){
   valid=valid&&before.slice(s.before_offset,s.before_offset+s.deleted.length)===s.deleted&&after.slice(s.after_offset,s.after_offset+s.inserted.length)===s.inserted;
   valid=valid&&U.utf8Encode(before.slice(0,s.before_offset)).length===s.before_byte_offset&&U.utf8Encode(after.slice(0,s.after_offset)).length===s.after_byte_offset;
  }
  req(valid,label+" exact positioned UTF16/UTF8 spans "+p.role);
  for(const s of [...p.spans].sort((a,b)=>b.before_offset-a.before_offset))forward=forward.slice(0,s.before_offset)+s.inserted+forward.slice(s.before_offset+s.deleted.length);
  for(const s of [...p.spans].sort((a,b)=>b.after_offset-a.after_offset))reverse=reverse.slice(0,s.after_offset)+s.deleted+reverse.slice(s.after_offset+s.inserted.length);
  req(forward===after&&reverse===before,label+" full bidirectional inversion "+p.role);
 }
}
inverse(inv,"Original construction",6,95);inverse(fix,"Focused correction",4,9);
req(fix.pairs[0].role==="outer_reader"&&fix.pairs[0].spans.length===2,"Exactly two executable count-placement spans");
req(fix.accepted_predicates_changed===false&&fix.native_runtime_or_decoder_sources_changed===false,"Correction states unchanged predicates/runtime/decoders");
const countAt=S.indexOf("check_count:checks.length");
req(countAt===S.lastIndexOf("check_count:checks.length")&&countAt>S.lastIndexOf("norm("),"Unique output count follows every normalization call");
req(S.slice(countAt+"check_count:checks.length".length).replace(/\s/g,"")==="};}","check_count is the final return property");
const old=source("donor_reader");
req(old.startsWith("function verifyFoundationHighRay28Current395Outer("),"Historical outer donor retained");
req(C.selected.outer_reader.computed_git_blob==="d5de97fd789f75d931cbcacba46e29f613633241","Corrected outer reader fixed");
req(C.selected.ray_decoder.computed_git_blob==="a0dca232d3b56002d9dd00fef835efd0cd8cacf4","Binary decoder unchanged");
req(C.selected.native_reader.computed_git_blob==="31695476311a5b74fef74067fe6604b6be8eb070"&&C.selected.native_template.computed_git_blob==="6d7241602b371fc59f0818560806a3b01546baa8","Reviewed native reader/template unchanged");
const h799=obj(P.historical_author799_checks,"Retained author799 output"),h179=obj(P.correction_author179_checks,"Retained correction179 output");
req(h799.check_count===799&&h799.status==="PASS_SOURCE_ONLY_ACTUAL_AND_DECODER_UNINVOKED","Original799 result retained without invocation");
req(h179.check_count===179&&h179.status==="PASS_FOCUSED_COUNT_BOOKKEEPING_AND_DEPENDENT_PINS_ONLY","Focused179 result retained without invocation");
function literal(s,name){const line=s.split("\n").find(l=>l.trim().startsWith("const "+name+"="));req(!!line,"Literal "+name+" source declaration");return JSON.parse(line.trim().slice(("const "+name+"=").length).replace(/;$/,""));}
const fixed=literal(S,"FIXED"),parent=literal(S,"PARENT_REPORTED"),rayFixed=literal(R,"FIXED");
same(Object.keys(fixed).sort(),Object.keys(T.fixed).sort(),"Exact nine fixed source/template roles");
for(const [role,pin]of Object.entries(fixed)){
 same(pin,I.roles[role],"Literal producer pin "+role);
 U.assertIdentity(id(T.fixed[role].body),pin,"Template complete fixed source");
}
same(T.source_verifier,C.selected.outer_reader,"Template corrected reader pin");
same(contract.selected.outer_reader,C.selected.outer_reader,"Contract corrected reader pin");
same(recipe.selected.outer_reader,C.selected.outer_reader,"Recipe corrected reader pin");
same(parent,spec.parent,"Literal physical399 parent selection matches spec");
same(rayFixed,RT.fixed_parent_and_member,"Ray decoder and template fixed authority");
same(rayFixed.config,spec.ray_binary_export,"Ray decoder literal producer configuration");
same(api.ray_binary_export,spec.ray_binary_export,"Host API and binary producer configuration");
same(api.separate_originals,spec.host_binding_export,"Host API and separate original protocol");
same(api.component.binding_keys,spec.component.binding_keys,"Exact producer24 binding key contract");
same(api.input_validation.required_fields,spec.host_input_validation_contract.required_fields,"Exact producer37 validation key contract");
req(api.component.binding_keys.length===24&&api.input_validation.required_fields.length===37,"Binding24 and current validation37 distinct");
same(scope.prior_native_costs,{attempts:4,wall_seconds:231,cpu_seconds:157},"Literal ancestry cumulative prior4/231/157");
same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Unchanged finite native group caps");
same(spec.native_prior_debits,scope.prior_native_costs,"Host and native prior debit agreement");
req(scope.full28_native_costs_included===false&&spec.counts.full28_target_objects_installed===0,"Full28 mathematical scope and costs excluded");
req(spec.source_file_count===33&&spec.source_preflight_count===36&&spec.source_runtime_file_count===37&&I.producer_runtime_files.length===37,"Exact33/36/37 producer source closure");
req(new Set(I.producer_runtime_files.map(r=>r.path)).size===37,"Unique complete runtime source paths");
for(const row of I.producer_runtime_files)U.assertIdentity(id(pool[row.record.computed_git_blob].body),row.record,"Producer runtime complete source");
req(H.includes("def source_preflight(spec, raw):\n    require_parent(spec)")&&H.includes('"ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1"'),"Entry parent predicate and selected state aligned");
req(spec.state==="ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1"&&spec.root_authority_source_pending===false&&spec.component_source_files_pending===false,"Selected source is completely bound to historical custody");
req(W.includes(spec.workflow.name)&&W.includes(spec.workflow.job_key+":")&&W.includes(spec.workflow.job_name),"Exact workflow name, key and display name");
for(const n of api.workflow_steps)req(W.includes(typeof n==="string"?n:n.name),"Literal workflow step");
req(contract.root_approval.schema==="p196-root179-actual196-last1-complete-source-approval-v1"&&contract.root_approval.status==="ROOT_SOURCE_APPROVED_FOR_SINGLE_ACTIVATION","Root source approval schema/status matches selected reader");
req(contract.fresh_clearance.schema==="p196-root179-actual196-last1-current399-first-intake-clearance-v1"&&contract.fresh_clearance.status==="FRESH_METADATA_CONFIRMED_ORIGINAL399_UNREQUESTED","Fresh single-carrier clearance schema/status");
same(contract.root_approval.selected,fixed,"Root approval exact nine source pins");
same(contract.fresh_clearance.parent_artifact,parent.artifact,"Clearance exact physical399 artifact");
req(S.includes(contract.root_approval.schema)&&S.includes(contract.fresh_clearance.schema),"Executable approval and clearance literal checks");
req(S.includes("I.activation_delta")&&S.includes("r.path===spec.workflow.active_path")&&S.includes("r.path===spec.workflow.activation_path"),"Exact two-path activation joins present");
const nativeFields=Object.keys(NT.external_expected);
same(contract.native_bridge.fields,nativeFields,"Native22 bridge keys match unchanged native template exactly");
req(nativeFields.length===22&&Object.values(NT.external_expected).every(x=>x===null),"All22 native current fields remain unbound");
const bridge=S.slice(S.indexOf("const bridge=nativeReady?{"),S.indexOf("\n}:null;",S.indexOf("const bridge=nativeReady?{")));
for(const field of nativeFields)req(bridge.includes(field+":"),"Executable native bridge field "+field);
req(bridge.includes("host_run_binding_record:norm(I.activation.record)")&&bridge.includes("job_name:spec.workflow.job_key"),"Bridge uses current activation and machine job key");
req(bridge.includes("host_input_validation_original:{record:validationOriginal.record,body:validationOriginal.body}")&&!bridge.includes("foundation_copy_original"),"Bridge supplies original input validation rather than an obsolete copy role");
req(bridge.includes("host_actual_output_review:null")&&bridge.includes("current_carrier_expected:currentCarrier"),"Deferred saved outer result and current physical carrier remain explicit");
same(contract.native_bridge.job_name,spec.workflow.job_key,"Documented bridge job key");
req(S.includes("const nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved;"),"Bridge eligibility requires both complete originals and observed current paths");
const nulls=["execution","runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","ray_decoder","artifacts_metadata_original","original_log_acquisition_requests","current_output_archive_body_requests","current_output_archive_bodies_held"];
req(nulls.every(k=>T[k]===null),"All16 outer current slots remain NULL");
req(RT.original_log===null&&Object.keys(RT.expected).sort().join(",")==="current_execution,log_record,require_complete"&&Object.values(RT.expected).every(v=>v===null),"Ray actual LOG/expected metadata remain NULL");
req(recipe.current_execution===null&&recipe.current_original_log===null&&recipe.current_output_artifacts===null&&recipe.current_native_result===null,"Recipe current outputs remain NULL");
same(scope.output_contract.native_stage_prefixes,["01-compile","02-replay","03-audit"],"Exactly three ordered fresh native stages");
req(scope.output_contract.success_raw_members===31&&scope.output_contract.separate_host_originals===2,"Native31 and separate2 retained");
req(api.counts.full_endpoints===1&&api.counts.explicit_arguments===5&&api.counts.native_stages===3&&api.counts.compiler_observations===2,"One full5 endpoint with three stages and two compiler observations");
same([api.counts.retained_parent_objects,api.counts.retained_parent_context_files,api.counts.initial_objects,api.counts.initial_context_files,api.counts.final_objects,api.counts.final_context_files],[3,8,3,10,4,11],"Strict accepted3953/8 to3/10 to4/11 epochs");
req(S.includes('oldStage.status==="PASS"&&oldStage.kind==="audit"&&Object.keys(oldStage.context_after).length===10')&&S.includes("historical.excluded_uncompiled_paths.slice().sort()"),"Original ten-file accepted395 epoch and exact two-file exclusion are separate");
req(S.includes("U.parseLosslessJSON(p.body).value")&&S.includes("const value=JSON.parse(p.body)")&&S.includes("same(oldStage.context_before,oldStage.context_after"),"Original lossless JSON and authenticated authored JSON have distinct parsing paths");
req(S.includes('["bytes","size"]')&&S.includes('["computed_git_blob","git_blob"]')&&S.includes("x===sizes[0]")&&S.includes("x===hashes[0]"),"Identity aliases normalize with conflict rejection");
req(H.includes('validation = {')&&H.includes('"accepted395_execution"')&&H.includes('"parent_execution"'),"Producer current validation separates physical and mathematical parent execution");
const validationStart=H.indexOf("        validation = {"),validationEnd=H.indexOf("\n        member = ",validationStart),validation=H.slice(validationStart,validationEnd);
req(api.input_validation.required_fields.every(k=>validation.includes('"'+k+'"')),"All37 emitted validation keys present in the literal producer constructor");
const readValidation=S.slice(S.indexOf('same(Object.keys(r).sort(),spec.host_input_validation_contract.required_fields'),S.indexOf("req(I.decoder_sources"));
req(api.input_validation.required_fields.every(k=>readValidation.includes(k)||["schema","status"].includes(k)),"All37 validation roles read by the independent outer boundary");
req(S.includes("req(Object.keys(b).length===24")&&S.includes("host_input_validation_record:b.host_input_validation_record"),"Complete binding24 is compared without rewriting original receipt bytes");
req(S.includes("same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1}")&&S.includes("parent_storage_transfers<=c.request_counts.parent_archive_endpoint_requests"),"Observed current request counters joined and ordered");
req(S.includes("c.accepted395_original_context_files===10&&c.accepted399_custody_context_files===8"),"Successful custody requires both original snapshots with different native roles");
const cfg=spec.host_binding_export;
same(cfg.members,["receipts/current-component-binding.json","receipts/host-accepted395-input-validation.json"],"Two separate current originals literal members");
req(cfg.prefix==="ACTUAL196_LAST1_HOST_BINDING"&&cfg.first_transfer_id===9600000000&&cfg.maximum_files===2,"Separate binding IDs9600000000 and1");
req(cfg.chunk_raw_bytes===12288&&cfg.chunk_base64_bytes===16384&&cfg.per_file_bytes===1048576&&cfg.total_original_bytes===2097152&&cfg.console_bytes===4194304&&cfg.wall_seconds===20,"Separate binding finite transport bounds");
req(B.includes("ACTUAL196_LAST1_HOST_BINDING")&&B.includes("9600000000")&&B.includes("native_raw_members_added"),"Selected separate decoder matches producer framing and zero native member field");
req(S.includes("completeBindingExport")&&S.includes('bindings.files.map(f=>f.member).sort()'),"Separate export report/member bijection is enforced");
const ray=spec.ray_binary_export;
req(ray.record.bytes===602216&&ray.record.computed_git_blob==="c8b6795efb31e5be4b10d73fafafc27c185ab55f","Exact previously admitted ray binary identity");
req(Math.ceil(ray.record.bytes/ray.chunk_raw_bytes)===50&&ray.record.bytes-49*ray.chunk_raw_bytes===104,"Exact binary50 chunks and104-byte final chunk");
req(ray.raw_byte_cap===1048576&&ray.console_byte_cap===2097152&&ray.chunk_raw_bytes===12288&&ray.chunk_base64_bytes===16384&&ray.wall_seconds===20&&ray.maximum_files===1,"Ray bounded binary-only protocol");
req(R.includes("frames.length<53")&&R.includes("!exportSeen")&&R.includes("v.index===parts.length")&&R.includes("parts.length<50"),"Binary stream finite frame count, serial chunks and no frames after EXPORT");
req(R.includes("U.decodeCanonicalBase64(v.base64)")&&R.includes("U.encodeCanonicalBase64(raw)")&&R.includes("U.rawIdentity(raw)"),"Binary base64 transport joins complete raw-byte identity");
req(!R.includes("utf8Decode")&&!R.includes("TextDecoder")&&!R.includes("fromCharCode"),"No ray object bytes decoded as UTF8");
req(R.includes("parts.length===50&&bytesRead===602216")&&R.includes("same(bare,begin"),"Complete ray requires all original chunks and matching complete header");
req(R.includes('keys(v,["transfer_id","member","index","count","base64"]')&&R.includes("U.parseLosslessJSON(m[2]).value"),"Binary frame shape and lossless JSON header parsing");
req(R.includes("expected.require_complete")&&R.includes("if(expected.require_complete)require(delivered"),"Explicit strict or diagnostic binary mode");
req(R.includes('files=complete?')&&R.includes("missing_bytes_synthesized:0")&&R.includes("receipt_body_held:false"),"Partial binary output never synthesizes bytes or artifact-only receipt bodies");
req(R.includes("mathematical_admission:false")&&R.includes("new_native_acceptance:false")&&R.includes("native_raw_members_added:0")&&R.includes("host_binding_members_added:0"),"Ray transport grants no mathematical or native inventory credit");
req(S.includes('req(rayComplete,"Successful whole custody includes requested exact admitted ray binary delivery")'),"Outer success requires requested complete ray delivery");
req(S.includes("primary!==null&&nativeReady&&completeNative31&&parentNative!==null&&acceptance!==null&&attempt!==null"),"Outer success requires genuine whole31+2, native candidate and primary");
req(S.includes('status:fullHostCandidate?')&&S.includes('"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"')&&S.includes("mathematical_admission:false"),"Failure qualification and outer-only non-admission are explicit");
req(S.includes('artifact_only_records:')&&S.includes("current_output_archive_bodies_held:false")&&S.includes("canonical_ledger_entries_added:0"),"Archive-only bodies and ledger admission remain outside outer proof");
for(const [role,entry]of [["outer_reader","verifyActual196Last1AfterFull28Outer"],["ray_decoder","decodeAccepted399RayOleanOriginal"]]){
 new Function(source(role)+"\nreturn "+entry+";");
 req(true,role+" JavaScript syntax compilation only; returned function not called");
}
req(P.manual_interface_review.selected_outer_read_complete&&P.manual_interface_review.selected_binary_decoder_read_complete&&P.manual_interface_review.selected_binding_decoder_read_complete,"Manual whole outer/decoder source read recorded");
req(P.manual_interface_review.findings.length===1&&P.manual_interface_review.findings[0].selected_reader===C.selected.outer_reader.computed_git_blob,"One concrete count defect closed in selected source");
req(P.manual_interface_review.authorship_disclosure.includes("authored the unchanged316954"),"Prior native/infrastructure authorship disclosed");
req(Object.values(P.manual_interface_review.operations).every(x=>x===0),"No actual, decoder, fixture, native, provider or old source gate invocation");
req(A.publication_files_including_index===30&&new Set(A.publication.map(x=>x.path)).size===29,"Sole corrected author packet exact30 publication paths");
return{schema:"p196-last1-outer-controls-independent-source-checks-v1",status:"PASS_FOCUSED_SOURCE_INTERFACE_REVIEW_NO_CURRENT_EXECUTION",selected:C.selected,author_index:P.final_author_index.record,source_input_record:P.correction_input_record,original_inverse:I.inverse.record,correction_inverse:C.inverse.record,complete_pooled_bodies:Object.keys(pool).length,original_pairs:6,original_spans:95,correction_pairs:4,correction_spans:9,native_current_originals:31,separate_current_originals:2,native_external_fields:22,outer_current_null_fields:16,ray_original_bytes:602216,ray_chunks:50,ray_final_chunk_bytes:104,source_only:true,authorship_disclosure:P.manual_interface_review.authorship_disclosure,operations:P.manual_interface_review.operations,checks,check_count:checks.length};
}
