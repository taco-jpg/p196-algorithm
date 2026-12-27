"use strict";
function checkFoundation177OuterActualSources(I,U){
 const checks=[],need=(v,m)=>{if(!v)throw Error("Foundation177 outer source: "+m);checks.push(m);};
 const same=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
 const hash=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 const norm=r=>{need(r&&typeof r==="object","Source record present");const n=r.bytes??r.size,g=r.computed_git_blob??r.git_blob;need(Number.isSafeInteger(n)&&n>=0&&/^[0-9a-f]{40}$/.test(g)&&/^[0-9a-f]{64}$/.test(r.sha256),"Complete source identity");if(r.bytes!==undefined&&r.size!==undefined)need(r.bytes===r.size,"No conflicting byte counts");if(r.computed_git_blob!==undefined&&r.git_blob!==undefined)need(r.computed_git_blob===r.git_blob,"No conflicting Git hashes");return{bytes:n,computed_git_blob:g,sha256:r.sha256};};
 need(I.schema==="p196-foundation177-relaxed-witness-outer-actual-source-input-v1","Exact source input schema");
 U.assertIdentity(hash(I.inverse.body),norm(I.inverse.record),"Complete inverse");
 const inverse=JSON.parse(I.inverse.body),pool={...inverse.pool,...I.support_pool};
 for(const [git,w] of Object.entries(pool)){const r=hash(w.body);same(r,norm(w.record),"Whole pooled source "+git);need(r.computed_git_blob===git,"Pool identity "+git);}
 function read(role){const r=I.roles[role];need(!!r,"Role exists "+role);const w=pool[norm(r).computed_git_blob];need(w&&typeof w.body==="string","Complete selected body "+role);same(hash(w.body),norm(r),"Selected source "+role);return w;}
 const V=read("outer_verifier").body,D=read("binding_decoder").body,T=JSON.parse(read("actual_template").body),C=JSON.parse(read("contract").body),R=JSON.parse(read("recipe").body);
 const H=read("fixed_host_source").body,S=JSON.parse(read("fixed_host_spec").body),W=read("fixed_host_workflow").body,A=JSON.parse(read("fixed_inactive_activation").body);
 const NS=JSON.parse(read("fixed_native_scope").body),NB=JSON.parse(read("fixed_native_inactive").body),API=JSON.parse(read("native_api").body),NT=JSON.parse(read("native_actual_template").body);
 const fixed=JSON.parse(V.match(/^const FIXED=(\{.*\});$/m)[1]);
 same(Object.keys(fixed).sort(),Object.keys(T.fixed).sort(),"Exact selected source roles");
 for(const [role,record] of Object.entries(fixed)){same(norm(record),norm(I.roles["fixed_"+role]),"Fixed reader identity "+role);same(hash(T.fixed[role].body),norm(record),"Template complete source "+role);}
 need(!V.includes('throw Error("SOURCE_ONLY_OUTER_PRODUCER_NOT_YET_BOUND")'),"Pending producer guard removed only in final bound source");
 Function(V);Function(D);need(true,"Definitions parse without invoking actual readers or decoders");
 let stages=0,positions=0;
 need(inverse.coordinate_system==="ECMASCRIPT_UTF16_OFFSETS","Literal positioned inverse coordinates");
 for(const pair of inverse.pairs){
  let current=pool[norm(pair.before).computed_git_blob].body;
  for(const s of pair.stages){
   same(hash(current),norm(s.before),"Stage before "+pair.role+"/"+s.stage);
   const after=pool[norm(s.after).computed_git_blob].body;let forward=current,backward=after;
   const ordered=[...s.positions].sort((a,b)=>a.before_offset-b.before_offset);
   for(let n=ordered.length-1;n>=0;n--){const p=ordered[n];need(forward.slice(p.before_offset,p.before_offset+p.removed.length)===p.removed,"Exact removed span "+pair.role+"/"+s.stage);forward=forward.slice(0,p.before_offset)+p.inserted+forward.slice(p.before_offset+p.removed.length);}
   for(const p of [...s.positions].sort((a,b)=>b.after_offset-a.after_offset)){need(backward.slice(p.after_offset,p.after_offset+p.inserted.length)===p.inserted,"Exact inserted inverse span "+pair.role+"/"+s.stage);backward=backward.slice(0,p.after_offset)+p.removed+backward.slice(p.after_offset+p.inserted.length);}
   need(forward===after&&backward===current,"Whole forward and inverse "+pair.role+"/"+s.stage);current=after;stages++;positions+=s.positions.length;
  }
  same(hash(current),norm(pair.after),"Final whole body "+pair.role);
  same(norm(pair.after),norm(I.roles[pair.role]),"Inverse selected role "+pair.role);
 }
 same(inverse.counts,{pairs:inverse.pairs.length,stages,positions,complete_pool_bodies:Object.keys(inverse.pool).length},"Complete inverse totals");
 for(const [k,v]of Object.entries(I.operations))need(v===0,"No actual/decoder/provider/native source operation "+k);
 same(norm(I.roles.fixed_native_controller),API.selected.controller,"Fixed native controller");
 same(norm(I.roles.fixed_native_scope),API.selected.scope,"Fixed native scope");
 same(norm(I.roles.fixed_native_inactive),API.selected.inactive,"Fixed native inactive binding");
 need(API.selected.controller.computed_git_blob==="838fb7e602899c3e2b496f7e866ccf09c5e5774f"&&API.selected.scope.computed_git_blob==="3f6d9baed545a434669d22cdf5c7a9120bd1bebd"&&API.selected.inactive.computed_git_blob==="77352204b40ecda1ee3faba765414ac8c6964351","Exact six-module source producer");
 need(norm(I.roles.native_actual_reader).computed_git_blob==="4118b7eb964043d9d51eb055e49aa0d3c87964e9"&&norm(I.roles.native_actual_template).computed_git_blob==="18c43854afcf580169d5cfc57433b7df0e5af5e5","Literal native actual controls remain separate");
 same(NS.counts,API.counts,"Whole native count table");
 need(NS.targets.length===6&&NS.targets.reduce((n,t)=>n+t.endpoints.length,0)===12&&NS.targets.reduce((n,t)=>n+t.full_statements.reduce((m,x)=>m+x.explicit_arguments,0),0)===177,"Six modules twelve complete endpoints177");
 need(NS.infrastructure.length===0&&NS.targets.every(t=>t.imports.length===1&&t.imports[0]==="P196.Foundations.LychrelDigitSums"),"Foundation-only closure and no infrastructure build");
 same(NS.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"New cohort prior0");
 same(NS.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Fixed1200 cumulative group caps");
 same(S.native_prior_debits,NS.prior_native_costs,"Host/native prior0");
 same(S.native_group_caps,NS.native_group_caps,"Host/native group caps");
 same(S.native_limits,NS.limits,"Host/native limits stay literal");
 same(S.runtime,NS.runtime,"Host/native exact R95");
 same(Object.keys(NB).sort(),API.binding.keys.slice().sort(),"Exact23 native binding fields");
 same(NS.foundation_copy_contract,API.copy_contract,"Exact30 copy contract");
 need(API.copy_contract.required_fields.length===30&&API.binding.keys.length===23,"Copy30 binding23");
 need(NS.counts.retained_parent_objects===1&&NS.counts.retained_parent_context_files===2&&NS.counts.initial_context_objects===1&&NS.counts.initial_context_files===14&&NS.counts.final_context_objects===7&&NS.counts.final_context_files===20,"Strict1/2 to1/14 to7/20");
 same(NS.output_contract.separate_host_originals,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Two original roles outside native121");
 same(API.output.native_raw_members.slice().sort(),C.native.success_members.slice().sort(),"Contract exact121 native original names");
 need(API.output.success_raw_count===121&&new Set(API.output.native_raw_members).size===121&&NS.output_contract.native_stage_prefixes.length===18,"Native121 and eighteen stages");
 same(Object.keys(NT.external_expected).sort(),C.native.external_fields.slice().sort(),"Exact22 native bridge fields");
 need(Object.keys(NT.external_expected).length===22&&Object.values(NT.external_expected).every(v=>v===null),"All native current fields remain NULL");
 need(NT.raw_files===null,"No current native originals; selected native template uses NULL");
 const ng=NS.targets.find(t=>t.module==="P196.Direct196Nongrowth.NongrowingNineColumn");
 need(ng.source_axiom_query_status==="NOT_QUERIED"&&ng.source_axiom_endpoints.length===0,"NG7 source query absence remains explicit");
 const nr=read("native_actual_reader").body;
 for(const token of ["source_observed_axioms","source_print_observations","FULL_IMPORTED_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY"])need(nr.includes(token),"Unchanged native source/audit observation distinction "+token);
 const unchanged=I.unchanged_reader_segments;
 for(const row of unchanged){const donor=read(row.donor_role).body,selected=read(row.selected_role).body;need(donor.includes(row.body)&&selected.includes(row.body),"Exact retained reader segment "+row.name);}
 need(V.includes("const completeNative121=")&&V.includes("native.files.length<=121")&&V.includes("for(let i=1;i<=18;i++)")&&V.includes("expected_success_native_raw_count:121"),"Exact outer native121 accounting");
 need(V.includes("I.current_output_archive_body_requests===0")&&V.includes("I.current_output_archive_bodies_held===false"),"No actual output archive acquisition by reader");
 need(V.includes("actualPathsObserved||e.terminal_outcome===\"FAILURE\"")&&V.includes("currentBinding")&&V.includes("materialization!==null"),"Unavailable paths only on failure; binding requires observed paths");
 need(V.includes("const nativeReady=haveBoth&&completeBindingExport")&&V.includes("nativeReady&&completeNative121"),"Native bridge requires both genuine originals; successful host requires complete121");
 need(V.includes("host_actual_output_review:null")&&R.native_bridge.host_actual_output_review==="SAVED_OUTER_RESULT_GIT_SHA_STRING","Avoid self-reference; saved outer review supplied as Git string");
 need(V.includes("workflow_name:spec.workflow.name,job_name:spec.workflow.job_key"),"Display workflow name versus job key kept distinct");
 need(V.includes("host_run_binding_record:norm(I.activation.record)"),"Outer activation is host_run_binding_record");
 need(V.includes("U.parseLosslessJSON")&&V.includes("U.decodeCanonicalBase64")&&V.includes("U.equalBytes(reconstructed,bytes)"),"Whole original-byte and lossless field joins retained");
 need(V.includes("raw.length<=8388608")&&V.includes("native.raw_bytes<=25165824"),"Unchanged generic raw recovery bounds");
 for(const r of I.producer_runtime_files){const w=pool[norm(r.record).computed_git_blob];need(w&&hash(w.body).computed_git_blob===norm(r.record).computed_git_blob,"Whole producer runtime file "+r.path);}
 need(S.source_files.length===I.protocol.supplied_source_count&&S.source_preflight_count===I.protocol.source_preflight_count,"Exact literal source preflight counts");
 need(H.includes('SPEC_GIT = "'+fixed.host_spec.computed_git_blob+'"'),"Producer selected SPEC_GIT");
 need(W.includes(fixed.host_source.computed_git_blob)&&W.includes(fixed.host_spec.computed_git_blob),"Workflow selected host/spec pins");
 need(A.controller_git_blob===fixed.host_source.computed_git_blob&&A.spec_git_blob===fixed.host_spec.computed_git_blob&&A.workflow_git_blob===fixed.host_workflow.computed_git_blob,"Inactive source identities");
 need(A.state==="INACTIVE_SOURCE_ONLY"&&A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null,"No current activation");
 same(Object.keys(T.execution).sort(),["source_commit","base_commit","run_id","job_id","attempt","terminal_outcome"].sort(),"Six exact current execution roles");
 need(Object.values(T.execution).every(v=>v===null),"Current outer execution NULL");
 for(const k of ["runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original"])need(T[k]===null,"Current original input NULL "+k);
 need(T.original_log_acquisition_requests===0&&T.current_output_archive_body_requests===0&&T.current_output_archive_bodies_held===false,"Input carries no current acquisition claim");
 const PA=JSON.parse(read("producer_api").body),PR=JSON.parse(read("producer_root_review").body),NP=JSON.parse(read("native_peer_review").body);
 for(const [a,b]of [["host","host_source"],["spec","host_spec"],["workflow","host_workflow"],["inactive","inactive_activation"]]){same(norm(PA.selected[a]),fixed[b],"Final producer API "+a);same(norm(PR.selected[a]),fixed[b],"Existing Root integration "+a);}
 need(PR.check_count===136&&PR.status==="ROOT_SOURCE_INTEGRATION_PASS_PENDING_AUTHOR_AND_OUTER_CLOSURE","Existing Root136 is authenticated without replay");
 need(norm(I.roles.native_peer_review).computed_git_blob==="c5abf0c9d697d33c04a09998bfe75ccc5203a7e5","Existing independent native773 source review is retained");
 same(PA.host_binding_export,S.host_binding_export,"Literal separate export complete contract");
 same(C.original_transport.separate,S.host_binding_export,"Reader contract literal separate exporter");
 need(S.host_binding_export.prefix==="FOUNDATION177_HOST_BINDING"&&S.host_binding_export.first_transfer_id===9800000000&&S.host_binding_export.chunk_raw_bytes===12288&&S.host_binding_export.chunk_base64_bytes===16384,"Exact separate frame namespace and bounds");
 for(const x of ["FOUNDATION177_HOST_BINDING","9800000000","p196-foundation177-relaxed-witness-host-original-binding-copy-export-v1","native_raw_members_added===0"])need(D.includes(x),"Decoder literal producer protocol "+x);
 need(!D.includes("native31_members_added")&&!D.includes("SOURCE_ONLY_OUTER_PRODUCER_NOT_YET_BOUND"),"Final decoder has no stale guard or native31 report field");
 const DT=JSON.parse(read("decoder_template").body);
 need(DT.log===null&&Object.values(DT.expected).every(v=>v===null)&&DT.invocations===0,"Separate decoder input remains unbound");
 same(S.parent,PA.parent403,"Exact genuine past403 parent metadata");
 const authority=JSON.parse(read("fixed_parent_authority").body),peer=JSON.parse(read("fixed_parent_peer").body),reusable=JSON.parse(read("fixed_parent_reusable").body);
 need(authority.schema==="p196-root179-actual403-final-scoped-native-admission-v1"&&authority.status==="ROOT_AND_INDEPENDENT_ADMISSION_CLOSED_ONE_FULL5_ENDPOINT","Literal adopted403 source authority");
 same(norm(S.parent.runtime_authority_record),norm(I.roles.fixed_parent_authority),"Parent source Root record");
 same(norm(S.parent.independent_review_record),norm(I.roles.fixed_parent_peer),"Parent source peer record");
 same(norm(S.parent.reusable_context_record),norm(I.roles.fixed_parent_reusable),"Parent reusable record");
 same(authority.execution,peer.execution,"Past Root/peer execution");
 same(authority.execution,reusable.execution,"Past Root/reusable execution");
 same(authority.current_output_artifact,{...S.parent.artifact,name:S.parent.artifact_name},"Exact reported parent403 archive identity");
 const context=m=>Object.fromEntries(Object.entries(m).map(([n,r])=>[n,norm(r)]));
 same(context(authority.accepted_context),context(S.parent_context_custody.accepted403.context),"Exact accepted403 byte projection");
 same(context(authority.complete_original_final_epoch),context(authority.accepted_context),"Whole original403 epoch preserved separately");
 need(S.parent_context_custody.accepted403.files===11&&S.parent_context_custody.accepted399.files===8&&S.parent_context_custody.accepted403.native_objects_installed===0&&S.parent_context_custody.accepted399.native_objects_installed===0,"Past contexts external to new Foundation input");
 same(C.storage,PA.storage,"Exact storage and receipt observation contract");
 same(C.current_observation_requirements.optional_outputs,PA.compact,"Exact compact API including creation-only observations");
 need(C.current_observation_requirements.post_manifest_space_numbers_observable_in_LOG===false&&C.current_observation_requirements.retirement_space_numbers_observable_in_LOG===false&&C.current_observation_requirements.compact_free_space_numbers_observable_in_LOG===false&&C.current_observation_requirements.source_pre_intake_free_space_numbers_observable_in_LOG===true,"No unavailable storage numbers inferred from receipt identities");
 function markerKeys(needle){const at=H.lastIndexOf(needle);need(at>=0,"Literal marker constructor exists "+needle);const tail=H.slice(at),end=tail.search(/\},\s*sort_keys=/);need(end>=0,"Complete literal marker dictionary "+needle);return [...new Set([...tail.slice(0,end).matchAll(/"([A-Za-z0-9_]+)"\s*:/g)].map(m=>m[1]))];}
 const sourceKeys=markerKeys('print("FOUNDATION177_SOURCE "+json.dumps({'),custodyKeys=markerKeys('print("FOUNDATION177_CUSTODY "+json.dumps({'),compactKeys=markerKeys('print(cfg["marker"]+" "+json.dumps({');
 for(const field of [...new Set([...V.matchAll(/\bc\.([A-Za-z0-9_]+)/g)].map(m=>m[1]))])need(custodyKeys.includes(field),"Every custody reader field exists in literal marker "+field);
 for(const field of [...new Set([...V.matchAll(/\bq\.([A-Za-z0-9_]+)/g)].map(m=>m[1]))])need(compactKeys.includes(field),"Every compact reader field exists in literal marker "+field);
 same(compactKeys.slice().sort(),PA.compact.marker_fields.slice().sort(),"Complete compact marker constructor/API bijection");
 for(const field of ["observed_free_bytes_before_intake","minimum_free_bytes_before_intake"])need(sourceKeys.includes(field)&&V.includes("s."+field),"Only actual source-space observations read "+field);
 for(const forbidden of ["exact_expanded_file_bytes","observed_free_bytes_after","required_free_bytes"])need(!V.includes("compactMarker.value."+forbidden)&&!V.includes("c."+forbidden)&&!V.includes("q."+forbidden),"Unavailable post-stage value not inferred "+forbidden);
 need(V.includes('artifacts.total_count<=2')&&V.includes('let primary=null,compactArtifact=null')&&V.includes('a.name===primaryName')&&V.includes('else compactArtifact=a'),"Distinct primary and optional upload metadata");
 need(V.includes('steps.compact_upload.conclusion==="success"')&&V.includes('primary!==null&&steps.upload.conclusion==="success"'),"Optional creation and upload require prior primary success");
 need(V.includes('["checkout","source","native","collect","upload"].every')&&!V.includes('Object.values(steps).every(s=>s.conclusion==="success")'),"Optional failure does not become required native/primary success");
 for(const status of PA.compact.creation_statuses)need(H.includes(status)&&V.includes(status),"Exact created/omitted/failed status "+status);
 need(V.includes('q.created===false&&q.usable_compact===false&&q.archive_record===null&&q.compact_binding_record===null')&&V.includes("CREATION_DIAGNOSTIC_UPLOAD_OBSERVED_NO_USABLE_ZIP_CLAIM"),"Creation-only optional upload cannot claim reusable ZIP");
 need(V.includes('reported_archive_record')&&V.includes('uploaded_artifact')&&V.includes('archive_body_held:false')&&V.includes('compact_binding_body_held:false')&&V.includes('member_bijection_checked_by_this_reader:false'),"Inner ZIP, upload wrapper and unheld payload remain distinct");
 need(V.includes('q.whole_parent_members_selected===0')&&V.includes('q.native_verdict_changed===false')&&V.includes('q.new_mathematical_credit===0'),"Optional custody changes no native verdict or credit");
 same(PA.compact.fixed_upload_files,[S.reusable_compact.archive_file,S.reusable_compact.creation_file],"Exact two optional upload files");
 need(W.includes('if: always() && steps.primary.outcome == \'success\'')&&W.split('continue-on-error: true').length-1===2,"Two isolated optional workflow steps");
 for(const f of PA.compact.fixed_upload_files)need(W.includes(S.reusable_compact.output_directory+"/"+f),"Fixed short optional upload path "+f);
 need(S.reusable_compact.max_archive_bytes===2147483648&&S.reusable_compact.max_selected_files===2048&&S.reusable_compact.max_payload_bytes===2113929216&&S.reusable_compact.max_creation_bytes===1048576,"Finite exact compact limits");
 need(S.limits.parent_max_archive_bytes===5368709120&&S.limits.collection_total_bytes===6442450944&&S.limits.runtime_total_file_bytes===8589934592,"Explicit current input, primary and runtime caps");
 need(H.includes('AFTER_NATIVE_CLOSE_AND_IMMUTABLE_CHECKS_BEFORE_PRIMARY_UPLOAD')||S.runtime_retirement.schedule==="AFTER_NATIVE_CLOSE_AND_IMMUTABLE_CHECKS_BEFORE_PRIMARY_UPLOAD","Runtime retirement has exact declared lifetime");
 need(H.indexOf("retire_verified_runtime_scratch(spec,out,remaining)")<H.indexOf('print("FOUNDATION177_CUSTODY "'),"Original retirement identity precedes primary inventory marker");
 need(C.current_source_approval.schema==="p196-root179-foundation177-relaxed-witness-complete-source-approval-v1"&&V.includes(C.current_source_approval.schema),"Root approval schema matches reader");
 need(C.first_intake_clearance.schema==="p196-root179-foundation177-current403-first-intake-clearance-v1"&&V.includes(C.first_intake_clearance.schema),"Root first-intake schema matches reader");
 same(C.current_source_approval.selected,fixed,"Root approval exact fixed role set");
 same(C.first_intake_clearance.parent_artifact,S.parent.artifact,"Root clearance exact parent subject");
 need(C.activation.active_state===S.state&&V.includes('state:"'+S.state+'"'),"Parent/config/activation operative state agrees");
 for(const pair of inverse.pairs)for(const stage of pair.stages)for(const p of stage.positions){need(U.utf8Encode(pool[norm(stage.before).computed_git_blob].body.slice(0,p.before_offset)).length===p.before_utf8_offset,"Exact before UTF8 coordinate "+pair.role);need(U.utf8Encode(pool[norm(stage.after).computed_git_blob].body.slice(0,p.after_offset)).length===p.after_utf8_offset,"Exact after UTF8 coordinate "+pair.role);}
 
 return {schema:"p196-foundation177-outer-actual-source-check-v1",status:"PASS_NEW_SOURCE_AND_INTERFACE_ONLY",selected:I.roles,counts:{checks:checks.length,inverse_pairs:inverse.pairs.length,inverse_stages:stages,inverse_positions:positions},checks,check_count:checks.length,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0,provider_requests:0,archive_requests:0,fixture_invocations:0,old_gate_invocations:0};
}
