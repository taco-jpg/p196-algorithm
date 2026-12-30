function reviewFoundation177OuterSource(I,U){
 "use strict";
 const checks=[],cache=new Map();
 const ok=(v,label)=>{if(!v)throw Error("Foundation177 independent source: "+label);checks.push({label,passed:true});};
 const eq=(a,b,label)=>ok(U.equalLosslessValues(a,b),label);
 const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 const id=body=>U.rawIdentity(U.utf8Encode(body,33554432));
 function auth(w,label){
  ok(w&&typeof w.body==="string"&&w.record,label+" whole body and record");
  const pin=norm(w.record),prior=cache.get(pin.computed_git_blob);
  if(prior){ok(prior.body===w.body,label+" same complete bytes");U.assertIdentity(prior.record,pin,label);}
  else{const got=id(w.body);U.assertIdentity(got,pin,label);cache.set(pin.computed_git_blob,{body:w.body,record:got});}
  checks.push({label:label+" byte identity",passed:true});
  return w.body;
 }
 function contains(body,items,label){for(const s of items)ok(body.includes(s),label+": "+s);}
 function patch(before,after,positions,label){
  const p=positions.slice().sort((a,b)=>a.before_offset-b.before_offset);let cursor=0,result="";
  for(const x of p){
   ok(Number.isSafeInteger(x.before_offset)&&Number.isSafeInteger(x.after_offset)&&x.before_offset>=cursor,label+" ordered positioned span");
   ok(before.slice(x.before_offset,x.before_offset+x.removed.length)===x.removed,label+" exact before slice");
   ok(after.slice(x.after_offset,x.after_offset+x.inserted.length)===x.inserted,label+" exact after slice");
   ok(U.utf8Encode(before.slice(0,x.before_offset),33554432).length===x.before_utf8_offset&&U.utf8Encode(after.slice(0,x.after_offset),33554432).length===x.after_utf8_offset,label+" UTF16 and UTF8 positions");
   result+=before.slice(cursor,x.before_offset)+x.inserted;cursor=x.before_offset+x.removed.length;
  }
  result+=before.slice(cursor);ok(result===after,label+" forward complete reconstruction");
  cursor=0;result="";
  for(const x of positions.slice().sort((a,b)=>a.after_offset-b.after_offset)){
   ok(x.after_offset>=cursor,label+" reverse nonoverlap");
   result+=after.slice(cursor,x.after_offset)+x.removed;cursor=x.after_offset+x.inserted.length;
  }
  result+=after.slice(cursor);ok(result===before,label+" inverse complete reconstruction");
 }
 ok(I.schema==="p196-foundation177-outer-independent-source-input-v1","Independent source-only input");
 const E=I.base_source;
 ok(E.schema==="p196-foundation177-relaxed-witness-outer-actual-source-input-v1","Complete author source input");
 U.assertIdentity(id(JSON.stringify(E,null,2)+"\n"),I.base_source_record,"Exact assembled author input");
 ok(I.base_source_record.computed_git_blob==="c6ae05cf16a6b0c3d6f28f2e8ff2ee934e951f41","Frozen assembled input pin");
 const V=JSON.parse(auth(E.inverse,"Original six-pair inverse"));
 eq(V.counts,{pairs:6,stages:83,positions:85,complete_pool_bodies:88},"Original complete inverse dimensions");
 ok(V.coordinate_system==="ECMASCRIPT_UTF16_OFFSETS"&&V.secondary_offsets==="EXACT_UTF8_BYTE_OFFSETS","Explicit positioned source coordinates");
 for(const [git,w]of Object.entries(V.pool)){auth(w,"Inverse pool "+git);ok(norm(w.record).computed_git_blob===git,"Inverse pool key");}
 for(const [git,w]of Object.entries(E.support_pool)){auth(w,"Support pool "+git);ok(norm(w.record).computed_git_blob===git,"Support pool key");}
 const role=n=>{const p=E.roles[n];ok(p&&E.support_pool[p.computed_git_blob],"Complete source role "+n);const w=E.support_pool[p.computed_git_blob];U.assertIdentity(norm(w.record),p,n);return w;};
 for(const [name,pin]of Object.entries(E.roles))U.assertIdentity(norm(role(name).record),pin,"Complete role "+name);
 let stages=0,positions=0;
 for(const pair of V.pairs){
  let head=pair.before;
  for(const s of pair.stages){
   eq(s.before,head,"Continuous inverse stage "+pair.role+"/"+s.stage);
   const a=V.pool[s.before.computed_git_blob],b=V.pool[s.after.computed_git_blob];
   ok(a&&b,"Whole before/after stage bodies");
   patch(a.body,b.body,s.positions,pair.role+"/"+s.stage);head=s.after;stages++;positions+=s.positions.length;
  }
  eq(head,pair.after,"Final source pair endpoint "+pair.role);
  eq(pair.after,E.roles[pair.role],"Original selected pair "+pair.role);
 }
 ok(stages===83&&positions===85,"All original inverse stages and positions");
 const CInv=JSON.parse(auth(I.correction_inverse,"Optional-conclusion complete correction"));
 eq(CInv.counts,{pairs:4,stages:4,positions:4},"Narrow complete four-pair correction");
 const aliases={reader:"outer_verifier",template:"actual_template",contract:"contract",recipe:"recipe"};
 for(const p of CInv.pairs){
  const a=auth(p.before,"Correction before "+p.role),b=auth(p.after,"Correction after "+p.role);
  patch(a,b,p.positions,"Optional conclusion "+p.role);
  const roleName=aliases[p.role];ok(roleName,"Only four authorized correction roles");
  eq(norm(p.before.record),E.roles[roleName],"Exact preserved baseline "+roleName);
  eq(norm(p.after.record),norm(I.selected[roleName].record),"Final selected correction "+roleName);
 }
 const selectedPins={
  outer_verifier:"a207a45c18cdd48d6dff4247f0ea988ab1fe5d02",
  actual_template:"8c22455a5fd6852765d3bff81b7c64a60eeab3b8",
  contract:"e7043280e7af409e3358c643aa51cb9c072931ec",
  recipe:"1f0cad538922de69dbce3f4e9319cb887c1ee339",
  binding_decoder:"ac915e0ee350c4a59602047fdbe9985335fb3b47",
  decoder_template:"e734c0a410430db0fdd770e13574b38562ef72fe"
 };
 eq(Object.keys(I.selected).sort(),Object.keys(selectedPins).sort(),"Exactly six final controls");
 for(const [n,g]of Object.entries(selectedPins)){auth(I.selected[n],"Final "+n);ok(norm(I.selected[n].record).computed_git_blob===g,"Final immutable pin "+n);}
 for(const n of ["binding_decoder","decoder_template"])eq(norm(I.selected[n].record),E.roles[n],"Unchanged separate decoder "+n);
 const R=I.selected.outer_verifier.body,D=I.selected.binding_decoder.body,T=JSON.parse(I.selected.actual_template.body);
 const C=JSON.parse(I.selected.contract.body),Q=JSON.parse(I.selected.recipe.body),DT=JSON.parse(I.selected.decoder_template.body);
 const H=role("fixed_host_source").body,S=JSON.parse(role("fixed_host_spec").body),W=role("fixed_host_workflow").body;
 const A=JSON.parse(role("fixed_inactive_activation").body),N=role("fixed_native_controller").body,SC=JSON.parse(role("fixed_native_scope").body);
 const NB=JSON.parse(role("fixed_native_inactive").body),NT=JSON.parse(role("native_actual_template").body);
 const API=JSON.parse(role("producer_api").body),NA=JSON.parse(role("native_api").body);
 const sourcePinMap={fixed_host_source:"2b01ae2396676ca6f81cbc0a60082faaf27a068f",fixed_host_spec:"9b06559b4d7b416fe9bf0c6257565ff791900e95",fixed_host_workflow:"d26d948daee24c76a4a08a4bddae6e0b7080c257",fixed_inactive_activation:"0bf371f7a0a9da59ae7ce170f146fc092c03a61f",fixed_native_controller:"838fb7e602899c3e2b496f7e866ccf09c5e5774f",fixed_native_scope:"3f6d9baed545a434669d22cdf5c7a9120bd1bebd",fixed_native_inactive:"77352204b40ecda1ee3faba765414ac8c6964351",native_actual_reader:"4118b7eb964043d9d51eb055e49aa0d3c87964e9",native_actual_template:"18c43854afcf580169d5cfc57433b7df0e5af5e5"};
 for(const[n,g]of Object.entries(sourcePinMap))ok(E.roles[n].computed_git_blob===g,"Literal producer/native reuse "+n);
 const F=JSON.parse(R.match(/^const FIXED=(.*);$/m)[1]),P=JSON.parse(R.match(/^const PARENT_REPORTED=(.*);$/m)[1]);
 eq(P,S.parent,"Reader literal parent equals frozen producer");
 eq(Object.keys(T.fixed).sort(),Object.keys(F).sort(),"Exact fixed source role set");
 for(const[n,p]of Object.entries(F)){auth(T.fixed[n],"Template fixed "+n);eq(norm(T.fixed[n].record),p,"Reader/template fixed pin "+n);}
 eq(F,C.current_source_approval.selected,"Final Root approval exact full role map");
 ok(S.state==="ROOT_BOUND_CURRENT403_FOUNDATION_FOR_177_RELAXED_WITNESS"&&!S.root_authority_source_pending&&!S.component_source_files_pending,"Bound producer entry state");
 contains(H,['spec["state"] == "ROOT_BOUND_CURRENT403_FOUNDATION_FOR_177_RELAXED_WITNESS"'],"Producer exact applicability");
 contains(R,['spec.state==="ROOT_BOUND_CURRENT403_FOUNDATION_FOR_177_RELAXED_WITNESS"'],"Reader same entry state");
 eq(S.foundation.context,SC.foundation_context,"One accepted Foundation pair shared");
 eq(S.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0},"Fresh cohort prior0");
 eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Unchanged finite group");
 eq(S.native_group_caps,SC.native_group_caps,"Producer/component group equality");
 ok(S.source_files.length===44&&S.source_preflight_count===47&&S.source_runtime_file_count===48&&E.producer_runtime_files.length===48,"Exact44/47/48 source closure");
 const fileNames=E.producer_runtime_files.map(x=>x.path);ok(new Set(fileNames).size===48,"Runtime source path bijection");
 for(const row of E.producer_runtime_files){ok(E.support_pool[row.record.computed_git_blob],"Whole runtime source present "+row.path);U.assertIdentity(norm(E.support_pool[row.record.computed_git_blob].record),row.record,row.path);}
 eq(S.component.native_counts,SC.counts,"Full native count map unchanged");
 eq(SC.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),[[10,21,12,11,15],[14],[7],[30,31],[26],[0,0]],"Literal twelve full interfaces");
 ok(SC.targets.length===6&&S.counts.new_modules===6&&S.counts.full_endpoints===12&&S.counts.explicit_arguments===177&&S.counts.native_stages===18,"Only fixed6/12/177/18 cohort");
 ok(SC.counts.retained_parent_objects===1&&SC.counts.retained_parent_context_files===2&&SC.counts.initial_context_objects===1&&SC.counts.initial_context_files===14&&SC.counts.final_context_objects===7&&SC.counts.final_context_files===20,"Strict1/2 to1/14 to7/20");
 const raw=[...SC.output_contract.extra_native_members];
 for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;raw.push(n+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+n+"/"+tail);}
 for(let i=1;i<=18;i++){const n=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+n+"/"+tail);for(const dir of ["stage-inputs","stage-results"])raw.push(dir+"/"+n+".json");}
 ok(raw.length===121&&new Set(raw).size===121,"121 exact original member set");
 eq(raw.slice().sort(),C.native.success_members.slice().sort(),"Contract literal121");
 eq(C.native.external_fields,Object.keys(NT.external_expected),"Native22 field bridge contract");
 eq(Q.native_bridge,C.native_bridge,"Recipe complete22 bridge");
 eq(C.native_bridge.fields,Object.keys(NT.external_expected),"Native template bridge keys");
 ok(Object.keys(NT.external_expected).length===22&&Object.values(NT.external_expected).every(v=>v===null)&&NT.raw_files===null,"Native future inputs remainNULL");
 ok(Object.keys(T.execution).length===6&&Object.values(T.execution).every(v=>v===null),"Outer current execution entirelyNULL");
 for(const n of ["runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original"])ok(T[n]===null,"No invented current input "+n);
 ok(Object.values(DT.expected).every(v=>v===null)&&DT.log===null,"Separate decoder inputs NULL");
 ok(T.original_log_acquisition_requests===0&&T.current_output_archive_body_requests===0&&T.current_output_archive_bodies_held===false,"No current intake in template");
 for(const n of ["base_commit","root_host_review","fresh_carrier_clearance"])ok(A[n]===null,"Inactive authority "+n);
 ok(Object.values(S.future).every(v=>v===null),"All producer future execution NULL");
 const oldR=role("outer_verifier").body;
 const rp=CInv.pairs.find(p=>p.role==="reader");
 ok(rp.positions.length===1&&rp.before.body===oldR&&rp.after.body===R,"One concrete source predicate correction");
 contains(R,['["success","failure"].includes(steps.compact.conclusion)','q.created===false&&q.usable_compact===false&&q.archive_record===null&&q.compact_binding_record===null','q.failure&&typeof q.failure.type==="string"','q.created===true&&q.usable_compact===true&&q.failure===null&&completeCustody','primary!==null&&steps.upload.conclusion==="success"'],"Original optional outcomes preserve strict usable-state distinction");
 ok(!R.includes('req(steps.compact.conclusion==="failure"'),"Unsupported conclusion-only assumption removed");
 eq(Q.optional_creation_failure_conclusions.allowed_terminal_conclusions,["success","failure"],"Metadata preserves tolerated conclusion alternatives");
 const exportCfg=S.host_binding_export;
 eq(exportCfg,C.original_transport.separate,"Complete separate output contract");
 eq(exportCfg.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Two distinct originals outside native121");
 ok(exportCfg.first_transfer_id===9800000000&&exportCfg.chunk_raw_bytes===12288&&exportCfg.chunk_base64_bytes===16384&&exportCfg.maximum_files===2&&exportCfg.per_file_bytes===1048576&&exportCfg.total_original_bytes===2097152&&exportCfg.console_bytes===4194304&&exportCfg.wall_seconds===20,"Exact separate framing and finite bounds");
 for(const name of ["FOUNDATION177_SOURCE","FOUNDATION177_HOST_FAILURE","FOUNDATION177_CUSTODY","FOUNDATION177_REUSABLE_COMPACT"])ok(R.includes(name)&&(H.includes(name)||JSON.stringify(S).includes(name)),"Exact original producer marker "+name);
 contains(D,['v.transfer_id-9800000000','report.native_raw_members_added===0','native_raw_members_added:0','String(expected.run_id)','normalize(expected.log_record)','U.decodeCanonicalBase64','U.parseLosslessJSON(body)','frameCount<=180','total<=2097152'],"Bounded separate source transport");
 ok(!D.includes("native31_members_added")&&!D.includes("native31_files_added"),"No obsolete31 report property");
 contains(R,['U.parseLosslessJSON(raw).value','U.parseLosslessJSON(U.utf8Decode(raw)).value','U.parseLosslessJSON(f.body).value','const value=JSON.parse(p.body)','hashes.every(x=>/^[0-9a-f]{40}$/.test(x)&&x===hashes[0])'],"Original lossless values and conflict-rejecting record normalization");
 contains(R,['delta.length===2','same(I.activation_delta.parents,[e.base_commit]','U.assertIdentity(logRecord,norm(I.original_log.record)','safeInt(I.original_log_acquisition_requests,1)','native.file_count===native.files.length','new Set(native.files.map(f=>f.member)).size===native.files.length','native.files.length===121','same(begin,complete','U.equalBytes(reconstructed,bytes)','same(bindings.reports,actualReports','r.native_raw_members_added===0'],"Immutable execution/LOG/index/frame correspondence");
 contains(R,['schema:spec.component.binding_schema','workflow_name:spec.workflow.name,job_name:spec.workflow.job_key','current_carrier_record:nativePin(currentCarrier)','current_native_prior_attempts:0','same(b,expected','same(r.copied_files,scope.foundation_context','r.runtime_regular_file_count===4672','r.native_acceptance_claimed===false'],"Exact current binding and Foundation copy");
 eq(Object.keys(NB).sort(),S.component.binding_keys.slice().sort(),"23 binding fields");
 ok(Object.keys(NB).length===23&&S.foundation_copy_contract.required_fields.length===30,"23+30 exact record dimensions");
 contains(H,['"foundation-copy.original.json"','"receipts/current-component-binding.json"','"current_native_prior_attempts":0','"project_objects_installed":1','"project_files_installed":2'],"Producer copy/binding literals");
 contains(R,['host_run_binding_record:norm(I.activation.record)','host_actual_output_review:null','foundation_copy_original:{record:copyOriginal.record,body:copyOriginal.body}','raw_file_records:Object.fromEntries','nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved'],"Current22 bridge is gated on complete originals");
 eq(C.current_source_approval.schema,"p196-root179-foundation177-relaxed-witness-complete-source-approval-v1","Final Root approval schema");
 eq(C.first_intake_clearance.schema,"p196-root179-foundation177-current403-first-intake-clearance-v1","Final current403 clearance schema");
 contains(R,[C.current_source_approval.schema,C.current_source_approval.status,C.first_intake_clearance.schema,C.first_intake_clearance.status],"Final authority executable joins");
 ok(C.current_source_approval.additional_selected_keys_allowed===false&&C.first_intake_clearance.base_commit===null,"Final Root map exact and current clean base not invented");
 eq(C.native.ng7_query,"NOT_QUERIED","NG7 source query qualification");
 ok(C.native.ng7_source_observed_axioms===null&&Object.keys(C.native.ng7_source_print_observations).length===0&&C.native.ng7_audit_origin==="FULL_IMPORTED_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY","NG7 imported audit remains independent of absent source query");
 ok(C.native.relaxed_witness_actual196_orbit_credit===0,"Relaxed witness gives no actual196 occurrence");
 const cp=S.reusable_compact;
 ok(cp.max_archive_bytes===2147483648&&cp.max_selected_files===2048&&cp.max_payload_bytes===2113929216&&cp.max_manifest_bytes===16777216&&cp.wall_seconds===300,"Unchanged finite compact limits");
 eq(C.current_observation_requirements.optional_outputs,API.compact,"Full compact producer/API contract literal");
 contains(W,["continue-on-error: true","foundation177-reusable.zip","compact-creation.json","steps.primary.outcome == 'success'"],"Two fixed optional upload paths and post-primary order");
 contains(R,['artifact_exists_implies_usable_zip:false','member_bijection_checked_by_this_reader:false','creation_body_held:false','compact_binding_body_held:false','primaryName="foundation177-relaxed-witness-current403-"','compactName="foundation177-relaxed-witness-reusable-"','q.whole_parent_members_selected===0','q.native_verdict_changed===false&&q.new_mathematical_credit===0'],"Primary, uploaded wrapper, inner ZIP and proof authority remain distinct");
 ok(C.current_observation_requirements.post_manifest_space_numbers_observable_in_LOG===false&&C.current_observation_requirements.retirement_space_numbers_observable_in_LOG===false&&C.current_observation_requirements.compact_free_space_numbers_observable_in_LOG===false&&C.current_observation_requirements.source_pre_intake_free_space_numbers_observable_in_LOG===true,"Only genuine exposed free-space values are LOG-verifiable");
 contains(R,['s.observed_free_bytes_before_intake>=spec.limits.minimum_free_bytes_before_intake','receipts/runtime-space-plan.json','receipts/runtime-retirement.json','optional compact-creation.json','optional compact-bindings.json','c.observed_runtime_retirement!==null','q.runtime_retirement_record!==null'],"Artifact-only observed receipts remain explicitly qualified");
 contains(H,['"exact_expanded_file_bytes":expanded_bytes','"observed_free_before_extraction":observed_free','"VERIFIED_RUNTIME_EXPANSION_RETIRED_ORIGINAL_ZIP_PRESERVED"','report["runtime_retirement_record"] = retirement_record','zip_roundtrip_all_member_bytes_verified=True'],"Producer performs actual manifest/free-space/retirement checks before reported compact success");
 contains(R,['const fullHostCandidate=e.terminal_outcome==="SUCCESS"','nativeReady&&completeNative121&&parentNative!==null&&acceptance!==null&&attempt!==null','OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION','mathematical_admission:false,current_project_object_admission:false','provider_requests_by_verifier:0,decoder_invocations_by_verifier:0'],"Strict full success and honest diagnostic failure boundary");
 for(const seg of E.unchanged_reader_segments){ok(role(seg.donor_role).body.includes(seg.body)&&R.includes(seg.body),"Reused exact reviewed machinery: "+seg.name);}
 ok((R.match(/check_count\s*:/g)||[]).length===1&&/check_count:checks\.length\s*\n\s*\};\s*\n\s*\}/.test(R),"check_count evaluated after all normalizations");
 new Function(R);new Function(D);checks.push({label:"Reader and decoder definitions parse without invoking either",passed:true});
 for(const[name,w]of Object.entries(I.evidence))auth(w,"Retained review evidence "+name);
 const PI=JSON.parse(I.evidence.producer_final_index.body);
 ok(norm(I.evidence.producer_final_index.record).computed_git_blob==="7224ba5e9fe034d751adbe328f65bb1b5c1bd378","Sole final producer index");
 for(const[k,roleName]of [["host","fixed_host_source"],["spec","fixed_host_spec"],["workflow","fixed_host_workflow"],["inactive","fixed_inactive_activation"]])eq(PI.selected[k],E.roles[roleName],"Final producer index exact "+k);
 ok(I.authorship.native_actual_reader_author==="ZeroGapReview"&&I.authorship.outer_control_author==="StripStatesReview"&&I.authorship.outer_producer_author==="CurrentGaps","Authorship limitations are explicit");
 return {schema:"p196-foundation177-outer-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_ACTUAL_OR_DECODER_INVOCATION",selected:Object.fromEntries(Object.entries(I.selected).map(([n,w])=>[n,norm(w.record)])),base_inverse:{pairs:6,stages:83,positions:85},correction_inverse:{pairs:4,stages:4,positions:4},source_body_identities:cache.size,checks,scope:{modules:6,endpoints:12,arguments:177,stages:18,native_originals:121,separate_originals:2,native_bridge_fields:22,prior:{attempts:0,wall_seconds:0,cpu_seconds:0}},qualification:"Independent source/interface and full positioned-inverse review. Existing native authority is reused with authorship disclosed. No current originals, actual output, fixture or proof result is created or evaluated.",operations:{actual_reader_invocations:0,decoder_invocations:0,native_actions:0,provider_original_requests:0,archive_requests:0,synthetic_fixtures:0,old_gate_replays:0,author_source_gate_replays:0,source_definition_parses:2},check_count:checks.length};
}
