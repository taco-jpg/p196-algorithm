return function derive(H,codecRaw,originalRaw,configRaw,dataRaw,mapRaw){
"use strict";
const K=new Function(codecRaw)()(H),checks=[],ck=(id,value)=>{checks.push({id,pass:!!value});if(!value)throw Error("STRONG_DERIVATION:"+id);};
const C=JSON.parse(configRaw),D=JSON.parse(dataRaw),M=JSON.parse(mapRaw),W=JSON.parse(originalRaw);
ck("exact-original",K.pinEq(H.pin(originalRaw),C.binding)&&C.binding.git_blob==="3e55bc099ac800808c0fb438fa81212f2127fdba");
ck("complete-genuine-DATA",K.pinEq(H.pin(dataRaw),C.original_DATA)&&C.original_DATA.git_blob==="48c8710c5aac270302e3244381081c52da969647"&&D.schema==="p196.Root-strong-full-progress-DATA.v1"&&D.status==="ACCEPTED_COMPLETE_STRONG_POLICY_TIMEOUT_DONOR_DATA"&&D.complete_original_archive_and_members===true&&D.native_acceptance===false&&K.eq(D.donor,Object.fromEntries(Object.entries(C).filter(([k])=>k!=="original_DATA"))));
ck("exact-config-type",C.schema==="p196.same-strong-policy-full-progress.donor.v1"&&C.status==="COMPLETE_DONOR_DATA_BOUND_NO_NATIVE_CREDIT");
ck("exact-original-run",C.run_id==="52808440909"&&C.job_id==="163463671890"&&C.attempt===1&&C.controller_commit==="53e3407bbf925d90e439a2aa7286cd5b9c75d9b6"&&C.ref==="refs/heads/main");
ck("exact-candidate",C.candidate.commit==="b283d2db20630113f53ca5f8ceff7d8212218480"&&C.candidate.tree==="4efae2793ddcbb93993fda3933a239dbdb728546");
ck("cache-availability-and-credit-null",C.cache_availability===null&&C.completed_build_count===null&&C.inherited_replay_acceptance===false&&C.native_acceptance===false);
ck("exact-cache-key",C.cache_key==="p196-final-strong-fresh-810cb3bbcf5e648d385198ff349718b314ae88f20e577bfcb6f385da3c0cf07d-52808440909-1");
ck("original-marker",C.marker.bytes===2428431&&C.marker.sha256==="b9c2fdef338e0aa2b05930565cf2a3ce8b2cdec596d466ac4b468c88bd5b1710");
ck("all13-donor-records",Object.keys(C.files).length===13&&C.original_member_count===53&&K.pinEq(C.files["final-binding.json"].identity,C.binding));
ck("whole-canonical-wire",K.encoded(W)===originalRaw);
const original=K.expand(W),round=K.compact(original);
ck("whole-original-codec-inverse",K.encoded(round)===originalRaw&&K.pinEq(round.expanded_identity,W.expanded_identity));
ck("whole-source-counts",K.eq(original.source.counts,C.source_counts)&&C.source_counts.tracked_files===68450&&C.source_counts.native_inputs===8185&&C.source_counts.mathematical_inputs===8181&&C.source_counts.active_modules===7492);
ck("literal-candidate-relation",original.candidate_commit===C.candidate.commit&&original.candidate_tree===C.candidate.tree);
const sf=K.fingerprint(original.source),oldExecution=original.compiler_policy_execution;
ck("source-fingerprint",sf===oldExecution.source_state_sha256);
ck("original-fresh-strong-mode",oldExecution.mode==="fresh-project-cache"&&oldExecution.cache_restore_allowed===false&&oldExecution.cache_fallback_allowed===false&&oldExecution.fresh_official_replays_required===7492&&oldExecution.accepted_unchanged_count_required===0&&oldExecution.inherited_replay_acceptance===false&&oldExecution.native_acceptance===false);
ck("exact-strong-policy",K.eq(original.runtime_contract.compiler_policy,C.runtime_key.compiler_policy)&&K.eq(C.runtime_key.compiler_policy.compiler_argv_prefix,["-j1","-s65536","-DElab.async=false","-DwarningAsError=true"])&&K.eq(C.runtime_key.compiler_policy.checker_argv_prefix,[])&&C.runtime_key.compiler_policy.competing_thread_options==="rejected-before-native");
ck("official4.19-runtime",C.runtime_key.toolchain==="leanprover/lean4:v4.19.0"&&C.runtime_key.lean_commit==="6caaee842e9495688c1567e78c0e68dbb96942aa"&&C.runtime_key.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&C.runtime_key.historical_shared_library_equality===null);
const controls=Object.fromEntries(Object.entries(M.current_controls).map(([n,p])=>[n,{bytes:p.bytes,sha256:p.sha256}]));
ck("fifteen-controls",Object.keys(controls).length===15&&K.eq(Object.keys(controls).sort(),Object.keys(original.control_files).sort())&&M.changed.length===5&&M.unchanged.length===10&&K.eq(Object.keys(C.control_transition).sort(),M.changed.slice().sort()));
for(const [n,p]of Object.entries(controls)){
 const old=original.control_files[n],mp=M.original_controls[n];ck("original-control/"+n,K.eq(old,{bytes:mp.bytes,sha256:mp.sha256}));
 ck("current-control/"+n,M.changed.includes(n)?K.eq(C.control_transition[n],{before:old,after:p}):K.eq(old,p));
}
const execution={schema:"p196.compiler-policy.same-strong-policy-full-continuation.v1",mode:"same-strong-policy-build-progress",source_state_sha256:sf,donor:C,cache_restore_allowed:true,cache_fallback_allowed:false,compilation_progress_only:true,inherited_replay_acceptance:false,fresh_official_replays_required:7492,accepted_unchanged_count_required:0,prior_probe_success_required:false,native_acceptance:false};
const current={...original,control_files:controls,compiler_policy_execution:execution},N=K.compact(current),raw=K.encoded(N),currentPin=H.pin(raw);
ck("current-wire-bound",currentPin.bytes<=16*1024*1024&&N.expanded_identity.bytes<=64*1024*1024);
for(const n of ["schema","directories","tracked_rows","native_indices","mathematical_indices","module_indices","source_metadata"])ck("literal-wire/"+n,K.eq(W[n],N[n]));
for(const n of Object.keys(W.binding_metadata).filter(n=>!["control_files","compiler_policy_execution"].includes(n)))ck("literal-binding/"+n,K.eq(W.binding_metadata[n],N.binding_metadata[n]));
ck("complete-current-expansion",K.eq(K.expand(N),current));
const inverse={...N,binding_metadata:{...N.binding_metadata,control_files:W.binding_metadata.control_files,compiler_policy_execution:W.binding_metadata.compiler_policy_execution},expanded_identity:W.expanded_identity};
ck("whole-structural-inverse",K.encoded(inverse)===originalRaw);
const changes=[
 {path:["binding_metadata","compiler_policy_execution"],before:W.binding_metadata.compiler_policy_execution,after:N.binding_metadata.compiler_policy_execution},
 {path:["binding_metadata","control_files"],before:W.binding_metadata.control_files,after:N.binding_metadata.control_files},
 {path:["expanded_identity"],before:W.expanded_identity,after:N.expanded_identity}];
const spans=changes.map(c=>{const removed=K.encoded(c.before,false),inserted=K.encoded(c.after,false),offset=originalRaw.indexOf(removed);ck("unique-whole-span/"+c.path.join("."),offset>=0&&originalRaw.indexOf(removed,offset+1)===-1);return{path:c.path,offset,removed_utf8:removed,inserted_utf8:inserted};}).sort((a,b)=>a.offset-b.offset);
let pos=0,forward="",shift=0;const inverseSpans=[];
for(const s of spans){ck("nonoverlap/"+s.path.join("."),s.offset>=pos);forward+=originalRaw.slice(pos,s.offset)+s.inserted_utf8;pos=s.offset+s.removed_utf8.length;inverseSpans.push({offset:s.offset+shift,removed_utf8:s.inserted_utf8,inserted_utf8:s.removed_utf8});shift+=s.inserted_utf8.length-s.removed_utf8.length;}
forward+=originalRaw.slice(pos);ck("three-span-whole-forward",forward===raw);
let back=raw;for(const s of inverseSpans.slice().reverse()){ck("inverse-span/"+s.offset,back.slice(s.offset,s.offset+s.removed_utf8.length)===s.removed_utf8);back=back.slice(0,s.offset)+s.inserted_utf8+back.slice(s.offset+s.removed_utf8.length);}
ck("three-span-whole-inverse",back===originalRaw);
return{wire:raw,result:{schema:"p196.strong-full-bound-wire-derivation.v1",status:"PASS_COMPLETE_SOURCE_BINDING_DERIVATION",conditions:checks.length,checks,original_binding:C.binding,current_binding:currentPin,original_expanded:W.expanded_identity,current_expanded:N.expanded_identity,source_fingerprint_sha256:sf,source_counts:original.source.counts,complete_selected_counts:{tracked:W.tracked_rows.length,directories:W.directories.length,native:W.native_indices.length,mathematical:W.mathematical_indices.length,modules:W.module_indices.length},Root_DATA:H.pin(dataRaw),donor_configuration:H.pin(configRaw),control_map:H.pin(mapRaw),codec_model:H.pin(codecRaw),changed_controls:M.changed,unchanged_controls:M.unchanged,whole_binding_inverse:true,complete_source_and_native_maps_literal:true,wire_spans:spans,wire_inverse_spans:inverseSpans,current_Python_constructor_execution:null,current_cache_census:null,current_native:null,current_authority:null,qualification:"Pure JavaScript representation/constructor reproduction against the accepted Python source. Original wire and expanded identity, all complete source maps and three exact reversible wire spans are verified. The actual current Python constructor/60 cases, exact authority, restored cache census/retirement,7492 fresh replays and five audits remain required."}};
};