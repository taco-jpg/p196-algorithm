/* Independent review of a past-parent binding delta; no actual verifier or decoder invocation. */
function checkCritical3Actual376BindingPeer(input,U){
 const checks=[];
 const need=(v,name)=>{if(!v)throw Error(name);checks.push({name,status:"PASS"});};
 const eq=(a,b,name)=>need(U.equalLosslessValues(a,b),name);
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const auth=(w,name,expected)=>{
   need(w&&typeof w.body==="string"&&w.record,name+" whole body");
   const r=U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes));
   U.assertIdentity(r,pin(w.record),name);
   if(expected)U.assertIdentity(r,pin(expected),name+" fixed");
   need(true,name+" exact bytes/SHA/Git");
   return w.body;
 };
 const expected={
  "authority": {
    "bytes": 10477,
    "computed_git_blob": "88233106440bb30bff9fa38678509b641c10c665",
    "sha256": "2ab1b34d54f1e4a2a0d879b67bec8eebbdb016dc94e15e4e91886a9ec91bcfbe"
  },
  "spec": {
    "bytes": 38890,
    "computed_git_blob": "acfd6a9f62dc65e6a29bded72f945ec82d1992a3",
    "sha256": "97939d539348aa51577eb714aad2a35aaab000deff0966170ee167ce4309759a"
  },
  "controller": {
    "bytes": 75331,
    "computed_git_blob": "6c1a5e4e3e27b37e6afd9c981267adbc866980be",
    "sha256": "0dc5c2006e46c2836f3de69d9584af3bd5eed589986b1af4c169bbbece646380"
  },
  "workflow": {
    "bytes": 3247,
    "computed_git_blob": "5958f4028e35c1040731592155cba341d24f36dc",
    "sha256": "9c36835ea1efa3e81792913950d5877594dd38182045317cafc4a9485792ff13"
  },
  "inactive": {
    "bytes": 816,
    "computed_git_blob": "67f247804f464ea96c08122f2c529f927df1c5d5",
    "sha256": "b419bb8e203baa9e5de3e96e5a5580a8056bca359cfdc52b6c7a5c387d5c8e8c"
  }
};
 need(input.schema==="p196-critical-ancestry3-actual376-runtime-binding-source-input-v1","Exact complete binding source input");
 auth(input.utility,"Established byte utility",{bytes:20373,computed_git_blob:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa",sha256:"c2c6b6131c542f09d33e4a0fa45ad6e6cbb05f2bc8ca60b2e0b937b5eb366425"});
 const inv=JSON.parse(auth(input.full_inverse,"Five complete source derivations",{bytes:943600,computed_git_blob:"94140af87e6a65aef1dd197de658886506ef7b65",sha256:"8bb8313b4918011cbd0da7c99125d5136ed657a402e76992748c240881d7682a"}));
 const baseIndex=JSON.parse(auth(input.baseline_index,"Frozen corrected outer source index",{bytes:22817,computed_git_blob:"3796080a68d1f632b8cf8c8e898ccedb991a9839",sha256:"a25065a0162ed07d21a20ad81622658a3db8bba920987c237fe5cc9b15419ac9"}));
 eq(inv.counts,{changed_derivations:5,positioned_stages:21,literal_supplied_sources:18,whole_pool_bodies:28},"Exact bounded inverse counts");
 need(Object.keys(inv.pool).length===28&&inv.pairs.length===5&&inv.literal_sources.length===18,"All complete pool bodies and source rows");
 for(const[sha,w]of Object.entries(inv.pool)){auth(w,"Source pool "+sha);need(pin(w.record).computed_git_blob===sha,"Pool key matches whole body");}
 const resolve=x=>{const w=inv.pool[x.body_ref];need(!!w,"Resolvable full body "+x.body_ref);eq(pin(w.record),pin(x.record),"Body-reference record");return w;};
 const files={};let spanCount=0;
 for(const p of inv.pairs){
   const before=resolve(p.before),after=resolve(p.after);
   let b=before.body;
   for(const[j,s]of p.stages.entries()){
     need(s.position===j+1&&Number.isSafeInteger(s.offset_utf16)&&s.offset_utf16>=0,"Ordered bounded span "+p.role+" "+j);
     U.assertIdentity(U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes)),pin(s.before_record),"Whole intermediate before");
     need(U.utf8Encode(b.slice(0,s.offset_utf16),U.LIMITS.logical_record_bytes).length===s.offset_utf8,"Exact UTF8 span offset");
     need(b.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before,"Exact removed source span");
     const beforeLineOffset=s.before_line===1?0:before.body.split("\n").slice(0,s.before_line-1).join("\n").length+1;
     need(before.body.slice(beforeLineOffset,beforeLineOffset+s.before.length)===s.before,"Exact original-before source line");
     const afterLineOffset=s.after_line===1?0:after.body.split("\n").slice(0,s.after_line-1).join("\n").length+1;
     need(after.body.slice(afterLineOffset,afterLineOffset+s.after.length)===s.after,"Exact final-after source line");
     b=b.slice(0,s.offset_utf16)+s.after+b.slice(s.offset_utf16+s.before.length);
     U.assertIdentity(U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes)),pin(s.after_record),"Whole intermediate after");
     need(b.slice(0,s.offset_utf16).split("\n").length===s.after_line,"Exact after source line");
     spanCount++;
   }
   need(b===after.body,"Complete forward source "+p.role);
   for(const s of [...p.stages].reverse()){need(b.slice(s.offset_utf16,s.offset_utf16+s.after.length)===s.after,"Exact reverse source span");b=b.slice(0,s.offset_utf16)+s.before+b.slice(s.offset_utf16+s.after.length);}
   need(b===before.body,"Complete inverse source "+p.role);
   eq(pin(after.record),pin(expected[p.role]),"Exact selected "+p.role);
   eq(pin(input.selected[p.role]),pin(expected[p.role]),"Author input selected "+p.role);
   files[p.role]={before,after,pair:p};
 }
 need(spanCount===21,"All21 source spans reconstructed");
 eq(Object.keys(files).sort(),["authority","controller","inactive","spec","workflow"],"Only five binding files changed");
 const S0=JSON.parse(files.spec.before.body),S=JSON.parse(files.spec.after.body),A=JSON.parse(files.authority.after.body),A0=JSON.parse(files.authority.before.body);
 const B0=JSON.parse(files.inactive.before.body),B=JSON.parse(files.inactive.after.body);
 eq(Object.keys(S),Object.keys(S0),"Spec fields remain literal");
 eq(Object.keys(S).filter(k=>!U.equalLosslessValues(S[k],S0[k])).sort(),["parent","state"],"Only spec parent/state changed");
 eq(Object.keys(S.parent),Object.keys(S0.parent),"Parent schema unchanged");
 need(S.state==="ROOT_BOUND_ONE_SELECTED_RUNTIME_COMPANION_FOR_ANCESTRY3","Only past eligible companion state bound");
 const boundParentKeys=new Set(["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion","artifact","artifact_name","manifest_record","primary_artifact","primary_binding_record","primary_payload_files","root_runtime_authority_record","observed_selection"]);
 for(const k of Object.keys(S0.parent))if(!boundParentKeys.has(k))eq(S.parent[k],S0.parent[k],"Preserved parent control "+k);
 for(const[k,v]of Object.entries(S.future))need(v===null,"Future current execution remains NULL "+k);
 need(S.parent.archive_body_held===false&&S.parent.native_admission_required===false,"No prior payload or proof admission invented");
 need(S.parent.project_objects_to_install===1&&S.parent.regular_files===3,"One Foundation pair from three-file companion");
 for(const p of inv.literal_sources){const w=resolve(p);const row=S.source_files.find(x=>x.path===p.path);need(!!row,"Supplied source path belongs to unchanged closure");eq(pin(row),pin(w.record),"Literal supplied source "+p.path);}
 need(S.source_files.length===18,"Exactly18 unchanged supplied sources");
 eq(S.component.controller.computed_git_blob,"b9b2bc84d84000076dd5ae0182e6e7ce0e767464","Literal native controller");
 eq(S.component.scope.computed_git_blob,"e0a1225ace0de40d1951a16058f9a1fc9fba61eb","Literal native scope");
 eq(S.component.inactive_binding.computed_git_blob,"d21657b1df0faacb9db44839eab82a5d9d1cbaa3","Literal native inactive");
 eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Native cumulative1200 unchanged");
 eq(S.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0},"Native prior0 unchanged");
 need(S.counts.new_modules===3&&S.counts.full_endpoints===6&&S.counts.explicit_arguments===27&&S.counts.native_stages===9&&S.counts.success_native_originals===67,"Native3/6/27/9/67 unchanged");
 need(S.counts.initial_objects===1&&S.counts.initial_context_files===8&&S.counts.final_objects===4&&S.counts.final_context_files===11,"Strict Foundation context unchanged");
 const oldSpec=pin(files.spec.before.record).computed_git_blob,newSpec=pin(files.spec.after.record).computed_git_blob;
 need(files.controller.before.body.split(oldSpec).length-1===1,"Only one host SPEC_GIT occurrence");
 need(files.controller.before.body.replace('SPEC_GIT = "'+oldSpec+'"','SPEC_GIT = "'+newSpec+'"')===files.controller.after.body,"Whole controller changes only SPEC_GIT");
 let workflow=files.workflow.before.body;
 for(const role of ["controller","spec"]){const old=pin(files[role].before.record).computed_git_blob,next=pin(files[role].after.record).computed_git_blob;need(workflow.split(old).length-1===1,"Single workflow pin "+role);workflow=workflow.replace(old,next);}
 need(workflow===files.workflow.after.body,"Whole workflow changes only two source pins");
 eq(Object.keys(B),Object.keys(B0),"Inactive activation schema unchanged");
 const changedActivation=["controller_git_blob","parent_artifact_id","spec_git_blob","workflow_git_blob"];
 eq(Object.keys(B).filter(k=>!U.equalLosslessValues(B[k],B0[k])).sort(),changedActivation,"Only inactive parent and three dependent pins");
 need(B.state==="INACTIVE_SOURCE_ONLY"&&B.base_commit===null&&B.root_host_review===null&&B.fresh_carrier_clearance===null,"No execution authority granted");
 for(const role of ["controller","spec","workflow"])need(B[role+"_git_blob"]===pin(files[role].after.record).computed_git_blob,"Inactive exact "+role+" pin");
 need(B.parent_artifact_id===17981385223&&S.parent.artifact.id===17981385223,"Sole reserved actual376 companion");

 const H=JSON.parse(auth(input.genuine_actual376_host_input,"Complete genuine Root host input",{bytes:2944211,computed_git_blob:"dc1d5afa183b4bd96205b86100819e4347eb6335",sha256:"c0d9bd3755d72350acc272f8c266f98b20d5d093dbe02639a53e97c4540edff3"}));
 const R=JSON.parse(auth(input.genuine_actual376_host_review,"Existing Root470 host result",{bytes:47162,computed_git_blob:"b54a522a4865b371ae363e9db8292ad8eaf53d25",sha256:"c20449b3792790da35317ce528a9d7f0444831517b7a37e7d3f5923e40eb4274"}));
 need(R.check_count===470&&R.status==="PASS_GENUINE_FOUNDATION_FULL93_RECOVERY372_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING","Root470 result authenticated without invoking its gate");
 need(A.schema==="p196-critical-ancestry3-runtime-companion-root-authority-v1"&&A.state==="ROOT_ADMITTED_COMPLETE_RUNTIME_CUSTODY_ONLY","Narrow runtime-custody authority state");
 eq(Object.keys(A),Object.keys(A0),"Authority schema remains literal");
 eq(A.producer_source,A0.producer_source,"No producer source substitution");
 const E={source_commit:"b966b92ce697b154df10f020e3bef3b7d739b009",base_commit:"21bc79f10bd21aa147a27621f6d991bc1aa21132",run_id:52120507222,job_id:161164041588,attempt:1,terminal_conclusion:"success"};
 eq(A.producer_execution,E,"Exact genuine actual376 historical execution");
 for(const[k,v]of Object.entries(E))eq(S.parent[k],v,"Bound parent "+k);
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt"]){eq(H.execution[k],E[k],"Root input execution "+k);eq(R.execution[k],E[k],"Root result execution "+k);}
 need(R.execution.terminal_outcome==="SUCCESS","Root observed terminal success");
 for(const[role,key]of [["host","host_source"],["spec","host_spec"],["workflow","host_workflow"],["selector","host_selector"]]){
   auth(H[key],"Literal observed producer "+role);
   eq(pin(A.producer_source[role]),pin(H[key].record),"Authority literal producer "+role);
   eq(pin(S.producer[role]),pin(H[key].record),"Spec literal producer "+role);
 }
 eq(pin(S.parent.root_runtime_authority_record),pin(files.authority.after.record),"Spec exact runtime authority pin");
 need(files.authority.pair.after_path===S.parent.root_runtime_authority_file,"Exact authority repository path");
 need(A.project_objects_to_install===1&&A.native_admission_claimed===false&&S.parent.native_admission_required===false,"Runtime authority grants no native proof credit");
 need(A.companion_selected===true&&A.primary_upload_success===true&&A.companion_upload_success===true,"Observed successful companion and primary upload");
 eq(A.companion_artifact,{...S.parent.artifact,name:S.parent.artifact_name},"Companion exact parent binding");
 eq(A.primary_artifact,S.parent.primary_artifact,"Primary remains separate metadata");
 eq(A.manifest_record,S.parent.manifest_record,"Reported manifest identity bound");
 eq(A.primary_binding_record,S.parent.primary_binding_record,"Reported primary inventory identity bound");
 eq(A.primary_payload_files,S.parent.primary_payload_files,"Exact reported642 payload count");
 need(A.primary_payload_files===642,"Literal actual376 payload count");
 const originalNames=["artifacts","primary_custody_marker","selector_marker","terminal_jobs"];
 eq(Object.keys(A.originals).sort(),originalNames,"Exactly four complete original observation roles");
 const observed={};
 for(const[k,w]of Object.entries(A.originals)){
   eq(Object.keys(w).sort(),["body","record"],"Exact original wrapper "+k);
   const body=auth(w,"Genuine original observation "+k);
   need(pin(w.record).bytes<=S.limits.small_json_bytes,"Finite original observation size");
   observed[k]=U.parseLosslessJSON(body).value;
 }
 auth(H.original_log,"Saved genuine original LOG",{bytes:1193336,computed_git_blob:"1f45682067d3fee558c024df356856d5d5b3e588",sha256:"914ff495403282c4eb8886ff964ae500eee8c12032876e0797d64f15c8cce412"});
 eq(pin(A.original_log_record),pin(H.original_log.record),"Exact closed original LOG reference");
 for(const[k,source]of [["terminal_jobs","terminal_jobs"],["artifacts","artifacts_metadata_original"]]){
   auth(H[source],"Root-held original "+k);
   need(A.originals[k].body===H[source].body,"Whole byte-identical original "+k);
   eq(pin(A.originals[k].record),pin(H[source].record),"Whole original record "+k);
 }
 for(const[k,marker]of [["primary_custody_marker",S.producer.custody_marker],["selector_marker",S.producer.selector_marker]]){
   const body=A.originals[k].body;
   const needle=marker+" "+body;
   need(H.original_log.body.split(needle).length-1===1,"One exact literal original LOG marker "+k);
 }
 need(A.originals.primary_custody_marker.body===R.original_markers.custody.raw,"Root custody marker original bytes unchanged");
 eq(pin(A.originals.primary_custody_marker.record),pin(R.original_markers.custody.record),"Root custody marker byte record");
 need(A.originals.selector_marker.body===R.optional_companion.selection_marker.raw,"Root selector marker original bytes unchanged");
 eq(pin(A.originals.selector_marker.record),pin(R.optional_companion.selection_marker.record),"Root selector marker byte record");
 const jobs=observed.terminal_jobs;
 need(jobs.total_count===1&&jobs.jobs.length===1,"One genuine terminal producer job");
 const job=jobs.jobs[0];
 need(job.id===E.job_id&&job.run_id===E.run_id&&job.run_attempt===1&&job.head_sha===E.source_commit&&job.status==="completed"&&job.conclusion==="success","Terminal job/source/attempt exact");
 need(job.workflow_name===S.producer.workflow_identity.name&&job.name===S.producer.workflow_identity.job_name&&job.head_branch===S.branch,"Literal original workflow/job/branch");
 const titles=["Upload whole primary with exact compact25 and current full93 custody","Select exact runtime companion after complete primary custody","Upload complete runtime-only companion"];
 const steps=titles.map(title=>{const a=job.steps.filter(x=>x.name===title);need(a.length===1&&a[0].status==="completed"&&a[0].conclusion==="success","Genuine successful "+title);return a[0];});
 need(steps[0].number<steps[1].number&&steps[1].number<steps[2].number,"Primary precedes selection and companion upload");
 need(steps[0].completed_at<=steps[1].started_at&&steps[1].completed_at<=steps[2].started_at,"Original upload chronology");
 const metadata=observed.artifacts;
 need(metadata.total_count===2&&metadata.artifacts.length===2&&new Set(metadata.artifacts.map(x=>x.id)).size===2,"Exactly two original metadata artifacts");
 for(const[k,prefix]of [["artifact","companion_artifact_name_prefix"],["primary_artifact","primary_artifact_name_prefix"]]){
   const expected=S.parent[k],rows=metadata.artifacts.filter(x=>x.id===expected.id);
   need(rows.length===1,"Exact artifact ID "+k);
   const r=rows[0];
   need(r.size_in_bytes===expected.bytes&&r.digest==="sha256:"+expected.sha256&&r.name===S.producer[prefix]+E.run_id+"-1"&&r.expired===false,"Exact artifact size/SHA/name "+k);
   need(r.workflow_run.id===E.run_id&&r.workflow_run.head_sha===E.source_commit&&r.workflow_run.head_branch===S.branch,"Artifact exact originating run "+k);
 }
 need(S.parent.artifact.id===17981385223&&S.parent.artifact.bytes===622667940&&S.parent.artifact.sha256==="6eed7fd0379bfab3565953467bc2acf56e48343e7c197b10c5deadecf47100a4","Literal companion metadata identity");
 need(S.parent.primary_artifact.id===17980569407&&S.parent.primary_artifact.bytes===10399673700&&S.parent.primary_artifact.sha256==="1dac065673ca1300ce74d382e6ee42a0ac1637fbdc87b17cbe90a057c2d9ba40","Separate primary metadata identity");
 const custody=observed.primary_custody_marker,selection=observed.selector_marker;
 need(custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.files===642&&custody.unverified_files===0&&custody.custody_errors===0&&custody.whole_current372_verified===true&&custody.retained_compact320_verified===true,"Genuine complete primary custody report");
 eq(custody.fallback_upload_paths,[],"No primary fallback files");
 eq(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Genuine producer intake counters preserved");
 eq(custody.binding_record,A.primary_binding_record,"Custody/authority primary binding record");
 need(selection.status==="SELECTED_COMPLETE_RUNTIME_COMPANION"&&selection.primary_artifact_id===A.primary_artifact.id&&selection.complete_artifact_regular_files===3&&selection.primary_retained===true,"Genuine complete three-file runtime selection");
 eq(selection.manifest_record,A.manifest_record,"Selector/authority manifest record");
 eq(selection.primary_binding_record,A.primary_binding_record,"Selector/authority primary binding record");
 eq(selection.compact_record,S.producer.compact_record,"Exact admitted compact320 record");
 need(selection.complete_uncompressed_bytes===selection.compact_record.bytes+A.primary_binding_record.bytes+A.manifest_record.bytes,"Three reported raw sizes sum exactly");
 need(selection.complete_uncompressed_bytes===622667490&&selection.complete_uncompressed_bytes<=S.limits.parent_expanded_bytes&&S.parent.artifact.bytes<=S.limits.parent_max_archive_bytes,"Observed runtime package within fixed bounds");
 need(selection.provider_requests===0&&selection.native_processes===0&&selection.native_acceptance===false,"Selector performs no native work and claims no proof credit");
 need(H.current_output_archive_body_requests===0&&H.current_output_archive_bodies_held===false,"Original host review did not acquire current output archives");
 need(R.optional_companion.manifest_body_held===false&&R.optional_companion.artifact_payload_acquired===false&&R.optional_companion.archive_payload_identity_authenticated===false&&R.optional_companion.exact_member_bijection_verified_from_archive===false&&R.primary_binding_body==="ARTIFACT_ONLY","Reported-only manifest/binding/ZIP qualification preserved");
 need(A.qualification.includes("unrequested and unheld")&&A.qualification.includes("selector/custody reports only"),"Authority explicitly preserves unheld-byte boundary");
 need(S.parent.archive_body_held===false&&S.parent.observed_selection===true,"Selection observed, payload not observed");
 const body=files.controller.after.body;
 const guard=body.indexOf("def validate_root_authority(");
 need(guard>=0&&body.includes('observed[name] = original_json(body, name)'),"Original full observation validation remains in unchanged controller");
 need(body.includes('"Current copy receipt exceeds its native bound"'),"Separate bounded copied-Foundation receipt remains required");
 need(B.base_commit===null&&B.root_host_review===null&&B.fresh_carrier_clearance===null,"Root current review and clearance still required before activation");
 return {schema:"p196-currentgaps-critical3-actual376-binding-independent-checks-v1",status:"PASS_NARROW_BINDING_SOURCE_ONLY",check_count:checks.length,checks,selected:expected,reviewed_author_input:{bytes:4172126,computed_git_blob:"2159c963d1b569b8873bcc0688f0a092d9c6b097",sha256:"da4eab1690ddeaa90023c4414794368115b05919180efe3b500688a323ce58f2"},inverse:input.full_inverse.record,scope:{changed_files:5,spans:21,unchanged_supplied_sources:18,native_modules:3,endpoints:6,arguments:27,stages:9,native_originals:67},parent_execution:E,companion:A.companion_artifact,manifest_body_held:false,primary_binding_body_held:false,archive_bodies_held:false,native_admission_claimed:false,future_execution_unbound:true,original_outer_source_authorship_disclosed:true,operations:{author505_reruns:0,old479_61_613_199_470_gates_rerun:0,actual_verifier_invocations:0,decoder_invocations:0,synthetic_fixture_invocations:0,original_LOG_requests:0,archive_requests:0,provider_requests:0,native_processes:0,ref_mutations:0}};
}
