function checkNative49PublisherComponent(I,H){
 const checks=[],eq=(n,a,b)=>checks.push({name:n,pass:H.equal(a,b)}),ok=(n,v)=>checks.push({name:n,pass:!!v});
 for(const[k,w]of Object.entries(I))eq("whole "+k,H.textPin(w.raw),w.pin);
 const V=JSON.parse(I.inverse.raw),C=JSON.parse(I.component.raw),old=I.old.raw,now=I.current.raw;
 eq("inverse predecessor",V.before,I.old.pin);eq("inverse successor",V.after,I.current.pin);
 const regions=[...old.matchAll(/native48|Native48|NATIVE48/g)].map(m=>({
  start_utf16:m.index,end_utf16:m.index+m[0].length,before:m[0],after:m[0].replace("48","49")}));
 eq("all and only namespace occurrences",V.regions,regions);eq("exact namespace count",regions.length,46);
 let forward=old;
 for(let i=regions.length-1;i>=0;i--){const r=regions[i];
  eq("forward slice "+i,forward.slice(r.start_utf16,r.end_utf16),r.before);
  forward=forward.slice(0,r.start_utf16)+r.after+forward.slice(r.end_utf16);}
 eq("complete forward",forward,now);
 let reverse=now;
 for(let i=regions.length-1;i>=0;i--){const r=regions[i];
  eq("reverse slice "+i,reverse.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);
  reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);}
 eq("complete reverse",reverse,old);
 eq("complete normalized body",now.replace(/native49|Native49|NATIVE49/g,m=>m.replace("49","48")),old);
 eq("whole byte count unchanged",I.current.pin.bytes,I.old.pin.bytes);
 eq("component current publisher",C.publisher,I.current.pin);eq("component prior publisher",C.prior_publisher,I.old.pin);
 eq("component inverse",C.publisher_inverse,I.inverse.pin);
 eq("current entry name",C.entry,"activateFinite196Native49()");
 eq("no complete controller binding",[C.current_controller,C.current_manifest,C.current_workflow],[null,null,null]);
 eq("full review remains pending",C.complete_current49_control_review_pending,true);
 eq("author entries",C.actual_entries,0);
 eq("inverse author execution",[V.actual_publisher_invocations_by_author,V.refs_changed_by_author],[0,0]);
 eq("required full peer token",C.required_peer_status,"CLOSED_COMPACT_FINITE196_NATIVE49_CONTROL");
 eq("required Root release",C.required_release_status,"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH");
 for(const[n,s]of Object.entries({
  stage_status:'load("finite196_native49_stage_verification")?.status!=="ALL_PATHS_MATCH"',
  no_duplicate_activation:'load("finite196_native49_activation_successful")',
  actual_parent:'"?ref="+head',
  absent_activation:'d.some(x=>x.name==="ACTIVATE.json")',
  flat_release:'release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"',
  peer_subject:'peer.status!=="CLOSED_COMPACT_FINITE196_NATIVE49_CONTROL"||!peer.subject',
  peer_findings:'!Array.isArray(peer.findings)||peer.findings.length!==0',
  complete_reads:'reads.map(r=>{if(r.status!=="fulfilled")throw r.reason',
  no_retry:'automatic_retry_allowed:false',
  zero_prior_compiler:'prior_provider_compiler_invocations_authorized:0',
  compare_swap:'expected_sha:head',
  no_force:'force:false'
 }))ok("literal guard "+n,now.includes(s));
 ok("checks before first write",now.indexOf("const checks=reads.map")<now.indexOf('await IO.put("finite196_native49_activation"'));
 ok("publication before ref update",now.indexOf("github_create_commit")<now.indexOf("github_update_ref"));
 ok("return-only original confirmation",now.includes('return{status:"prior_publication_confirmed",commit:head};'));
 eq("existing bootstrap cap",C.existing_bootstrap_response_cap,3*1024*1024);
 eq("unchanged response base64 budget",C.base64_decoded_upper_bound_without_JSON_overhead,3*1024*1024*3/4);
 eq("metadata limits preserved",C.source_type_runtime_limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 return{schema:"P196_NATIVE49_PUBLISHER_COMPONENT_DISTINCT_CHECKS_V1",
  status:"STATIC_NAMESPACE_AND_GUARD_CHECKS_ONLY",subject:{publisher:I.current.pin,prior_publisher:I.old.pin,inverse:I.inverse.pin,component:I.component.pin},
  comparisons:checks.length,checks,findings:checks.filter(c=>!c.pass),
  full_control_review_pending:true,publisher_invocations:0,endpoint_invocations:0,ref_mutations:0};
}
