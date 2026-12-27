function adoptProviderPeer(map,mapText,reportText,bindingText,authorText,index,H){
 const checks=[], ck=(name,pass)=>{checks.push({name,pass:!!pass});}, id=s=>({bytes:H.bytesOf(s).length,sha256:H.sha256(s),git_blob:H.gitBlob(s)}), same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const f=map.files,b=JSON.parse(bindingText),r=JSON.parse(reportText);
 ck("complete_map_identity",same(id(mapText),index.complete_map));
 ck("complete_report_identity",same(id(reportText),index.report)&&f["review.json"]===reportText);
 ck("complete_binding_identity",same(id(bindingText),index.binding)&&f["BYTE_BINDING.json"]===bindingText);
 ck("binding_covers_every_other_full_member",b.files.length===Object.keys(f).length-1&&new Set(b.files.map(x=>x.path)).size===b.files.length);
 for(const x of b.files)ck("member:"+x.path,typeof f[x.path]==="string"&&same(id(f[x.path]),x));
 ck("complete_author_is_literal",f["subject/COMPLETE_AUTHOR_MAP.json"]===authorText&&same(id(authorText),b.author_map));
 const a=JSON.parse(authorText).files;
 for(const path of ["copy_original640_selected333.py","copy640_spec.json","consumer_contract.json"])ck("subject_is_literal:"+path,f["subject/"+path]===a[path]);
 ck("full_report_pass",r.status==="PASS_COMPLETE_STATIC_PROVIDER_REVIEW_NOT_EXECUTED"&&r.validation.checks===7266&&r.validation.failed===0);
 ck("all_function_findings",r.function_findings.length===12&&r.function_findings.every(x=>x.status==="PASS_STATIC_SOURCE_REVIEW_NOT_EXECUTED"));
 ck("all_full_findings",r.findings.length===23&&r.findings.every(x=>x.result==="PASS"));
 ck("current_authority",r.authority.accepted_count===667&&r.authority.publication==="44556d6e47bb19d09c5fc9342bb044609b1ead0c");
 ck("exact_scope",r.scope.accepted_pairs===333&&r.scope.proof_bodies===666&&r.scope.proof_bytes===251339271&&r.scope.runtime_bytes===560416578&&r.scope.total_bodies===667&&r.scope.total_bytes===811755849&&r.scope.remaining_target_interfaces===26);
 ck("no_subject_execution",Object.values(r.execution).every(v=>v===0));
 ck("no_source_corrections",r.source_corrections.length===0&&r.custody.source_and_spec_unchanged);
 ck("prior_peers_adopted_not_reexecuted",r.validation.prior5021_9920_not_recounted===true&&r.validation.author2386_not_recounted===true);
 return {schema:"p196-root-provider333-cap7266-adoption/v1",status:checks.every(x=>x.pass)?"PASS_COMPLETE_PEER_ADOPTION_NO_EXECUTION":"FAIL",peer_map:id(mapText),peer_report:id(reportText),peer_binding:id(bindingText),author_map:id(authorText),checks,adopted_peer_checks:7266,author_or_peer_validators_reexecuted:false,full_report_read:true,provider_or_native_execution:0};
}
