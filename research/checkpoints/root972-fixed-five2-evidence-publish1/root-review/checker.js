return function check(I,H){
 const rows=[],ck=(name,value)=>rows.push({name,passed:!!value});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const O=I.original,F=I.frozen,P=JSON.parse(F.plan.body),D=JSON.parse(O.plan.body),M=I.outcome;
 const inv=JSON.parse(F.plan.body);inv.status=D.status;inv.execution_authorized=D.execution_authorized;
 ck("exact two-field plan inverse",JSON.stringify(inv,null,2)+"\n"===O.plan.body);
 ck("selected status",P.status==="ROOT_SELECTED_ORIGINAL_FIXED_FIVE_EVIDENCE"&&P.execution_authorized===true);
 for(const[k,v]of Object.entries(O))ck("whole disabled "+k,eq(H.pin(v.body),v.pin));
 for(const[k,v]of Object.entries(F))if(k!=="edits")ck("whole frozen "+k,eq(H.pin(v.body),v.pin));
 let ci=F.controller.body;for(const e of [...F.edits.controller].reverse())ci=ci.replace(e.after,e.before);ck("controller exact inverse",ci===O.controller.body&&F.edits.controller.length===1);
 let wi=F.workflow.body;for(const e of [...F.edits.workflow].reverse())wi=wi.replace(e.after,e.before);ck("workflow exact inverse",wi===O.workflow.body&&F.edits.workflow.length===2);
 function blocks(s){const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_0-9]+).*$/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,ms[i+1]?.index??s.length)]));}
 const ob=blocks(O.controller.body),fb=blocks(F.controller.body);ck("29operational blocks",Object.keys(ob).length===29&&eq(Object.keys(ob),Object.keys(fb)));for(const[k,v]of Object.entries(ob))ck("literal block:"+k,v===fb[k]);
 ck("original artifact exact",P.original_artifact.run===M.run&&P.original_artifact.job===M.job&&P.original_artifact.head===M.head&&P.original_artifact.artifact===M.artifact.id&&P.original_artifact.archive_bytes===M.artifact.size_in_bytes&&"sha256:"+P.original_artifact.archive_sha256===M.artifact.digest);
 ck("source order literal",eq(P.fixed_sources.map(x=>x.source.git_blob),M.completion.source_order));
 ck("accepted set literal",eq(P.expected_qualified_sources,M.completion.accepted));
 ck("17native0provider",P.expected_native_processes===17&&P.expected_provider_executions===0&&M.completion.native_processes===17&&M.completion.provider_builds===0&&M.completion.provider_replays===0);
 for(const row of P.source_expectations){const c=M.per_source.find(x=>x.source===row.source);ck("source outcome:"+row.source,c&&row.recorded_state===(c.accepted?"ACCEPTED_FOUR_GATES":"FAILED_CONSUMED"));ck("whole report pin:"+row.source,eq(row.expected_report,c.result));ck("consumption:"+row.source,eq(row.expected_consumption,c.source_consumption));const d=M.diagnostics.find(x=>x.path.endsWith("/"+row.source+"/COMPLETION.json"));ck("completion:"+row.source,eq(row.expected_completion,d.original_member));}
 for(const k of ["write_policy","limits","io_policy","permissions","native_controls","native_evidence_profile","fixed_sources","source_expectations","observed_member_pins"])ck("literal scope:"+k,eq(P[k],D[k]));
 ck("one archive zero log/native/test",P.io_policy.original_artifact_download_requests===1&&P.io_policy.job_log_requests===0&&P.io_policy.compiler_calls===0&&P.io_policy.provider_calls===0&&P.io_policy.test_calls===0);
 ck("fixed bounded writes",P.write_policy.maximum_post_attempts_including_manifest===99&&P.write_policy.other_git_writes===0&&P.write_policy.endpoint==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs");
 ck("author479 literal",I.author.passed===479&&I.author.failed===0&&JSON.stringify(I.author,null,2)+"\n"===I.author_actual);
 ck("six prefixes explicit",M.diagnostics.filter(x=>!x.complete).length===6&&M.diagnostics.filter(x=>!x.complete).every(x=>x.diagnostic_payload.bytes===8192&&x.original_member.bytes>8192));
 ck("failed source not promoted",P.source_expectations.find(x=>x.source==="a060844dafb2edd2fb85ed079c0d6a38896c7f85").recorded_state==="FAILED_CONSUMED");
 return {schema:"P196_QUEUE2_PUBLISHER_ROOT_REVIEW_RESULT_V1",checks:rows,passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,native_actions:0,archive_requests:0,original_job_log_requests:0};
};
