return function(I,H){
 const S=I.sources,J=k=>JSON.parse(S[k].body),out=[],canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),ck=(name,v)=>out.push({name,pass:!!v});
 const blocks=s=>{const a=[...s.matchAll(/^(?:class|def) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length)]));};
 for(const[k,v]of Object.entries(S))ck("input "+k,eq(H.pin(v.body),v.pin));
 const D=J("delta"),P=J("plan"),C=S.controller.body,O=S.donorController.body,A=blocks(C),B=blocks(O);
 let f=O;for(const e of D.controller_replacements){ck("unique forward replacement "+e.name,f.split(e.before).length===2);f=f.replace(e.before,e.after);}ck("complete controller forward exact",f===C);
 for(const e of D.controller_replacements.slice().reverse()){ck("unique inverse replacement "+e.name,f.split(e.after).length===2);f=f.replace(e.after,e.before);}ck("complete controller inverse exact",f===O);
 ck("17 literal reused functions",D.literal_reused_functions.length===17);for(const r of D.literal_reused_functions)ck("literal "+r.name,A[r.name]===B[r.name]&&eq(H.pin(A[r.name]),r.pin));
 const W=P.write_policy;ck("only immutable blob endpoint",W.method==="POST"&&W.endpoint==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"&&W.other_git_writes===0);
 ck("bounded attempts no retry",W.maximum_original_roles===14&&W.maximum_post_attempts_including_manifest===15&&W.automatic_retry===false&&W.whole_git_blob_readback_after_each_post);
 ck("explicit original archive",P.original.artifact===18337884844&&P.original.run===52987152792&&P.original.job===164060378324&&P.original.head==="bfc53e0aa2189b40d08760d87c9e4474738e9ee2"&&P.original.archive_bytes===3438283&&P.original.archive_sha256==="1be42c02a0d4d8b915a316bb531f46fe8344446719b835e5109005f6c014dc2c");
 ck("14 fixed expected pins",P.selections.length===14&&P.selections.every(x=>x.expected&&/^[0-9a-f]{40}$/.test(x.expected.git_blob))&&new Set(P.selections.map(x=>x.unique_component_suffix)).size===14);
 ck("12 unique originals13 writes",new Set(P.selections.map(x=>x.expected.git_blob)).size===12);
 const by=Object.fromEntries(P.selections.map(x=>[x.role,x.expected]));
 ck("full report exact Root original",eq(by.report,J("originalOutcome").report));ck("object exact Root original",eq(by.accepted_object,{bytes:1070064,git_blob:"d2b905c3d4b2f981a4d7045e2998d37e15f4390d",sha256:"70fc7ede4c66b314373eda1fc05dac74b7f5f4d8ede7b653e5b51350fab25de3"})&&eq(by.accepted_object,by.work_object));
 ck("ready exact consumption",eq(by.ready,J("originalConsumption").ready));
 ck("entry completion exact",eq(by.source_consumption,S.originalConsumption.pin)&&eq(by.completion,S.originalCompletion.pin));
 for(const key of ["config","adapter","guard"])ck("actual "+key+" exact",eq(P.original["expected_"+key],S["original"+key[0].toUpperCase()+key.slice(1)].pin));
 for(const row of P.selections){const evidence=Object.values(S).find(v=>v.pin.git_blob===row.expected.git_blob);if(evidence)ck("whole selected original "+row.role,eq(H.pin(evidence.body),row.expected));}
 ck("one archive no execution",P.io_policy.original_artifact_download_requests===1&&P.io_policy.wrapper_artifact_download_requests===0&&P.io_policy.job_log_requests===0&&P.io_policy.compiler_calls===0&&P.io_policy.provider_calls===0&&P.io_policy.runtime_calls===0&&P.io_policy.test_calls===0&&P.io_policy.target_calls===0);
 ck("verify before first writes",A.main.indexOf("verified_original(original_raw,plan)")<A.main.indexOf("PREWRITE_AUTHORIZED=True")&&A.main.indexOf("PREWRITE_AUTHORIZED=True")<A.main.indexOf("publish_one(index)"));
 ck("post implementation literal",A.publish_one===B.publish_one);ck("archive validation literal",A.validate_members===B.validate_members&&A.download===B.download);
 for(const token of ['completion["actual_stages"]==completion["started_stages"]==4','report["final_input_integrity_errors"]==report["local_final_integrity_errors"]==[]','raw("accepted_object")==raw("work_object")','row["returncode"]==0','provider_compilation_or_replay','original_test_count','[4,8,4]'])ck("new original link "+token,A.choose_and_bind.includes(token));
 for(const token of ['peer["script"]==source','peer["workflow"]==workflow_pin','peer["plan"]==PLAN_PIN','peer["write_policy"]==WRITE_POLICY','len(diff["files"])==1','diff["files"][0]["status"]=="added"','GITHUB_RUN_NUMBER'])ck("exact guard "+token,A.guard.includes(token));
 ck("no native interpreter subprocess",!/^import (subprocess|runpy|ctypes|multiprocessing)/m.test(C)&&!C.includes("os.system(")&&!C.includes("subprocess."));
 ck("fixed read and write permissions",eq(P.permissions,{contents:"write",actions:"read"}));
 return{schema:"P196_ROOT972_6F47_BLOB_PUBLISHER_DISTINCT_REVIEW_CHECK_V1",checks:out.length,failed:out.filter(x=>!x.pass).length,comparisons:out};
};