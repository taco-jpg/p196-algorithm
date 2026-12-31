return function(I,H){
 const S=I.sources,J=k=>JSON.parse(S[k].body),out=[],canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),ck=(name,v)=>out.push({name,pass:!!v});
 const blocks=s=>{const a=[...s.matchAll(/^(?:class|def) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length)]));};
 for(const[k,v]of Object.entries(S))ck("input "+k,eq(H.pin(v.body),v.pin));
 const D=J("delta"),P=J("plan"),C=S.controller.body,O=S.donorController.body,A=blocks(C),B=blocks(O);
 let f=O;for(const e of D.controller_replacements){ck("unique forward replacement "+e.name,f.split(e.before).length===2);f=f.replace(e.before,e.after);}ck("complete controller forward exact",f===C);
 for(const e of D.controller_replacements.slice().reverse()){ck("unique inverse replacement "+e.name,f.split(e.after).length===2);f=f.replace(e.after,e.before);}ck("complete controller inverse exact",f===O);
 ck("18 literal reused functions",D.literal_reused_functions.length===18);for(const r of D.literal_reused_functions)ck("literal "+r.name,A[r.name]===B[r.name]&&eq(H.pin(A[r.name]),r.pin));
 const W=P.write_policy;ck("only immutable blob endpoint",W.method==="POST"&&W.endpoint==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"&&W.other_git_writes===0);
 ck("bounded attempts no retry",W.maximum_original_roles===14&&W.maximum_post_attempts_including_manifest===15&&W.automatic_retry===false&&W.whole_git_blob_readback_after_each_post);
 ck("explicit original archive",P.original.artifact===18340990116&&P.original.run===52990395298&&P.original.job===164071227975&&P.original.head==="141d9f65b6d203d265f2627d65ea6b8590e5f5b1"&&P.original.archive_bytes===3189859&&P.original.archive_sha256==="9d4eec30ab3cbefc6ce33a721b199ec796b7107252ca6cda0bb84bbe70549112");
 ck("14 fixed expected pins",P.selections.length===14&&P.selections.every(x=>x.expected&&/^[0-9a-f]{40}$/.test(x.expected.git_blob))&&new Set(P.selections.map(x=>x.unique_component_suffix)).size===14);
 ck("12 unique originals13 writes",new Set(P.selections.map(x=>x.expected.git_blob)).size===12);
 const by=Object.fromEntries(P.selections.map(x=>[x.role,x.expected]));
 ck("full report exact Root original",eq(by.report,J("originalOutcome").report));ck("object exact Root original",eq(by.accepted_object,{bytes:674856,git_blob:"32745bd79a1ea3aa5ec4c6791ac684232823aa68",sha256:"1b275f505890f68cab5ee30e3aa34bf7447422f0b8b604c3b154ceb9e0c74273"})&&eq(by.accepted_object,by.work_object));
 ck("ready exact consumption",eq(by.ready,J("originalConsumption").ready));
 ck("entry completion exact",eq(by.source_consumption,S.originalConsumption.pin)&&eq(by.completion,S.originalCompletion.pin));
 for(const key of ["config","adapter","guard"])ck("actual "+key+" exact",eq(P.original["expected_"+key],S["original"+key[0].toUpperCase()+key.slice(1)].pin));
 for(const row of P.selections){const evidence=Object.values(S).find(v=>v.pin.git_blob===row.expected.git_blob);if(evidence)ck("whole selected original "+row.role,eq(H.pin(evidence.body),row.expected));}
 ck("one archive no execution",P.io_policy.original_artifact_download_requests===1&&P.io_policy.wrapper_artifact_download_requests===0&&P.io_policy.job_log_requests===0&&P.io_policy.compiler_calls===0&&P.io_policy.provider_calls===0&&P.io_policy.runtime_calls===0&&P.io_policy.test_calls===0&&P.io_policy.target_calls===0);
 ck("verify before first writes",A.main.indexOf("verified_original(original_raw,plan)")<A.main.indexOf("PREWRITE_AUTHORIZED=True")&&A.main.indexOf("PREWRITE_AUTHORIZED=True")<A.main.indexOf("publish_one(index)"));
 ck("post implementation literal",A.publish_one===B.publish_one);ck("archive validation literal",A.validate_members===B.validate_members&&A.download===B.download);
 for(const token of ['completion["actual_stages"]==completion["started_stages"]==4','report["final_input_integrity_errors"]==report["local_final_integrity_errors"]==[]','raw("accepted_object")==raw("work_object")','row["returncode"]==0','provider_compilation_or_replay','original_test_count','[7,14,7]'])ck("new original link "+token,A.choose_and_bind.includes(token));
 for(const token of ['peer["script"]==source','peer["workflow"]==workflow_pin','peer["plan"]==PLAN_PIN','peer["write_policy"]==WRITE_POLICY','len(diff["files"])==1','diff["files"][0]["status"]=="added"','GITHUB_RUN_NUMBER'])ck("exact guard "+token,A.guard.includes(token));
 ck("no native interpreter subprocess",!/^import (subprocess|runpy|ctypes|multiprocessing)/m.test(C)&&!C.includes("os.system(")&&!C.includes("subprocess."));
 ck("fixed read and write permissions",eq(P.permissions,{contents:"write",actions:"read"}));

 let normalized=A.choose_and_bind.replaceAll("6f47e9","24c2d9");
 ck("only original mathematical tuple changes in binder",
   B.choose_and_bind.replaceAll("6f47e9","24c2d9").replaceAll("BSavedSevenPathEighthObstructions","EighthBoundaryLift").replaceAll("[4,8,4]","[7,14,7]").replaceAll('target["literal_declarations"]==4','target["literal_declarations"]==7')===A.choose_and_bind);
 ck("archive parser remained literal",A.verified_original===B.verified_original);
 return{schema:"P196_ROOT972_24C2_BLOB_PUBLISHER_DISTINCT_REVIEW_CHECK_V1",checks:out.length,failed:out.filter(x=>!x.pass).length,comparisons:out};
};