"use strict";
module.exports=function check(input,H){
 const checks=[],failures=[],ck=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)failures.push({id});},J=id=>JSON.parse(input.refs[id].text),M=input.metadata,cfg=input.config,ct=J("runtime/CONTROL_REVIEW_CONTRACT.json"),act=J("runtime/binding/ACTUAL_GIT_LEAVES.json"),bound=J("runtime/binding/ACTUAL_SOURCE_BINDING.json"),readiness=J("author-final/READINESS.json"),ar=J("author-final/author_checks/AUTHOR_REPORT.json"),af=input.author_final_metadata;
 for(const [id,r]of Object.entries(input.refs)){const p=H(r.text);ck("final-body:"+id,["bytes","sha256","git_blob"].every(k=>r.pin[k]===p[k]));}
 ck("ancestry:source",M["actual-core-commit"].sha===cfg.core&&M["actual-core-commit"].tree.sha===cfg.core_tree&&M["actual-core-commit"].parents.length===1&&M["actual-core-commit"].parents[0].sha===cfg.data);
 ck("ancestry:binding",M["actual-binding-commit"].sha===cfg.binding&&M["actual-binding-commit"].parents.length===1&&M["actual-binding-commit"].parents[0].sha===cfg.core);
 ck("ancestry:author",M["final-commit-author"].parents.length===1&&M["final-commit-author"].parents[0].sha===cfg.binding);
 ck("ancestry:returned",M["final-commit-returned"].parents.length===1&&M["final-commit-returned"].parents[0].sha===M["final-commit-author"].sha);
 ck("ancestry:final",af.sha===input.author_final&&af.tree.sha==="7930077772014720d79cb2263716f6bb4bcd1159"&&af.parents.length===1&&af.parents[0].sha===M["final-commit-returned"].sha);
 let expected=cfg.core_tree;for(let i=0;i<act.root_path_chain.length;i++){const e=act.root_path_chain[i],tree=M["actual-core-root-path-"+i],n=tree.tree.find(x=>x.path===e.path);ck("source-root-path:"+i,tree.sha===expected&&tree.truncated===false&&!!n&&n.mode==="040000"&&n.type==="tree"&&n.sha===e.sha);expected=e.sha;}
 ck("source:actual-preparation-tree",expected===input.core_tree.sha&&expected===ct.actual_preparation_tree);
 const pathParts=["research","checkpoints","actual196-next-two-return-frontier-union138-native-preparation"],trees=["final-root-tree","final-research-tree","final-checkpoints-tree"];expected=af.tree.sha;
 for(let i=0;i<3;i++){const t=M[trees[i]],n=t.tree.find(x=>x.path===pathParts[i]);ck("author-final-root-path:"+i,t.sha===expected&&t.truncated===false&&!!n&&n.type==="tree"&&n.mode==="040000");expected=n.sha;}
 const ft=M["final-preparation-tree"],map=new Map(ft.tree.map(x=>[x.path,x]));ck("author-final:actual-preparation",ft.sha===expected&&ft.truncated===false);
 const blobs=input.core_tree.tree.filter(x=>x.type==="blob"),changed=blobs.filter(x=>map.get(x.path)?.sha!==x.sha);
 ck("author-final:only-two-documentary-changes",blobs.length===946&&changed.length===2&&changed.every(x=>["CONTROL_REVIEW_CONTRACT.json","READINESS.json"].includes(x.path)));
 ck("author-final:bound-contract-body",map.get("CONTROL_REVIEW_CONTRACT.json").sha===H(input.refs["runtime/CONTROL_REVIEW_CONTRACT.json"].text).git_blob);
 ck("author-final:readiness-body",map.get("READINESS.json").sha===H(input.refs["author-final/READINESS.json"].text).git_blob);
 for(const [role,p]of Object.entries(ct.roles)){const n=map.get(p.path.slice(cfg.runtime_prefix.length+1));ck("author-final:role:"+role,!!n&&n.type==="blob"&&n.mode==="100644"&&n.size===p.bytes&&n.sha===p.git_blob);}
 ck("author-final:readiness-current-identity",readiness.current_source_commit===cfg.core&&readiness.current_source_tree===cfg.core_tree&&readiness.current_source_identity_binding_pending===false&&readiness.current_independent_controls_pending===true&&readiness.native_acceptance===false&&readiness.scope.modules===2&&readiness.scope.endpoints===3&&readiness.scope.stages===6&&readiness.scope.accepted_import_only_providers===138);
 ck("author-final:attribution-only",ar.source_commit===cfg.core&&ar.binding_commit===cfg.binding&&ar.author==="Serotine134 /root/verification_access"&&ar.native_acceptance===false&&ar.operational_approval===false&&ar.checks_passed===2168&&ar.checks_failed===0);
 ck("author-final:receipt-pin",input.refs["author-final/author_checks/PUBLICATION_READBACK.json"].pin.git_blob==="92ed72b4e6e4714dbb443ba41c833d605af3a842");
 return {schema:"p196-native117-next2-current-final-binding-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:failures.length,failures,checks,author_suite_executed:false,candidate_mutations:0};
};