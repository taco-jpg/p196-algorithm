
function reviewRoutingBinding(C,F,P,A,H){
 const checks=[],ck=(n,p)=>checks.push({name:n,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),J=n=>JSON.parse(F[n]),core=A.core;
 ck("actual qualified final metadata",A.final.sha==="e3401adc5c68ec87a8c6c1976fbd241e82947b60"&&A.final.tree.sha==="9f50e653490d64785472c728537074e010dd3a63"&&eq(A.final.parents.map(x=>x.sha),[core]));
 ck("exact16 documentary changes",A.delta.length===16&&A.delta.filter(x=>x.status==="added").length===10&&A.delta.filter(x=>x.status==="modified").length===6);
 ck("all surrounding tree siblings unchanged",A.outside_prefix.length===3&&A.outside_prefix.every(x=>x.all_other_siblings_byte_identity===true));
 for(const e of A.delta)ck("complete actual final document "+e.path,H(F[e.path]).git_blob===e.sha&&H(F[e.path]).bytes===e.size&&/\.(json|js|mjs)$/.test(e.path));
 ck("all13 prepared documents retained",Object.keys(P).length===13);
 for(const[n,t]of Object.entries(P)){const path=n==="PUBLICATION_READBACK.json"?"routing_revision/prepared_binding_PUBLICATION_READBACK.json":n;ck("unchanged prepared binding bytes "+n,F[path]===t);}
 const contract=J("CONTROL_REVIEW_CONTRACT.json"),old=JSON.parse(C["CONTROL_REVIEW_CONTRACT.json"]);
 ck("bound contract points to actual source core",contract.reviewed_commit===core&&contract.source_identity_binding_pending===false);
 ck("contract changes only identity fields",eq({...contract,reviewed_commit:old.reviewed_commit,source_identity_binding_pending:old.source_identity_binding_pending},old));
 ck("all17 current role pins unchanged by binding",Object.keys(contract.roles).length===17&&eq(contract.roles,old.roles));
 const pub=J("SOURCE_PUBLICATION.json");
 ck("actual publication identifies core tree and parent",pub.actual_core===core&&pub.actual_tree===A.core_tree&&eq(pub.actual_parents,[A.base])&&!pub.source_identity_binding_pending);
 const fn=J("FUNCTION_BINDINGS.json"),oldfn=JSON.parse(C["FUNCTION_BINDINGS.json"]);
 ck("function binding only actual identity changes",fn.current_source_origin===core&&!fn.source_identity_binding_pending&&eq({...fn,current_source_origin:oldfn.current_source_origin,source_identity_binding_pending:oldfn.source_identity_binding_pending},oldfn));
 const ready=J("READINESS.json"),scope=J("scope.json");
 ck("readiness binds actual core but does not approve execution",ready.source_commit===core&&ready.activation_base===null&&ready.root_control_review===null&&ready.independent_control_review===null&&!ready.activation_authorized);
 ck("scope byte-identical and inactive",F["scope.json"]===C["scope.json"]&&scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 for(const n of Object.keys(C).filter(n=>!A.delta.some(e=>e.path===n)))ck("every other core text unchanged "+n,F[n]===C[n]);
 const input=J("routing_revision/BINDING_INPUTS.json"),receipt=J("CORE_READBACK_RECEIPT.json");
 ck("complete binding inputs name actual source",input.metadata.sha===core&&input.metadata.tree.sha===A.core_tree&&eq(input.metadata.parents.map(p=>p.sha),[A.base]));
 ck("all113 author core readback pins checked independently",input.read_records.length===113&&input.read_records.every(r=>r.commit===core&&r.path===A.prefix+"/"+r.relative_path&&samePin(H(C[r.relative_path]),r)));
 ck("author receipt preserves actual readback and delta",receipt.actual_core===core&&receipt.current_file_versions===113&&receipt.whole_current_file_readback_complete&&receipt.exact_delta.length===23);
 const frames=J("routing_revision/BINDING_DELTA.json").frames;ck("six complete documentary frames",frames.length===6);
 for(const f of frames){const n=f.path.slice(A.prefix.length+1);ck("whole documentary forward and reverse "+n,f.before===C[n]&&f.after===P[n]&&samePin(f.before_pin,H(f.before))&&samePin(f.after_pin,H(f.after)));}
 const qualification=J("routing_revision/ROUTING_BINDING_PUBLICATION_QUALIFICATION.json"),top=J("PUBLICATION_READBACK.json");
 ck("no invented standalone binding commit",qualification.standalone_binding_commit===null&&top.standalone_binding_commit===null&&qualification.actual_source_core===core);
 ck("two source-final historical failed attempts preserved",qualification.failed_binding_attempts.length===2&&qualification.failed_binding_attempts.every(x=>x.result==="404_NOT_FOUND_NO_SHA"&&x.request.tree_sha==="a1cc59d2275247c03c113a7d8e04873d2f0cc862"&&x.request.parent_sha===core));
 ck("own exact404 raw result preserved separately",A.own_binding_failure.raw.isError===true&&A.own_binding_failure.raw.structuredContent.error_data.status==="404"&&A.own_binding_failure.request.tree_sha==="a1cc59d2275247c03c113a7d8e04873d2f0cc862");
 ck("separate Root concurrent404 remains qualified",A.additional_root_failure.result==="404_NO_SHA"&&A.additional_root_failure.evidence_kind==="explicit Root handoff after author final"&&A.additional_root_failure.retry_performed===false);
 ck("current binding reproducer changes only archived receipt route",F["routing_revision/reproduce_received_binding.mjs"].replace('read(n==="PUBLICATION_READBACK.json"?"prepared_binding_PUBLICATION_READBACK.json":"../"+n)','read("../"+n)')===F["routing_revision/reproduce_binding.mjs"]);
 ck("whole returned binding runner52/0 exact",A.binding_reproduction.checks_passed===52&&A.binding_reproduction.checks_failed===0&&eq(A.binding_reproduction,J("routing_revision/BINDING_CHECKS.json")));
 const root=JSON.parse(A.root_report.body),rg=A.root_report.metadata;
 ck("actual current Root report ancestor",rg.sha==="21aaf83c4c144449890e590c04423d776817c0dc"&&eq(rg.parents.map(p=>p.sha),[A.final.sha]));
 ck("current Root81 actual source contract",root.schema===contract.required_report_schema&&root.status===contract.required_status&&root.reviewed_commit===core&&root.checks_passed===81&&root.checks_failed===0);
 ck("whole current Root report pin",samePin(H(A.root_report.body),A.root_report.pin));
 for(const[role,pin]of Object.entries(contract.roles))ck("current Root exact runtime role "+role,root[role].path===pin.path&&samePin(root[role],pin));
 ck("distinct current reviewer role",root.reviewer!==A.reviewer&&typeof A.reviewer==="string"&&A.reviewer.length>0);
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-nine-routing-independent-binding-checks-v1",status:failed.length?"BLOCKED":"CURRENT_DOCUMENTARY_BINDING_PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,actual_source:core,actual_author_final:A.final.sha,standalone_binding_commit:null,source_changes:0,current_root_checks_separate:81,current_author_binding_checks_separate:52,native_executed:false};
}
