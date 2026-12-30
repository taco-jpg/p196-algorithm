function bindNative244CurrentControl(){
 const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()");
 const cf=load("root244_controller_files"),ad=load("root244_control_author_descriptor"),pd=load("root244_control_peer_descriptor"),pm=load("root244_control_peer_main"),pf=load("root244_control_peer_carrier").files,idx=load("root244_control_peer_index"),cache=load("root797_whole_text_by_git");
 const checks=[],whole={},check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},same=(a,b)=>H.canon(a)===H.canon(b),bound=(body,p)=>{const q=H.fingerprint(body);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob_sha1===p.git_blob_sha1;};
 for(const r of idx.members){const p=r.binding||r.pin||r,s=cache[p.git_blob_sha1];check("complete immutable peer origin: "+r.path,typeof s==="string"&&bound(s,p));whole[r.path]=s;}
 check("exact78 bounded origin count",idx.members.length===78&&Object.keys(whole).length===78);
 check("genuine peer alias is entire main",pf["CURRENT_CONTROL_REVIEW.json"]===load("root244_control_peer_main_raw")&&bound(pf["CURRENT_CONTROL_REVIEW.json"],pd.main));
 for(const key of ["runner","workflow","inputs","activation_template","source","full_audit","genuine_source_peer"]){const pk=({runner:"current_runner",workflow:"current_workflow",inputs:"current_inputs",activation_template:"current_template",source:"current_source",full_audit:"current_full_audit",genuine_source_peer:"genuine_source_peer"})[key];check("current author and genuine peer pin: "+key,same(ad[key],pd[pk])&&same(ad[key],pm[pk]));}
 for(const [path,key]of [["HOSTED_RUNNER.py","current_runner"],["HOSTED_WORKFLOW.yml.txt","current_workflow"],["INPUT_BINDINGS.json","current_inputs"],["ACTIVATION.TEMPLATE.json","current_template"],["source/OneEightLow111FourBaseTwoLowerOne.lean.txt","current_source"],["source/OneEightLow111FourBaseTwoLowerOneAudit.lean.txt","current_full_audit"],["source_peer/CURRENT_SOURCE_REVIEW.json","genuine_source_peer"]])check("exact selected current body: "+path,bound(cf[path],pm[key]));
 const a=JSON.parse(pf["INDEPENDENT_EXECUTABLE_AND_DONOR_COMPARISONS.json"]),b=JSON.parse(pf["INDEPENDENT_METADATA_AND_CUSTODY_COMPARISONS.json"]),assess=JSON.parse(pf["CONTROL_ASSESSMENTS.json"]);
 check("genuine452 current comparison records",a.rows.length===172&&b.rows.length===280&&a.passed===172&&b.passed===280&&a.failed===0&&b.failed===0&&[...a.rows,...b.rows].every(x=>x.pass===true));
 check("sixteen genuine assessments",assess.rows.length===16&&assess.rows.every(x=>x.decision==="PASS")&&assess.unresolved_blockers.length===0);
 check("current candidate authored by distinct Cap",pm.current_control_author==="/root/cap_continuation"&&pm.reviewer==="/root/audit_existing"&&pm.candidate_corrections_requested===0);
 check("native pending exact full17 target",same(pm.scope.full_literal_arities,[17,17])&&same(pm.scope.public_arities,[17,17])&&pm.scope.target==="OneEightLow111FourBaseTwoLowerOne"&&pm.scope.target_count===1);
 check("actual repaired242 publication",pm.actual242_supplier.publication===load("root242r1_accepted_publication_published").commit&&pm.actual242_supplier.admission.git_blob_sha1==="aa8844dd7d8aab885697078bc2a7f87892b9eb10");
 check("exact actual242 donor files",bound(cf["reference/actual242repair01/ROOT_COMPONENT_ADMISSION.json"],pm.actual242_supplier.admission)&&bound(cf["reference/actual242repair01/OBJECT_TRANSPORT.json"],pm.actual242_supplier.transport)&&bound(cf["reference/actual242repair01/LEAN_VERIFICATION.redacted.json"],pm.actual242_supplier.receipt));
 check("current provider graph38 and history54",pm.counts.selected===38&&pm.counts.historical===54&&pm.counts.encoded_parts===94&&pm.counts.decoded_object_bytes===90095816);
 const act=JSON.parse(cf["ACTIVATION.TEMPLATE.json"]);
 check("disabled unclaimed template",act.enabled===false&&act.task===null&&act.activation_id===null&&act.current_control_review_pin===null);
 check("exact single target",same(act.target_order,["OneEightLow111FourBaseTwoLowerOne"])&&act.maximum_new_targets===1);
 check("fresh authority remains Root797 owned",act.required_actual_actor.owner==="bowen"&&act.required_actual_actor.agentNumber===797);
 check("no current244 pending or admitted execution",!load("root516_current_checkpoint").pending_actual_runs.some(x=>x.scope==="244")&&!load("root244_native_activation_head")&&!load("root244_accepted_publication_published"));
 const report={schema:"p196-root797-native244-current-peer-bindings-v1",status:"PASS_CURRENT_GENUINE_PEER_AND_WHOLE_ORIGINS",checks,origin_count:78,genuine_current_comparisons:452,genuine_assessments:16,old_suites_reexecuted:0,source_changes:0,native_executions:0,qualification:"Root custody and selection binding only. Genuine current-control review is Audit ae37c690; actual native gates remain required."};
 store("root244_peer_all_origin_bodies",whole);store("root244_current_peer_binding_checks",checks);store("root244_root_peer_binding_report",report);
 store("root244_control_descriptor",ad);store("root244_current_control_review_raw",load("root244_control_peer_main_raw"));
 const files={...cf},pins={};
 for(const row of load("root244_control_author_index").members){const p=row.binding||row.pin||row;pins[row.path]={bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1,mode:"100644"};}
 for(const [path,body]of Object.entries(pf)){files["review/"+path]=body;pins["review/"+path]=H.fingerprint(body);}
 files["CURRENT_CONTROL_REVIEW.json"]=load("root244_control_peer_main_raw");pins["CURRENT_CONTROL_REVIEW.json"]=pd.main;
 for(const kind of ["author","peer"])for(const part of ["descriptor","index","carrier","readback"]){const path="custody/"+kind+"_"+part+".json";files[path]=load("root244_control_"+kind+"_"+part+"_raw");pins[path]=H.fingerprint(files[path]);}
 files["review/reference/INITIAL_UNEXECUTED_EARLY_CHECKER.js"]=whole["reference/reviewer/INITIAL_UNEXECUTED_EARLY_CHECKER.js"];pins["review/reference/INITIAL_UNEXECUTED_EARLY_CHECKER.js"]=H.fingerprint(files["review/reference/INITIAL_UNEXECUTED_EARLY_CHECKER.js"]);
 files["ROOT_CURRENT_PEER_BINDINGS.json"]=JSON.stringify(report,null,2)+"\n";
 files["tools/ROOT_BIND_CURRENT_PEER.js"]=load("root797_bind_native244_current_peer_code")+"\n";
 store("root244_current_preparation_files",files);store("root244_current_preparation_existing_pins",pins);
 const cp=load("root516_current_checkpoint");cp.current_review_preparations.native244={status:"GENUINELY_REVIEWED_DISABLED_CURRENT_NATIVE_PENDING",root:ad.proposed_root,workflow:ad.proposed_workflow,current_peer:pd.main,genuine_comparisons:452,genuine_assessments:16,Root_binding_checks:checks.length,provider_count:38,preparation:"SELF_AT_PUBLICATION",native_executions:0};cp.coordination_cursor=load("root198_serotine_cursor");store("root516_current_checkpoint",cp);
 return {checks:checks.length,whole_origin_bindings:78,packet_files:Object.keys(files).length,all_passed:true};
}
