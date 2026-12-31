function buildStrictWidthPrivateProofRepair(I,H){
 const c=x=>JSON.parse(JSON.stringify(x)),w=x=>JSON.stringify(x,null,2)+"\n",need=(v,m)=>{if(!v)throw Error(m);},P=I.pins,S=I.spec,O=I.oldSpec,T=I.target;
 const runnerOps=[],workflowOps=[];
 function op(body,ops,label,before,after){need(before!==after&&body.split(before).length===2,"unique "+label);ops.push({label,before,after});return body.replace(before,after);}
 const oldTL="TARGETS = json.loads("+JSON.stringify(JSON.stringify([I.oldTarget]))+")",newTL="TARGETS = json.loads("+JSON.stringify(JSON.stringify([T]))+")";
 let r=op(I.oldRunner,runnerOps,"current_repaired_target_authority",oldTL,newTL);
 need(S.root===O.root&&S.workflow===O.workflow,"same operative packet and workflow");
 const runnerPin=H.fingerprint(r),oldSource=I.oldTarget.source_pin[1],newSource=T.source_pin[1];
 let wf=I.oldWorkflow;
 function wfOp(label,before,after){wf=op(wf,workflowOps,label,before,after);}
 wfOp("activation_trigger","      - "+O.root+"/activations/"+oldSource+".json","      - "+S.root+"/activations/"+newSource+".json");
 wfOp("runner_download_pin",'              assert hashlib.sha256(source).hexdigest()=="'+P.oldRunner.sha256+'"','              assert hashlib.sha256(source).hexdigest()=="'+runnerPin.sha256+'"');
 wfOp("activation_download",'              activation_raw=fetch(packet+"/activations/'+oldSource+'.json",262144)','              activation_raw=fetch(packet+"/activations/'+newSource+'.json",262144)');
 wfOp("activation_runner_pin",'              assert activation["approved_runner_sha256"]=="'+P.oldRunner.sha256+'"','              assert activation["approved_runner_sha256"]=="'+runnerPin.sha256+'"');
 const workflowPin=H.fingerprint(wf),history={status:"ORIGINAL_TARGET_STRICT_COMPILE_FAILED_ZERO_ADMISSION",source:P.oldSource,full_audit:P.audit,genuine_source_peer:P.oldSourcePeer,genuine_control_peer:P.oldControlPeer,runner:P.oldRunner,workflow:P.oldWorkflow,template:P.oldTemplate,manifest:P.oldManifest,identities:P.identities,closure:P.oldClosure,preparation:I.failure.preparation,head:I.failure.head,run_id:I.failure.run,job_id:I.failure.job,attempt:I.failure.attempt,actual_failure:c(I.failure.actual_failure),failure_record:P.failure,complete_receipt:P.failureReceipt,complete_compile_log:P.failureLog,publication:I.failurePublication,whole_seconds_already_charged_once:I.failure.whole_seconds_added_once,source_claim_remains_consumed:true,source_repair_delta:P.sourceDelta,diagnosis_correction:I.sourceDiagnosisCorrection,current_corrective_source_peer:P.sourcePeer,no_provider_execution:true};
 const m=c(I.oldManifest);m.historical_strict_width_original_source_authority=c(m.source_authority);
 m.source_authority={source:P.source,full_literal_audit:P.audit,source_peer:P.sourcePeer,source_origin:c(T.source_origin),audit_origin:c(T.audit_origin),source_review_origin:c(T.source_review_origin)};
 m.current_strict_width_one_body_proof_repair={source_repair_delta:P.sourceDelta,full_audit_unchanged:true,all_provider_records_unchanged:true,original_failure:c(history)};
 m.provenance.current_strict_width_proof_repair_source_peer=P.sourcePeer;
 const manifestBody=w(m),manifestPin=H.fingerprint(manifestBody),cl=c(I.oldClosure);
 cl.manifest=manifestPin;cl.source=P.source;cl.source_peer=P.sourcePeer;cl.previous_target_source=P.oldSource;
 cl.current_one_body_proof_repair={exact_source_delta:P.sourceDelta,full_audit_unchanged:true,provider_graph_unchanged:true,complete_original_failure:P.failure};
 const closureBody=w(cl),closurePin=H.fingerprint(closureBody),t=c(I.oldTemplate);
 t.historical_strict_width_original_source_authority=c(t.current_source_authority);t.historical_strict_width_original_qualifications=c(t.qualifications);t.current_strict_width_original_failure=c(history);
 t.scope_id=S.scope;t.workflow_path=S.workflow;t.approved_runner_sha256=runnerPin.sha256;t.approved_workflow_sha256=workflowPin.sha256;t.closed_manifest_pin=[manifestPin.bytes,manifestPin.sha256];t.closed_manifest=manifestPin;t.exact_selected_closure=closurePin;
 Object.assign(t.current_source_authority,{source:P.source,audit:P.audit,source_peer:P.sourcePeer,source_publication:T.source_publication,source_root:T.source_origin_root,source_peer_publication:T.source_review_publication,source_origin:c(T.source_origin),audit_origin:c(T.audit_origin),source_review_origin:c(T.source_review_origin),source_author:"Cap950",source_reviewer:"Root797",current_control_author:"Uniform952",genuine_comparisons:I.sourceComparisons,genuine_assessments:I.sourceAssessments,original_complete_review_retained:{pin:P.oldSourcePeer,comparisons:291,assessments:18,repeated:false},exact_source_repair_delta:P.sourceDelta,source_status:T.source_status});
 t.claim_path="research/checkpoints/owner-native-verification/claims/"+P.source.sha256+".json";t.activation_path=S.root+"/activations/"+P.source.sha256+".json";t.current_target_attempt_status="DISABLED_REPAIRED_SOURCE_NOT_ENTERED";
 t.accounting_prerequisites.strict_width_original_whole_seconds_already_counted_once=I.failure.whole_seconds_added_once;t.accounting_prerequisites.original_failure_record=P.failure;t.accounting_prerequisites.original_complete_receipt=P.failureReceipt;
 t.qualifications=["Only one exact TARGETS binding and four workflow bindings change executable bytes: current reviewed source/peer, source-specific ACT/claim and derived fingerprints. Packet,executing workflow,all engine functions and gates remain exact.",
 "The measured private paired-carry row normalization retains the full original Root291/18 source authority. Every public header,full literal audit and query inventory remains unchanged.",
 "All214 accepted providers,231 historical identities,157 Git parts,157 archive members and the five archives remain literal. No accepted-provider execution or payload acquisition occurs.",
 "Complete9/10/7/0 interfaces,four literals,eight ordered outputs per file and3 definitions remain exact. All SAME actual predecessors,original13 ancestry fields and the stronger14th width field remain retained.",
 "The original source,spent claim,full receipt/log and once-charged"+I.failure.whole_seconds_added_once+" seconds remain immutable; this disabled packet introduces no charge.",
 "The exact Lean.PrivateName target/graph allowance and pinned84280-byte standard object remain unchanged. The accepted-provider import guard is unchanged.",
 "Strict compile/default replay/full literal gates,resources,protected runtime pins,tokens,serial control,authority validation and complete exporter remain unchanged.",
 "Fresh independent control review,owner authorization,ledger,preparation and activation remain unset and belong to Root."];
 return{runnerBody:r,workflowBody:wf,manifestBody,closureBody,templateBody:w(t),runnerOps,workflowOps,history};
}