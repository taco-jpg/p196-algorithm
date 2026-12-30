function build280Repair01(P,H,B,python){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const pin=x=>x.pin;
 const origin=(commit,path,p)=>({kind:"immutable_git_commit_path",repository:"taco-jpg/p196-algorithm",commit,path,blob_sha:p.git_blob_sha1,whole_read:true});
 if(!/^[a-f0-9]{40}$/.test(P.source_commit)||!/^[a-f0-9]{40}$/.test(P.peer_commit))throw Error("actual publication required");
 const M=B.paths.module,root=B.paths.packet;
 const srcOrigin=origin(P.source_commit,P.source_root+"/source/"+M+".lean.txt",pin(B.source));
 const auditOrigin=origin(P.audit_commit,P.audit_root+"/source/"+M+"LiteralAudit.lean.txt",pin(B.audit));
 const peerOrigin=origin(P.peer_commit,P.peer_path,pin(B.peer));
 const target=clone(B.target);
 Object.assign(target,{source_pin:[B.source.pin.bytes,B.source.pin.sha256],source_git_sha1:B.source.pin.git_blob_sha1,source_review_blob:B.peer.pin.git_blob_sha1,source_review_publication:P.peer_commit,source_review_path:P.peer_path,source_review_origin:peerOrigin,source_review_scope:"Genuine independent Cap950 focused280repair01 review:93 comparisons/8 assessments; all24 headers/23 other declarations/original22/full22/public proof exact. Prior175/92/16 retained without rerun. Native required; Root independently reviews this current control delta.",source_origin_publication:P.source_commit,source_origin_root:P.source_root,source_status:"GENUINE_REPAIRED_SOURCE_REVIEW_PASSED_NATIVE_PENDING_ORIGINAL280_FAILURE_PRESERVED"});
 const oldLine=B.runner.raw.split("\n").find(l=>l.startsWith("TARGETS = "));
 const newLine="TARGETS = "+python([target]);
 if(!oldLine||B.runner.raw.split(oldLine).length!==2)throw Error("TARGETS unique");
 const rr=B.runner.raw.replace(oldLine,newLine),rp=H.fingerprint(rr);
 const hashLines=B.workflow.raw.split("\n").filter(l=>l.includes(B.runner.pin.sha256));
 if(hashLines.length!==2)throw Error("two workflow hashes");
 const wg=hashLines.map((before,i)=>({label:"derived_runner_hash_"+(i+1),before,after:before.replace(B.runner.pin.sha256,rp.sha256),occurrences:1}));
 let wr=B.workflow.raw;for(const e of wg){if(wr.split(e.before).length!==2)throw Error("workflow unique");wr=wr.replace(e.before,e.after);}
 const wp=H.fingerprint(wr);
 const template=clone(B.template.doc);
 const original={status:"ACTUALLY_EXECUTED_ORIGINAL280_FAILED_SOURCE_ONLY",head:"99f517ce2777b31e3c717879770dacbc1e0a7c8f",run:52767788995,job:163324501821,attempt:1,runner:B.runner.pin,workflow:B.workflow.pin,disabled_template:B.template.pin,manifest:B.manifest.pin,identities:B.identities.pin,genuine_control_review:B.original_peer.pin,control_comparisons:61,control_assessments:12,old_suites_rerun:0,raw_log:B.log.pin,admission:null};
 const authority={source:B.source.pin,audit:B.audit.pin,source_peer:B.peer.pin,source_publication:P.source_commit,source_root:P.source_root,source_origin:srcOrigin,audit_origin:auditOrigin,source_review_origin:peerOrigin,source_review_comparisons:93,source_review_assessments:8,new_scalar_runs:0,retained_original_source_review:B.old_source_peer.pin,retained_original_comparisons:175,retained_original_scalar_cases:92,retained_original_assessments:16,prior_source_suite_repeated:false};
 Object.assign(template,{enabled:false,status:"DISABLED_CURRENT_ROOT_REPAIR_CONTROL_REVIEW_REQUIRED",approved_runner_sha256:rp.sha256,approved_workflow_sha256:wp.sha256,current_source_authority:authority,current_source_peer:B.peer.pin,current_revision:"280repair01",current_executed_baseline:original,qualification:"Disabled280repair01 from the actually executed failed280 engine. Only TARGETS and two derived workflow hashes change. Exact56/60/222/122555208 closure, three gates, resources and failure exporter remain unchanged. Same root/workflow/scope280core; distinct fresh Root task, current control review, ledger and activation remain required.",historical_original280_failure:P.failure,required_original280_failure_closure:{status:P.failure.closure_status??"ROOT_OWNED",raw_log:B.log.pin,root_custody:P.failure,original_whole_seconds_reported:"65.339534060",leaf_seconds_included:"6.228166592",new_charge_by_author:0}});
 template.current_scope_qualification.current_revision="280repair01";
 template.required_source_publication_binding={commit:P.source_commit,source_root:P.source_root,source:B.source.pin,audit:B.audit.pin,source_origin:srcOrigin,audit_origin:auditOrigin,genuine_peer_origin:peerOrigin,genuine_peer_required_installation_alias:root+"/CURRENT_SOURCE_REVIEW.json"};
 for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","deduplication","required_actual_actor","required_current_control_review"])template[k]=null;
 const tr=JSON.stringify(template,null,2)+"\n",tp=H.fingerprint(tr);
 const install=clone(B.installation.doc);
 install.current_revision="280repair01";install.status="DISABLED_REPAIR_BYTES_ONLY_NOT_INSTALLED";
 install.original_consumed_activation={scope:"280core",path:root+"/ACTIVATION.json",preserved_at_head:original.head,pin:null,pin_qualification:"Actual failed head/run and exact operative runner/workflow are bound. No opaque activation bytes are inferred.",preparation_must_not_modify:true};
 install.actual_source_authority={source_publication:P.source_commit,source_root:P.source_root,source:B.source.pin,audit:B.audit.pin,source_origin:srcOrigin,audit_origin:auditOrigin,genuine_peer_origin:peerOrigin,genuine_peer:B.peer.pin};
 for(const f of install.files){
  if(f.role==="workflow")f.pin=wp;
  else if(f.role==="runner")f.pin=rp;
  else if(f.role==="disabled_template_not_operative_activation")f.pin=tp;
  else if(f.role==="exact_new_target_source_required_alias"){f.pin=B.source.pin;f.origin=srcOrigin;continue;}
  else if(f.role==="exact_full_literal_audit_required_native_alias"){f.pin=B.audit.pin;f.origin=auditOrigin;continue;}
  else if(f.role==="exact_genuine_source_peer_required_alias"){f.pin=B.peer.pin;f.origin=peerOrigin;continue;}
  else continue;
  f.origin={kind:"standalone_git_blob",repository:"taco-jpg/p196-algorithm",blob_sha:f.pin.git_blob_sha1};
 }
 const ir=JSON.stringify(install,null,2)+"\n",ip=H.fingerprint(ir);
 const delta={schema:"p196-native280repair01-exact-control-delta-v1",baseline:original,source_authority:authority,runner:{previous:B.runner.pin,current:rp,edits:[{label:"TARGETS_only",before:oldLine,after:newLine,occurrences:1}]},workflow:{previous:B.workflow.pin,current:wp,edits:wg},template:{previous:B.template.pin,current:tp},installation:{previous:B.installation.pin,current:ip},manifest_unchanged:B.manifest.pin,identities_unchanged:B.identities.pin,scope_id_unchanged:"280core",original_consumed_activation_untouched:true,fresh_authority:null};
 return{runner:{raw:rr,pin:rp},workflow:{raw:wr,pin:wp},template:{raw:tr,doc:template,pin:tp},installation:{raw:ir,doc:install,pin:ip},target,delta};
}