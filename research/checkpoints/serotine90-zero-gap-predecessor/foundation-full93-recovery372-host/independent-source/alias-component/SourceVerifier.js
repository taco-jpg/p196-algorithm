function verifyFull93RetainedAuditAliases(I,U){
const checks=[];const ck=(p,l)=>{checks.push({label:l,pass:!!p});if(!p)throw Object.assign(Error(l),{checks});};
const rec=b=>U.rawIdentity(U.utf8Encode(b,33554432)),pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const n of ["utility","before","after","producer","inverse","failure_input","root_failure_review"])ck(eq(pin(rec(I[n].body)),pin(I[n].record)),"Complete whole input "+n);
ck(I.before.record.computed_git_blob==="a56c7be2cb6f6f200f6a31e99390e99ca9fa3c0b"&&I.after.record.computed_git_blob==="fa7e30265ab84b2678b99778f26fa381f219847d","Exact before/after source pins");
ck(I.producer.record.computed_git_blob==="0df9eed1c7f2bbc55cb9832428393ec73e3f04b5","Exact literal receipt producer");
const D=JSON.parse(I.inverse.body),F=JSON.parse(I.failure_input.body),R=JSON.parse(I.root_failure_review.body);
ck(D.before.body===I.before.body&&D.after.body===I.after.body,"Complete inverse before/after bodies");
ck(eq(pin(D.before.record),pin(I.before.record))&&eq(pin(D.after.record),pin(I.after.record)),"Complete inverse exact byte pins");
const changes=[
['audit_validation["current_primary_artifact"]','audit_validation["retained_audit_artifact"]'],
['audit_validation["primary_binding_record"]','audit_validation["retained_audit_binding_record"]'],
['audit_validation["whole_current_primary_record"]','audit_validation["whole_retained_audit_record"]']];
ck(D.stages.length===3,"Exactly three alias spans");
let s=I.before.body;for(let i=0;i<3;i++){const e=D.stages[i];ck(e.before===changes[i][0]&&e.after===changes[i][1],"Exact selected alias "+i);ck(s.slice(e.position,e.position+e.before.length)===e.before,"Forward located span "+i);s=s.slice(0,e.position)+e.after+s.slice(e.position+e.before.length);}
ck(s===I.after.body,"Only three fields changed in whole source");
for(let i=2;i>=0;i--){const e=D.stages[i];ck(s.slice(e.position,e.position+e.after.length)===e.after,"Reverse located span "+i);s=s.slice(0,e.position)+e.before+s.slice(e.position+e.after.length);}
ck(s===I.before.body,"Whole source exact inverse");
function receipt(schema){const marker='receipt = {"schema":"'+schema+'"',p=I.producer.body.indexOf(marker);ck(p>=0&&I.producer.body.indexOf(marker,p+1)<0,"Unique original producer receipt "+schema);const e=I.producer.body.indexOf("\n        new_json(",p);const ee=I.producer.body.indexOf("\n            new_json(",p);const end=[e,ee].filter(x=>x>p).sort((a,b)=>a-b)[0];ck(end>p,"Complete producer receipt boundary "+schema);return I.producer.body.slice(p,end).trim();}
const current=receipt("p196-full34-current366-primary-authentication-v1"),audit=receipt("p196-full34-post-audit-primary-authentication-v1");
ck(current===D.receipt_sources.current_source.trim()&&audit===D.receipt_sources.audit_source.trim(),"Inverse embeds exact literal constructor bodies");
for(const [old,nu] of changes){ck(I.after.body.includes(nu)&&!I.after.body.includes(old),"Retained-audit reader selects only emitted field "+nu);}
for(const k of ["retained_audit_artifact","whole_retained_audit_record","retained_audit_binding_record"])ck(audit.includes('"'+k+'":'),"Retained constructor emits "+k);
for(const k of ["current_primary_artifact","whole_current_primary_record","primary_binding_record"]){ck(!audit.includes('"'+k+'":'),"Old current-role field absent from retained constructor "+k);ck(current.includes('"'+k+'":'),"Current366 constructor retains "+k);ck(I.after.body.includes('validation["'+k+'"]')&&I.before.body.includes('validation["'+k+'"]'),"Current366 consumer remains literal "+k);}
ck(audit.includes('"retained_audit_artifact":p["artifact"]')&&audit.includes('"whole_retained_audit_record":self.audit_archive_record')&&audit.includes('"retained_audit_binding_record":self.audit_binding_record'),"Retained original values match artifact/whole/binding roles");
ck(I.after.body.includes('audit_validation["retained_audit_artifact"] == audit["artifact"]')&&I.after.body.includes('audit_validation["retained_audit_binding_record"],audit["binding_record"]')&&I.after.body.includes('audit_validation["whole_retained_audit_record"],self.audit_record'),"Correct exact expected values remain unchanged");
ck(I.after.body.indexOf("self.authenticate_retained_failed366(retained,files[whole])")<I.after.body.indexOf('audit_validation["whole_retained_audit_record"],self.audit_record'),"Whole retained audit comparison follows nested authentication");
ck(I.after.body.includes('"RETAINED362_LOCAL_ONLY_NOT_CURRENT366"')===I.before.body.includes('"RETAINED362_LOCAL_ONLY_NOT_CURRENT366"'),"No wholesale current/retained receipt relabel");
function method(src,n){const p=src.indexOf("    def "+n+"(");ck(p>=0,"Method exists "+n);let q=src.indexOf("\n    def ",p+1);if(q<0)q=src.indexOf("\ndef ",p+1);return src.slice(p,q<0?src.length:q);}
for(const n of ["authenticate_retained_failed366","authenticate_retained_audit","read_nested_compact","component_binding","execute_component","run","close"])ck(method(I.before.body,n)===method(I.after.body,n),"Unchanged independent control method "+n);
for(const [name,r] of Object.entries(F.records))ck(eq(pin(rec(r.body)),pin(r.record)),"Authenticated saved failure body "+name);
ck(F.records.host.body===I.before.body&&F.records.producer369.body===I.producer.body,"Actual failed source/producer match reviewed bodies");
ck(R.schema==="p196-full93-prenative-failure-root-review-v1"&&R.status==="VERIFIED_PRE_NATIVE_FAILURE_NO_MATHEMATICAL_ADMISSION"&&R.check_count===63,"Existing Root63 review reused, not rerun");
ck(JSON.stringify(R.execution)===JSON.stringify(F.execution),"Saved failure exact execution");
ck(R.observed_failure.type==="KeyError"&&R.observed_failure.message==="'current_primary_artifact'","Genuine observed failure selects wrong alias");
ck(R.native_processes===0&&R.native_wall_debit===0&&R.native_cpu_debit===0&&R.new_mathematical_credit===0,"No native stage or debit to retry");
ck(R.original_native_attempt===null&&R.original_native_acceptance===null&&R.original_host_result_body_held===false,"Absent original receipts not reconstructed");
ck(R.parent369_endpoint_state==="CONSUMED_ONCE_CLOSED"&&R.parent_provider_counts.parent_archive_endpoint_requests===1&&R.parent_provider_counts.parent_storage_transfers===1,"Old369 intake stays closed");
ck(R.new_primary.id===17977269883&&R.new_primary.bytes===9081714150&&R.current_output_archive_requests===0&&R.new_primary_binding_body_held===false,"Current372 original archive remains unrequested");
ck(R.reported_payload_files===68&&R.reported_regular_files===69&&R.whole_parent369_reported_retained===true&&R.compact320_reported_retained===false,"Current372 whole369 retained without direct compact");
ck(R.optional_runtime==="OMITTED_NO_RUNTIME_COMPANION","No prospective companion invented");
ck(D.native_controller==="a02502cb75274abeedab9f8bde82592fed8675a0"&&D.native_scope==="7e1852c933a6c9db6e76d712cbcadd9e88443432","Full93 native source scope unchanged");
ck(I.source_only===true&&I.old_source_or_native_suites_rerun===0&&I.new_original_requests===0&&I.native_or_actual_verifier_invocations===0,"Source-only bounded review");
return {schema:"p196-full93-retained-audit-alias-independent-checks-v1",status:"PASS_SOURCE_COMPONENT_ONLY",checks_passed:checks.length,checks,selected:I.after.record,original_current372:R.new_primary,scope:"Three retained-audit receipt aliases only; full current372 outer layer is a separate pending review.",actual_verifier_or_native_invocations:0,provider_requests:0,Root63_reruns:0,prior_authorship:"Reviewer authored prior host/output plumbing; this independent repair/source review is separate from CurrentGaps repair authorship and Root63."};
}