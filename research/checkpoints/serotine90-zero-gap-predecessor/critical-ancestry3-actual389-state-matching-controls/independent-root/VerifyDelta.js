function verifyRecovery385StateFixControlDelta(I,U){
const checks=[],verified=new Set();const req=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const row=k=>{const r=I[k];if(!verified.has(k)){U.assertIdentity(U.rawIdentity(U.utf8Encode(r.body,33554432)),norm(r.record),k);checks.push("Whole exact "+k);verified.add(k);}return r;};
for(const k of Object.keys(I))row(k);
const once=(s,a,b,label)=>{req(s.split(a).length-1===1,label+" single span");return s.replace(a,b);};
const js=r=>JSON.stringify(norm(r.record));
let nr=row("old_native_reader").body;
nr=once(nr,js(row("old_spec")),js(row("new_spec")),"Native spec record");
nr=once(nr,js(row("old_host")),js(row("new_host")),"Native producer record");
req(nr===row("new_native_reader").body,"Native reader algorithm fully literal outside two records");
let or=row("old_outer_reader").body;const beforeLine=or.split("\n").find(l=>l.startsWith("const FIXED="));
const fixed=JSON.parse(beforeLine.slice(12,-1));
for(const [role,key]of [["host_source","new_host"],["host_spec","new_spec"],["host_workflow","new_workflow"],["inactive_activation","new_inactive"]])fixed[role]=norm(row(key).record);
or=once(or,beforeLine,"const FIXED="+JSON.stringify(fixed)+";","Outer fixed source line");
or=once(or,'"'+norm(row("old_native_reader").record).computed_git_blob+'"','"'+norm(row("new_native_reader").record).computed_git_blob+'"',"Outer native reader identity");
req(or===row("new_outer_reader").body,"Outer reader algorithm fully literal outside exact identities");
const n=JSON.parse(row("old_native_template").body);
n.fixed_recovery385_host_spec={...n.fixed_recovery385_host_spec,body:row("new_spec").body,record:norm(row("new_spec").record)};
n.source_verifier=norm(row("new_native_reader").record);
req(U.equalLosslessValues(n,JSON.parse(row("new_native_template").body)),"Native template only exact spec and reader identity");
req(Object.values(n.external_expected).filter(x=>x===null).length===22&&Object.keys(n.raw_files).length===0,"Native22 NULLs and empty originals");
const o=JSON.parse(row("old_outer_template").body);
for(const [role,key]of [["host_source","new_host"],["host_spec","new_spec"],["host_workflow","new_workflow"],["inactive_activation","new_inactive"]]){o.fixed[role]={...o.fixed[role],body:row(key).body,record:norm(row(key).record)};o[role]=o.fixed[role];}
o.source_verifier=norm(row("new_outer_reader").record);
req(U.equalLosslessValues(o,JSON.parse(row("new_outer_template").body)),"Outer template only four exact producer roles and reader identity");
req(Object.values(o).filter(x=>x===null).length===15,"Outer15 current NULLs");
const a=JSON.parse(row("old_spec").body),b=JSON.parse(row("new_spec").body);a.state="ROOT_BOUND_FAILED385_PRIMARY_FOR_ANCESTRY3_RETRY";
req(U.equalLosslessValues(a,b),"Only semantic spec state correction");
req(b.state==="ROOT_BOUND_FAILED385_PRIMARY_FOR_ANCESTRY3_RETRY"&&b.root_authority_source_pending===false,"Exact previously failed parent entry predicate now true");
const activation=JSON.parse(row("new_inactive").body);
req(activation.state==="INACTIVE_SOURCE_ONLY"&&activation.base_commit===null&&activation.root_host_review===null&&activation.fresh_carrier_clearance===null,"Separate activation still unbound");
return{schema:"p196-root179-state-fix-controls-delta-checks-v1",status:"PASS_INDEPENDENT_LITERAL_CONTROL_PIN_DELTA",checks,check_count:checks.length,old_source_gates_rerun:0,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0};
}