function verifyRecovery372MetadataCorrection(input,U){
"use strict";const checks=[];const C=(label,pass)=>checks.push({label,pass:pass===true});
const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
const eq=(a,b)=>canon(a)===canon(b),P=input.inverse.pool,H=s=>U.rawIdentity(U.utf8Encode(s,33554432)),B=r=>P[r].body,J=r=>JSON.parse(B(r)),R=r=>P[r].record;
const d=input.metadata_correction,old=d.before_selected,cur=input.selected;
C("only requested metadata correction",d.kind==="ONE_UNUSED_TRANSPORT_PATH_PLUS_DEPENDENT_PINS"&&d.pairs.length===4&&d.old_runtime_behavior_unchanged===true);
C("historical391 preserved and not rerun",input.historical_author_gate.checks===391&&input.historical_author_gate.rerun===false);
for(const k of ["checker","result"]){const r=input.historical_author_gate[k];C("complete historical author "+k,eq(H(B(r.computed_git_blob)),r));}
const result=J(input.historical_author_gate.result.computed_git_blob);
C("historical all391 passed",result.status==="PASS_SOURCE_GATE_ONLY"&&result.check_count===391&&result.passed===391&&result.failed.length===0);
for(const [role,r]of Object.entries(cur))C("exact selected "+role,eq(H(B(r)),R(r)));
const s=J(cur.spec),s0=J(old.spec);
C("only unused transport path changed in spec",eq({...s,transport:s0.transport},s0)&&eq({...s.transport,path:s0.transport.path},s0.transport));
C("transport metadata resolves literal helper",s.transport.path===s.workflow.packet_directory+"/helpers/custody_transport.py"&&s.source_files.some(x=>x.path===s.transport.path&&x.computed_git_blob===s.transport.computed_git_blob));
C("HERE-based loader unchanged",B(cur.controller).includes('HERE/"helpers/custody_transport.py"'));
C("host only spec pin changed",B(cur.controller)===B(old.controller).replace(old.spec,cur.spec));
C("workflow only host/spec pins changed",B(cur.workflow)===B(old.workflow).replace(old.spec,cur.spec).replace(old.controller,cur.controller));
C("inactive only3 dependent pins changed",B(cur.activation)===B(old.activation).replace(old.spec,cur.spec).replace(old.controller,cur.controller).replace(old.workflow,cur.workflow));
C("selector literal",cur.selector===old.selector);
C("new actual execution/authority staysNULL",Object.values(s.future).every(x=>x===null)&&J(cur.activation).base_commit===null&&J(cur.activation).root_host_review===null&&J(cur.activation).fresh_carrier_clearance===null);
C("fixed full93 native literal",s.component.controller.computed_git_blob==="a02502cb75274abeedab9f8bde82592fed8675a0"&&s.component.scope.computed_git_blob==="7e1852c933a6c9db6e76d712cbcadd9e88443432");
let n=0;for(const p of d.pairs){let b=B(p.before_ref);for(const e of p.stages){C("unique metadata edit "+p.name+" "+e.label,e.positions.length===1&&b.slice(e.positions[0],e.positions[0]+e.before.length)===e.before);const at=e.positions[0];b=b.slice(0,at)+e.after+b.slice(at+e.before.length);n++;}C("complete corrected "+p.name,b===B(p.after_ref));let back=B(p.after_ref);for(const e of [...p.stages].reverse()){const at=e.positions[0];C("inverse edit "+p.name+" "+e.label,back.slice(at,at+e.after.length)===e.after);back=back.slice(0,at)+e.before+back.slice(at+e.after.length);}C("complete metadata inverse "+p.name,back===B(p.before_ref));}
C("exact7 added edits",n===7);
const prior=JSON.parse(JSON.stringify(input));delete prior.historical_author_gate;delete prior.metadata_correction;
for(const p of d.pairs){const role=p.name;prior.selected[role]=p.before_ref;const pair=prior.inverse.pairs.find(x=>x.name===(role==="spec"?"scope":role));pair.after_ref=p.before_ref;pair.stages=pair.stages.slice(0,pair.stages.length-p.stages.length);for(const f of [...prior.files,...prior.source_preflight_files])if(f.body_ref===p.after_ref){f.body_ref=p.before_ref;f.record=R(p.before_ref);}delete prior.inverse.pool[p.after_ref];}
delete prior.inverse.pool[input.historical_author_gate.checker.computed_git_blob];delete prior.inverse.pool[input.historical_author_gate.result.computed_git_blob];
prior.inverse.summary={pairs:22,stages:54,positions:66};
const ib=JSON.stringify(prior.inverse,null,2)+"\n",pb=JSON.stringify(prior,null,2)+"\n";
C("complete previous inverse reconstructed byte-exact",eq(H(ib),d.previous_complete_inverse));
C("complete previous input reconstructed byte-exact",eq(H(pb),input.historical_author_gate.complete_input));
C("final complete inverse61/73",eq(input.inverse.summary,{pairs:22,stages:61,positions:73}));
C("22files21preflight exact",input.files.length===22&&input.source_preflight_files.length===21);
C("only4 final bodies and2 gate bodies added",Object.keys(input.inverse.pool).length===38&&Object.keys(prior.inverse.pool).length===32);
const collector=B(cur.controller).slice(B(cur.controller).indexOf("def collect(spec):")),selector=B(cur.selector);
for(const key of [...new Set([...selector.matchAll(/\bb\["([^"]+)"\]/g)].map(x=>x[1]))])C("selector field declared by collector "+key,collector.includes('"'+key+'":'));
const failed=checks.filter(x=>!x.pass);
return{schema:"p196-foundation-full93-recovery372-metadata-delta-checks-v1",status:failed.length?"FAIL_METADATA_DELTA":"PASS_METADATA_DELTA_SOURCE_ONLY",check_count:checks.length,passed:checks.length-failed.length,checks,failed,selected:Object.fromEntries(Object.entries(cur).map(([k,r])=>[k,R(r)])),historical391:input.historical_author_gate,final_inverse_summary:input.inverse.summary,operations:{focused_source_delta_invocations:1,historical391_reruns:0,actual_or_synthetic_invocations:0,Python_or_native_invocations:0,decoder_invocations:0,original_log_or_archive_requests:0,ref_changes:0},qualification:"Unused metadata path plus dependent pins only; current actual outputs remain unobserved. No mathematical/native admission."};
}
