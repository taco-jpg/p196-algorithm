function checkGuard10Freeze(q,H){
const checks=[],C=(n,p)=>checks.push({name:n,pass:!!p}),E=H.equal,J=w=>JSON.parse(w.raw);
const Z=J(q.freeze_inverse),F=J(q.interface),W=J(q.workflow_inverse),T=J(q.template);
C("freeze_interface",E(Z.interface,q.interface.pin));C("three_freeze_subjects",Z.subjects.length===3);
for(const s of Z.subjects){const a=q[s.role],b=q["frozen_"+s.role];C("before_identity:"+s.role,E(H.textPin(s.before.source_text),s.before.source)&&E(s.before.source,a.pin));C("after_identity:"+s.role,E(H.textPin(s.after.source_text),s.after.source)&&E(s.after.source,b.pin));C("before_full_bytes:"+s.role,s.before.source_text===a.raw);C("after_full_bytes:"+s.role,s.after.source_text===b.raw);C("full_readback:"+s.role,a.readback===true&&b.readback===true);}
C("five_freeze_fields",Z.changes.length===5&&F.root_freeze.exact_assignment_count===5);
const expected=[
 {artifact:"authority",path:["status"],before:"PREPARED_DISABLED",after:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"},
 {artifact:"authority",path:["execution_authorized"],before:false,after:true},
 {artifact:"controller",assignment:"PLAN_STATUS",before:"PREPARED_DISABLED",after:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"},
 {artifact:"controller",assignment:"AUTHORITY_PIN",before:q.authority.pin,after:q.frozen_authority.pin},
 {artifact:"workflow",assignment:"CONTROLLER_PIN",before:q.controller.pin,after:q.frozen_controller.pin}
];C("exact_five_fields",E(Z.changes,expected));
let a=J(q.authority);a.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";a.execution_authorized=true;
C("authority_exact_forward",JSON.stringify(a,null,2)+"\n"===q.frozen_authority.raw);
let ar=J(q.frozen_authority);ar.status="PREPARED_DISABLED";ar.execution_authorized=false;
C("authority_exact_reverse",JSON.stringify(ar,null,2)+"\n"===q.authority.raw);
const change=(s,n,b,c)=>{const p=new RegExp("^([ \\t]*)"+n+"=.*$","gm"),matches=[...s.matchAll(p)];C("unique_assignment:"+n,matches.length===1);const old=n+"="+JSON.stringify(b),next=n+"="+JSON.stringify(c);C("exact_assignment_before:"+n,matches[0]?.[0].trim()===old);return s.replace(p,matches[0][1]+next);};
let controller=change(q.controller.raw,"PLAN_STATUS","PREPARED_DISABLED","ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");
controller=change(controller,"AUTHORITY_PIN",q.authority.pin,q.frozen_authority.pin);
C("controller_only_two_fields",controller===q.frozen_controller.raw);
C("controller_exact_reverse",q.frozen_controller.raw.replace('PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','PLAN_STATUS="PREPARED_DISABLED"').replace("AUTHORITY_PIN="+JSON.stringify(q.frozen_authority.pin),"AUTHORITY_PIN="+JSON.stringify(q.authority.pin))===q.controller.raw);
C("workflow_only_one_field",change(q.workflow.raw,"CONTROLLER_PIN",q.controller.pin,q.frozen_controller.pin)===q.frozen_workflow.raw);
C("workflow_exact_reverse",q.frozen_workflow.raw.replace("CONTROLLER_PIN="+JSON.stringify(q.frozen_controller.pin),"CONTROLLER_PIN="+JSON.stringify(q.controller.pin))===q.workflow.raw);
const extract=(s,n)=>{const a=s.indexOf("def "+n+"(");const m=s.slice(a+1).match(/\n(?=def |class |if __name__)/);return s.slice(a,m?a+1+m.index:s.length);};
const names=[...q.controller.raw.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
C("32_function_names",names.length===32&&E(names,[...q.frozen_controller.raw.matchAll(/^def (\w+)\(/gm)].map(x=>x[1])));
for(const n of names)C("all_frozen_function_bytes:"+n,extract(q.controller.raw,n)===extract(q.frozen_controller.raw,n));
C("frozen_manifest_literal",q.frozen_controller.raw.includes("MANIFEST_PIN="+JSON.stringify(q.manifest.pin)));
C("frozen_authority_manifest",E(J(q.frozen_authority).manifest,q.manifest.pin)&&E(J(q.frozen_authority).selection,q.selection.pin));
C("disabled_template_remains_disabled",T.status==="DISABLED_TEMPLATE_NOT_AN_ACTIVATION"&&T.stage_commit==="ROOT_STAGE_COMMIT_REQUIRED");
for(const k of ["controller","authority","workflow","manifest","selection"])C("disabled_template_original_pin:"+k,E(T[k],q[k].pin));
C("root_must_create_activation",F.root_activation.status==="ROOT_ACTIVATED"&&F.root_activation.sole_parent==="EXACT_PREPARED_STAGE_COMMIT"&&E(F.root_activation.child_changes_exactly,[F.activation_path]));
C("strict_attempt_and_event",F.root_activation.run_number===1&&F.root_activation.run_attempt===1&&F.root_activation.event==="push"&&F.root_activation.branch==="main"&&F.root_activation.automatic_retry_allowed===false);
C("workflow_parent_identity",W.parent.git_blob==="ba1ba9aab87fcd497616f40d86fa392e9d8d7328"&&E(H.textPin(W.complete_before),W.parent));
C("workflow_current_identity",E(W.current,q.workflow.pin)&&W.complete_after===q.workflow.raw);
const apply=(s,ops,rev)=>{for(const [i,o]of(rev?[...ops].reverse():ops).entries()){const a=rev?o.after:o.before,b=rev?o.before:o.after;C("workflow_"+(rev?"reverse":"forward")+":"+i,s.slice(o.at_utf16,o.at_utf16+a.length)===a);s=s.slice(0,o.at_utf16)+b+s.slice(o.at_utf16+a.length);}return s;};
C("workflow_full_forward",apply(W.complete_before,W.operations,false)===q.workflow.raw);
C("workflow_full_reverse",apply(q.workflow.raw,W.operations,true)===W.complete_before);
C("no_peer_execution",q.source_or_controller_invocations===0&&q.binary_acquisitions===0);
return {schema:"P196_GUARD10_INDEPENDENT_FIVE_FIELD_FREEZE_CHECKS_V1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
