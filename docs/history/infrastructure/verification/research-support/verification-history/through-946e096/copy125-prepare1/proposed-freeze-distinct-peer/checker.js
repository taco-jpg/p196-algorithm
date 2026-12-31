return function(T,H){
const out=[];const ck=(name,v)=>out.push({name,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
const d=JSON.parse(T.delta),i=JSON.parse(T.interface),packet=JSON.parse(T.packet),mapping={authority:["oldAuthority","newAuthority"],controller:["oldController","newController"],workflow:["oldWorkflow","newWorkflow"]};
ck("artifact remains unselected",packet.status==="UNSELECTED_ARTIFACT_PROPOSAL_ONLY_NOT_FROZEN_NOT_ACTIVATED"&&d.status==="PROPOSED_BYTE_BINDINGS_ONLY_NOT_SELECTED_OR_ACTIVATED");
ck("existing interface exact",eq(H.pin(T.interface),norm(d.base_interface)));
ck("same closed control peer",packet.base_closed_peer===d.base_peer&&d.base_peer==="ece2297122c6c2c7b683d358024af42ef31d45dd");
ck("exact3 changes",d.changes.length===3&&d.changes.reduce((n,x)=>n+x.changes.length,0)===5);
for(const row of d.changes){const kind=row.path.endsWith("AUTHORITY.json")?"authority":row.path.endsWith("CONTROLLER.py")?"controller":"workflow",[oldKey,newKey]=mapping[kind],old=T[oldKey],now=T[newKey];
ck(kind+" old matches interface",eq(H.pin(old),norm(i.pins[kind]))&&eq(H.pin(old),norm(row.before)));ck(kind+" proposed identity",eq(H.pin(now),norm(row.after)));
let f=old,r=now;for(const c of row.changes){ck(kind+" unique old literal "+c.before.slice(0,32),f.split(c.before).length===2);f=f.replace(c.before,c.after);}for(const c of row.changes.slice().reverse()){ck(kind+" unique new literal "+c.after.slice(0,32),r.split(c.after).length===2);r=r.replace(c.after,c.before);}
ck(kind+" exact forward whole bytes",f===now);ck(kind+" exact inverse whole bytes",r===old);
}
const oa=JSON.parse(T.oldAuthority),na=JSON.parse(T.newAuthority),diff=Object.keys(na).filter(k=>!eq(oa[k],na[k]));
ck("authority exactly2 fields",eq(diff,["status","execution_authorized"]));ck("authority matches approved freeze values",na.status===i.freeze[0].fields.status.after&&na.execution_authorized===i.freeze[0].fields.execution_authorized.after);
ck("same owner task scope",na.owner===oa.owner&&na.target_owner==="Root972"&&na.task===i.task&&na.execution_scope===oa.execution_scope);
ck("compiler checker target permissions unchanged",na.target_execution_authorized===false&&na.checker_execution_authorized===false&&na.source_compiler_calls===0&&na.provider_compiler_calls===0&&na.checker_calls===0&&na.canonical_pool_admission===false);
ck("full resource and no retry policy unchanged",eq(oa.policy,na.policy)&&na.policy.automatic_retry===false&&na.workflow_run_number===1&&na.attempt===1);
const ca=JSON.parse(/^AUTHORITY_PIN=(.+)$/m.exec(T.newController)[1]),wc=JSON.parse(/^\s+CONTROLLER_PIN=(.+)$/m.exec(T.newWorkflow)[1]);
ck("controller exact proposed authority",eq(norm(ca),H.pin(T.newAuthority)));ck("workflow exact proposed controller",eq(norm(wc),H.pin(T.newController)));
ck("controller proposed status literal",T.newController.includes('PLAN_STATUS="ROOT_FROZEN_COPY125_PREPARATION"'));
const bodies=s=>s.slice(s.indexOf("\ndef "));
ck("all controller function bodies byte-identical",bodies(T.oldController)===bodies(T.newController));
ck("workflow only controller pin changes",T.oldWorkflow.replace(/CONTROLLER_PIN=\{[^\n]+\}/,"CONTROLLER_PIN=<PIN>")===T.newWorkflow.replace(/CONTROLLER_PIN=\{[^\n]+\}/,"CONTROLLER_PIN=<PIN>"));
ck("workflow exact activation path unchanged",T.newWorkflow.includes("      - "+i.activation_path)&&na.activation_path===i.activation_path);
ck("workflow attempt and run number remain1",T.newWorkflow.includes('assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"')&&T.newWorkflow.includes('assert os.environ["GITHUB_RUN_NUMBER"]=="1"'));
ck("exact seven stage paths",d.stage_files.length===7&&new Set(d.stage_files.map(x=>x.path)).size===7&&eq(d.stage_files.map(x=>x.path).sort(),i.stage_files.map(x=>x.startsWith(".github/")?x:i.root+"/"+x).sort()));
const fixed={INPUT_PLAN:"fixture_plan",COPY_PLAN:"copy_plan",FIXTURE_WORKER:"fixture_worker",PREPARE_WORKER:"prepare_worker"};
for(const row of d.stage_files){ck("stage blob mode "+row.path,row.mode==="100644"&&row.type==="blob");const base=row.path.split("/").pop().split(".")[0];if(fixed[base])ck("unchanged stage input "+base,eq(norm(row.pin),norm(i.pins[fixed[base]])));}
ck("stage excludes ACTIVATE",d.stage_files.every(x=>!x.path.endsWith("/ACTIVATE.json")));
ck("zero executed actions recorded",packet.source_executions===0&&packet.checker_executions===0&&packet.fixture_test_executions===0&&packet.workflow_executions===0&&packet.ref_mutations===0);
return{schema:"p196-copy125-unselected-freeze-distinct-review-result-v1",status:"UNSELECTED_PROPOSAL_REVIEWED_NOT_ACTIVATED",passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,checks:out};
};
