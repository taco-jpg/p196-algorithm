async function(peerKey){
const H=eval(load("RootRecoveryUtilitiesSource")),V=eval("("+load("Root188CreateVerifiedTextBlobFunction")+")"),a=load("Root190PrefixTransportControlAuthor"),peer=load(peerKey),checks=[];
const eq=(x,y)=>JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y));
const pin=p=>({git_blob:p.git_blob??p.git_blob_sha,bytes:p.bytes,sha256:p.sha256});
const ck=(name,pass)=>{checks.push({check:name,pass:!!pass});if(!pass)throw Error(name);};
ck("Author78 closed",a.passed===78&&a.failed.length===0);
ck("Independent control peer closed",peer&&/CLOSED/.test(peer.status)&&!JSON.stringify(peer.status).includes("UNCLOSED"));
const peerChecks=peer.checks??peer.result?.checks??[];ck("Every independent peer check passes",peerChecks.length>0&&peerChecks.every(x=>x.pass===true));
const base={plan:load("Root190PrefixNativeBasePlanText"),workflow:load("Root190PrefixNativeBaseWorkflowText"),bootstrap:load("Root190PrefixNativeBaseBootstrapText")};
for(const k of ["plan","workflow","bootstrap"]){ck("Current "+k+" pin equals derivative baseline",eq(pin(H.textPin(base[k])),pin(load("Root190CurrentHostedControls")[k])));ck("Complete new "+k+" exact hash",eq(H.textPin(a.controls[k].complete),pin(a.controls[k].pin)));}
const old=JSON.parse(base.plan),p=JSON.parse(a.controls.plan.complete),keys=a.plan_inverse.changed_fields;
ck("Exactly seven allowed plan fields",eq(keys,["source_checkpoint","restore_plan","restored_modules","restored_files","restored_bytes","groups","activation_preflight"]));
const inverse=JSON.parse(a.controls.plan.complete);for(const k of keys)inverse[k]=old[k];ck("Whole plan inverse",eq(inverse,old));
let wb=a.controls.workflow.complete;for(const e of [...a.workflow_inverse.edits].reverse()){ck("Unique inverse workflow edit "+e.name,wb.split(e.after).length===2);wb=wb.replace(e.after,e.before);}ck("Whole workflow inverse",wb===base.workflow);
let bb=a.controls.bootstrap.complete;ck("Unique bootstrap descriptor",bb.split(a.bootstrap_inverse.after).length===2);bb=bb.replace(a.bootstrap_inverse.after,a.bootstrap_inverse.before);ck("Whole bootstrap inverse",bb===base.bootstrap);
ck("Unchanged08 controller",eq(p.controller,old.controller));ck("Unchanged02 gate",eq(p.gate,old.gate));ck("Unchanged runtime",eq(p.runtime,old.runtime));ck("Unchanged proof caps",eq(p.limits,old.limits));ck("Unchanged allowed axioms",eq(p.allowed_axioms,old.allowed_axioms));
const restore=load("Root190PrefixReturnMinimalRestore"),closure=load("Root190PrefixReturnMinimalClosure");
ck("Exact minimal99 restore",eq(pin(p.restore_plan),pin(load("Root190PrefixReturnMinimalRestorePin")))&&p.restored_modules===99&&p.restored_files===198&&p.restored_bytes===47155999&&restore.files.length===198);
ck("Exact minimal import closure659",closure.checks.length===659&&closure.checks.every(x=>x.pass===true)&&closure.failed.length===0);
const targets=p.groups.prefixtransport01;ck("Exactly one group with3 targets9 endpoints",Object.keys(p.groups).length===1&&targets.length===3&&targets.reduce((n,x)=>n+x.endpoints.length,0)===9);
const names=["PrefixWindow","ActualWindowPrefix","ActualWindowClosure"],sourceKeys=["Root190PrefixWindowSourceText","Root190ActualWindowPrefixSourceText","Root190ActualWindowClosureSourceText"];
for(let i=0;i<3;i++){ck("Exact selected source "+names[i],eq(H.textPin(load(sourceKeys[i])),pin(targets[i].source_pin)));ck("Forbidden proof placeholders absent "+names[i],!(/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(load(sourceKeys[i]))));}
ck("Original source checkpoint correct",p.source_checkpoint==="c27638344d8b0e8db13a4a51094b1d0e7549da74");
ck("Future eventual consumer excluded",!targets.some(x=>/Eventual/.test(x.module)));
ck("Root execution ownership published",load("Root190PrefixNativeExecutionOwnershipResult")?.structuredContent?.id===8195255228);
const review={schema:"p196.root190.fixed3-prefix-transport.root-control-composition.v1",status:"ROOT_ADOPTED_FIXED3_CONTROLS_NATIVE_PENDING",author:load("Root190PrefixTransportControlAuthorPin"),peer:load(peerKey+"Pin"),controls:Object.fromEntries(["plan","workflow","bootstrap"].map(k=>[k,a.controls[k].pin])),source_checkpoint:p.source_checkpoint,checks,check_count:checks.length,targets,endpoints:9,minimal_restore:load("Root190PrefixReturnMinimalRestorePin"),open_hypotheses:p.activation_preflight.retained_open_hypotheses,native_invocations:0,accepted_compile:0,accepted_replay:0,new_theorem_credit:0,P196:"UNRESOLVED"};
store("Root190PrefixTransportRootComposition",review);await V(JSON.stringify(review,null,2)+"\n","Root190PrefixTransportRootComposition");return{pin:load("Root190PrefixTransportRootCompositionPin"),checks:checks.length,status:review.status};
}
