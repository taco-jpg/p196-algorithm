function joinFinalEnvelope(I,H){
const P=JSON.parse(I.finalPlan),Q=JSON.parse(I.integratedPlan),D=JSON.parse(I.draftPlan),M=JSON.parse(I.map),C=JSON.parse(I.config),R=JSON.parse(I.rebind),N=JSON.parse(I.nativePeer),B=JSON.parse(I.draftPeer),G=JSON.parse(I.guard8),F=JSON.parse(I.fixture);
const a=[],add=(id,p)=>a.push({id,pass:!!p}),same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pins=(x,y)=>x.git_blob===y.git_blob&&x.bytes===y.bytes&&x.sha256===y.sha256,lp=(s,k)=>JSON.parse(s.match(new RegExp("^\\s*"+k+"=(\\{[^\\n]+\\})\\s*$","m"))[1]);
const replaceLine=(old,now,key)=>old.replace(new RegExp("^([ \\t]*)"+key+"=.*$","m"),now.match(new RegExp("^([ \\t]*)"+key+"=.*$","m"))[0]);
add("original-whole-peer",H.pin(I.draftPeer).git_blob==="95d4d2f523709c1db1671f2e8a4996c0fe848922"&&B.failed===0&&B.comparisons===97);
add("draft-controller-binding",pins(B.controller,H.pin(I.draftController)));
add("draft-plan-binding",pins(B.plan,H.pin(I.draftPlan)));
add("draft-workflow-binding",pins(B.workflow,H.pin(I.draftWorkflow)));
add("same-fourteen-test-source",pins(B.tests,H.pin(I.tests))&&pins(P.preflight.pin,H.pin(I.tests))&&P.preflight.test_count===14);
add("integrated-controller-only-plan-pin",replaceLine(I.draftController,I.integratedController,"PLAN_PIN")===I.integratedController&&pins(lp(I.integratedController,"PLAN_PIN"),H.pin(I.integratedPlan)));
add("integrated-workflow-only-controller-pin",replaceLine(I.draftWorkflow,I.integratedWorkflow,"CONTROLLER_PIN")===I.integratedWorkflow&&pins(lp(I.integratedWorkflow,"CONTROLLER_PIN"),H.pin(I.integratedController)));
const expected=JSON.parse(I.integratedPlan);expected.status="ROOT_FROZEN_HOSTED646137";expected.execution.authorized=true;
add("final-plan-only-two-fields",same(expected,P));
add("final-controller-only-plan-pin",replaceLine(I.integratedController,I.finalController,"PLAN_PIN")===I.finalController&&pins(lp(I.finalController,"PLAN_PIN"),H.pin(I.finalPlan)));
add("final-workflow-only-controller-pin",replaceLine(I.integratedWorkflow,I.finalWorkflow,"CONTROLLER_PIN")===I.finalWorkflow&&pins(lp(I.finalWorkflow,"CONTROLLER_PIN"),H.pin(I.finalController)));
add("selected-scope",P.status==="ROOT_FROZEN_HOSTED646137"&&P.execution.authorized===true&&P.fresh.status==="SELECTED_GUARD8_CLOSED"&&same(P.execution.targets,["646137"])&&!P.execution.automatic_retry&&!P.execution.automatic_target_iteration);
for(const k of["original_artifact","original","original_scope","roots","hydration_limits","original_transport_exports","preflight","independent_control_review"])add("preserved:"+k,same(P[k],D[k]));
add("resource-and-owner-scope",same({...P.execution,authorized:false},D.execution));
add("native-delta-closed",N.status==="CLOSED_SOURCE_DELTA_NATIVE_NOT_RUN"&&N.checks.comparisons===110&&N.checks.failures===0);
for(const [pk,nk]of [["guard","guard"],["config","config"],["input_map_reference","map"],["expected_rebind","rebind"]])add("native-freeze:"+pk,pins(P.fresh[pk],N.selected[nk]));
add("native-adapter-unchanged",pins(P.fresh.adapter,N.unchanged_adapter));
add("actual-map-pin",pins(P.fresh.input_map_reference,H.pin(I.map)));
add("actual-config-pin",pins(P.fresh.config,H.pin(I.config)));
add("actual-rebind-pin",pins(P.fresh.expected_rebind,H.pin(I.rebind)));
add("guard8-recovery-pin",pins(P.fresh.guard8_recovery,H.pin(I.guard8)));
add("guard8-authority-exact",pins(P.fresh.authority_guard8,G.guard8.authority));
add("config-adapter-and-guard",pins(C.adapter_pin,P.fresh.adapter)&&pins(C.fresh_authority.pin,P.fresh.guard));
add("rebind-exact-tuple",pins(R.fresh_adapter,P.fresh.adapter)&&pins(R.fresh_config,P.fresh.config)&&pins(R.fresh_guard,P.fresh.guard)&&pins(R.original_ready,P.original.ready));
add("rebind-unexecuted-projection",R.native_actions===0&&R.provider_builds===0&&R.provider_replays===0&&R.restoration_actions===0&&R.original_ready_modified===false&&R.mathematical_source_audit_or_provider_change===false);
add("rebind-source-target",R.source===P.source_git_blob&&R.target==="646137"&&R.module===P.module&&R.provider_count===125&&R.context_file_count===253&&R.runtime_record_count===1497);
add("map-complete-root",M.missing.length===0&&M.files.length===67&&P.fresh.files.length===67&&M.root===P.roots.adapter_root);
const original=new Map(F.files.filter(r=>r.root==="local").map(r=>[r.path,r])),seen=new Set(),counts={};
for(const row of P.fresh.files){
const old=M.files.find(x=>x.path===row.path),path=row.path,parts=path.split("/");
const canonical=!path.startsWith("/")&&!path.includes("\\")&&!path.includes(":")&&parts.every(x=>x&&x!=="."&&x!=="..");
const reuse=original.get(path);let op,mode;
if(path==="CONFIG.local.json"){op="REPLACE_CONFIG_ONLY";mode=420;}
else if(["inputs/authority_rebind/ORIGINAL_CONFIG.local.json","inputs/authority_rebind/ORIGINAL_ADAPTER.py"].includes(path)){op="PRESERVE_ORIGINAL_COPY";mode=292;}
else if(reuse){op="REUSE_UNCHANGED_ORIGINAL";mode=reuse.permissions;}
else{op="ADD_NEW_METADATA";mode=420;}
const allowed=op!=="ADD_NEW_METADATA"||path.startsWith("inputs/authority_rebind/")||path==="controls/local_singleton_fresh.py";
add("map-row:"+path,canonical&&!seen.has(path)&&!!old&&pins(row.pin,old.pin)&&row.original_role===old.role&&row.operation===op&&row.permissions===mode&&allowed&&(op!=="REUSE_UNCHANGED_ORIGINAL"||pins(row.pin,reuse.pin)));
seen.add(path);counts[op]=(counts[op]||0)+1;
}
add("operation-counts",counts.ADD_NEW_METADATA===61&&counts.REUSE_UNCHANGED_ORIGINAL===3&&counts.PRESERVE_ORIGINAL_COPY===2&&counts.REPLACE_CONFIG_ONLY===1);
const selected=(path,pin)=>{const r=P.fresh.files.find(x=>x.path===path);return !!r&&pins(r.pin,pin);};
add("selected-adapter-path",selected("controls/local_singleton_fresh.py",P.fresh.adapter));
add("selected-config-path",selected("CONFIG.local.json",P.fresh.config));
add("exact-original-backup-config",selected("inputs/authority_rebind/ORIGINAL_CONFIG.local.json",P.original.config));
add("exact-original-backup-adapter",selected("inputs/authority_rebind/ORIGINAL_ADAPTER.py",P.original.adapter));
add("detached-cleanup-qualification-retained",P.cleanup_qualification.includes("Adapter SIGKILL cannot establish descendant termination")&&P.cleanup_qualification.includes("Original detached native stages"));
return {schema:"P196_HOSTED646137_INDEPENDENT_FINAL_INTEGRATION_COMPARISON_V1",comparisons:a.length,failed:a.filter(x=>!x.pass).length,checks:a,map_rows:67,operations:counts,prior_whole_source_comparisons:97,prior_whole_source_failed:0,selected:{controller:H.pin(I.finalController),plan:H.pin(I.finalPlan),workflow:H.pin(I.finalWorkflow),tests:H.pin(I.tests)},qualification:"Exact integration and two-field final freeze only. Reuses the97/0 whole-control peer and Native110/0 frozen-authority delta. No Python, Lean, original artifact/log/object, source entry or activation was executed."};
}
return joinFinalEnvelope;