"use strict";
function checkFull93RecoveryExportGuardDelta(I,U){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass});
 const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),V=I.inverse,get=h=>V.pool[h].body;
 ok("frozen baseline",I.baseline_index==="88fafe0954813220cd281737eb77aeb1fcbff6e2");
 ok("source only",Object.values(I.operations).every(v=>v===0));
 ok("four pairs/four spans",eq(V.counts,{pairs:4,changed_pairs:3,literal_pairs:1,stages:4,positions:4}));
 for(const [h,p]of Object.entries(V.pool))ok("whole body "+h,h===norm(p.record).computed_git_blob&&eq(id(p.body),norm(p.record)));
 let total=0;
 for(const p of V.pairs){
  let b=get(p.before_ref);ok("before "+p.path,eq(id(b),norm(p.before_record)));
  for(const s of p.stages){ok("exact removed span "+total,b.slice(s.position,s.position+s.deleted.length)===s.deleted&&eq(id(b),norm(s.before)));b=b.slice(0,s.position)+s.inserted+b.slice(s.position+s.deleted.length);ok("stage identity "+total,eq(id(b),norm(s.after)));total++;}
  ok("complete forward "+p.path,b===get(p.after_ref));
  for(const s of [...p.stages].reverse()){ok("exact reverse span "+p.path,b.slice(s.position,s.position+s.inserted.length)===s.inserted);b=b.slice(0,s.position)+s.deleted+b.slice(s.position+s.inserted.length);}
  ok("complete reverse "+p.path,b===get(p.before_ref));
 }
 ok("four actual positions",total===4);
 const pair=n=>V.pairs.find(p=>p.path.endsWith("/"+n));
 const cp=pair("foundation_full93_host.py"),sp=pair("host-spec.json"),wp=pair("workflow.inactive.yml"),ap=pair("run-activation.json");
 const C=get(cp.after_ref),B=get(cp.before_ref),S=JSON.parse(get(sp.after_ref)),W=get(wp.after_ref),A=JSON.parse(get(ap.after_ref)),cfg=S.host_binding_export;
 const old='cfg["schema"] == "p196-foundation-full93-host-original-component-bindings-export-v1"',fixed='cfg["schema"] == "'+cfg.schema+'"';
 ok("one precise controller correction",cp.stages.length===1&&B.split(old).length===2&&C===B.replace(old,fixed));
 ok("old guard mismatched selected schema",!B.includes(fixed)&&cfg.schema==="p196-foundation-full93-post-full34-recovery-host-original-component-bindings-export-v1");
 ok("selected guard matches exact spec",C.split(fixed).length===2&&!C.includes(old));
 ok("spec stays literal",sp.before_ref===sp.after_ref&&sp.after_ref==="62f476f3fefef666dab8c168bcab9f91f7a7f66f");
 ok("workflow only controller pin",W===get(wp.before_ref).replace(cp.before_ref,cp.after_ref));
 const a=JSON.parse(get(ap.before_ref));a.controller_git_blob=cp.after_ref;a.workflow_git_blob=wp.after_ref;ok("activation only two dependent pins",eq(a,A));
 ok("selected pin chain",A.controller_git_blob===cp.after_ref&&A.workflow_git_blob===wp.after_ref&&A.spec_git_blob===sp.after_ref&&C.includes('SPEC_GIT = "'+sp.after_ref+'"')&&W.includes(cp.after_ref)&&W.includes(sp.after_ref));
 ok("future current authority NULL",["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"].every(k=>A[k]===null)&&Object.values(S.future).every(v=>v===null)&&S.parent.outcome===null&&S.parent.binding_record===null);
 const start=C.indexOf("def export_original_component_bindings("),end=C.indexOf("\ndef collect(",start),E=C.slice(start,end);
 for(const k of ["schema","receipt","prefix","per_file_bytes","total_original_bytes","console_bytes","chunk_raw_bytes","chunk_base64_bytes","wall_seconds","first_transfer_id","maximum_files"])ok("guard contract "+k,E.includes('cfg["'+k+'"] == '+JSON.stringify(cfg[k])));
 ok("two exact originals",eq(cfg.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"])&&E.includes('"receipts/current-component-binding.json",')&&E.includes('"receipts/materialized-component-binding.json"]'));
 for(const k of ["native_raw_members_added","original_bytes_rewritten","missing_originals_synthesized","provider_requests","native_processes"])ok("zero export operation "+k,cfg[k]===0&&E.includes('"'+k+'"'));
 ok("native scope exact",S.component.controller.computed_git_blob==="a02502cb75274abeedab9f8bde82592fed8675a0"&&S.component.scope.computed_git_blob==="7e1852c933a6c9db6e76d712cbcadd9e88443432"&&S.component.inactive_binding.computed_git_blob==="b7835502248a22725001c504a094659da27df04d");
 ok("49 plus two unchanged",S.output_raw_contract.native_success_files===49&&S.output_raw_contract.separate_host_binding_files===2&&S.counts.explicit_arguments===93&&S.counts.native_stages===6);
 ok("1200 and zero prior unchanged",eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&S.native_prior_debits.wall_seconds===0&&S.native_prior_debits.cpu_seconds===0);
 for(const [name,s]of [
 ["prefix",'line = cfg["prefix"] + "_" + kind'],["BEGIN schema",'header = {"schema": cfg["schema"]'],["report schema",'report = {"schema": cfg["schema"]'],
 ["transfer ID",'transfer = cfg["first_transfer_id"] + ordinal'],["original read",'record, raw = file_record(path, cfg["per_file_bytes"], keep=True, tick=remaining)'],["byte identity",'require(identity(raw) == record'],
 ["raw chunks",'raw[number * cfg["chunk_raw_bytes"]:(number + 1) * cfg["chunk_raw_bytes"]]'],["missing original",'missing.append(member)'],
 ["partial status",'"PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE"'],["error report",'"export_errors": errors'],["no credit",'"native_acceptance_claimed": False'],
 ["retained report",'new_json(out / cfg["receipt"], report, out)'],["complete EXPORT",'"record": record, "report": report']
 ])ok("adjacent exporter seam "+name,E.includes(s));
 for(const t of ["BEGIN","CHUNK","COMPLETE","EXPORT"])ok("frame "+t,E.includes('emit("'+t+'"'));
 ok("export errors fail custody",C.includes('if exported["export_errors"]:')&&C.includes('"phase":"original-component-bindings-export"'));
 for(const t of ["source-gate","host-result","complete-custody"])ok("current schema "+t,C.includes('"p196-foundation-full93-post-full34-recovery-'+t+'-v1"'));
 for(const t of ["SOURCE","HOST_FAILURE","CUSTODY"])ok("current marker "+t,C.includes("FOUNDATION93_CURRENT_FULL34_RECOVERY_"+t));
 ok("preflight before run",W.indexOf("foundation_full93_host.py preflight")<W.indexOf("foundation_full93_host.py run"));
 const failed=checks.filter(x=>!x.pass).length;
 return {schema:"p196-foundation-full93-recovery-export-guard-source-checks-v1",status:failed?"SOURCE_CHECK_FAILURE":"PASS_NARROW_BINDING_EXPORT_GUARD_CORRECTION",checks:checks.length,passed:checks.length-failed,failed,results:checks,operations:I.operations,python_ast_executed:false,native_scope_unchanged:true,old496_rerun:false};
}
