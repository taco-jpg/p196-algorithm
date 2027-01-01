function(I,H){
 const checks=[];const eq=(a,b)=>H.canonical(a)===H.canonical(b);const ck=(id,a,b=true)=>checks.push({id,pass:eq(a,b)});const P=(k)=>I[k].raw,D=(k)=>JSON.parse(P(k));
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const funcs=s=>{const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length)]));};
 const old=P("parent"),now=P("controller"),of=funcs(old),nf=funcs(now),inv=D("controller_inverse"),m=D("manifest"),a=D("authority"),inter=D("interface");
 ck("inverse parent whole bytes",inv.whole_before_utf8,old);ck("inverse successor whole bytes",inv.whole_after_utf8,now);
 ck("inverse before triple",inv.before,pin(H.textPin(old)));ck("inverse after triple",inv.after,pin(H.textPin(now)));
 ck("one added function",Object.keys(nf).filter(k=>!of[k]),["restore_adopted_guard30"]);
 ck("only four old function changes",Object.keys(of).filter(k=>of[k]!==nf[k]),["activation_guard","validate_inputs","finalize_prior_cloud_inventory","main"]);
 for(const k of Object.keys(of).filter(k=>!["activation_guard","validate_inputs","finalize_prior_cloud_inventory","main"].includes(k)))ck("literal inherited function "+k,nf[k],of[k]);
 ck("activation filename only",nf.activation_guard,of.activation_guard.replaceAll("original-guard30-ACTIVATE.json","original-guard31-ACTIVATE.json"));
 const groups=[["main","main","main",0,15],["validator","validate_inputs","validate",19,62],["finalizer","finalize_prior_cloud_inventory","finalizer",15,19]];
 for(const [prefix,name,key,begin,end] of groups){
  let fw=of[name],rev=nf[name];const edits=inv.changed_regions.slice(begin,end),positions=[];
  for(let i=0;i<edits.length;i++){const e=edits[i],at=[];let start=0,k;while((k=fw.indexOf(e.old,start))>=0){at.push(k);start=k+e.old.length;}
    ck(prefix+" forward occurrence "+i,at.length,e.occurrences);positions.push(at.map((p,j)=>p+j*(e.new.length-e.old.length)));fw=fw.split(e.old).join(e.new);}
  for(let i=edits.length-1;i>=0;i--){const e=edits[i],at=positions[i];ck(prefix+" reverse recorded spans "+i,at.every(p=>rev.slice(p,p+e.new.length)===e.new));
    for(let j=at.length-1;j>=0;j--){const p=at[j];rev=rev.slice(0,p)+e.old+rev.slice(p+e.new.length);}}
  ck(prefix+" full forward",fw,nf[name]);ck(prefix+" full reverse",rev,of[name]);
  ck(prefix+" separate component literal",nf[name],P(key)+(key==="validate"?"\n":""));
 }
 ck("all 62 component regions accounted",inv.changed_regions.length,groups.reduce((n,[p,k,s,begin,end])=>n+end-begin,0));
 ck("saved49 helper exactly one insertion",now.split(P("saved49_helper")).length-1,1);
 ck("helper component body literal",nf.restore_adopted_guard30,P("saved49_helper")+"\n");
 ck("saved49 helper binding",m.adopted_guard30_helper,pin(I.saved49_helper.pin));
 ck("saved49 descriptor binding",m.adopted_guard30_descriptor,pin(I.saved49_descriptor.pin));
 ck("saved49 reviewed status",D("saved49_peer").status,"CLOSED_UNCHANGED_ADDITIVE_COPY_COMPONENT_ONLY");
 ck("saved49 peer bindings",inv.component_bindings.saved49_peer,pin(I.saved49_peer.pin));
 const head=now.slice(0,now.indexOf("\ndef require"));
 for(const [k,value] of [["REPO","taco-jpg/p196-algorithm"],["TASK","root494839-original-guard31"],["WORKFLOW_PATH",".github/workflows/research-494839-original-guard31-once.yml"],["CHECKPOINT_ROOT","research/checkpoints/494839-original-guard31"],["PLAN_STATUS","DISABLED_REVIEW_REQUIRED"]])ck("current global "+k,head.includes(k+"="+JSON.stringify(value)));
 for(const [key,doc] of [["MANIFEST_PIN",I.manifest.pin],["AUTHORITY_PIN",I.authority.pin]])ck("current global "+key,JSON.parse(head.match(new RegExp("^"+key+"=(.+)$","m"))[1]),pin(doc));
 const relevantGlobalOld=old.slice(0,old.indexOf("\ndef require")).replaceAll("guard30","guard31").replace("Copy47 saved qualified providers; compile fourteen sources and82 imported public types.","Copy49 saved qualified providers; compile fourteen sources and89 imported public types.").replace(/PLAN_STATUS="[^"]+"/,'PLAN_STATUS="DISABLED_REVIEW_REQUIRED"').replace(/^MANIFEST_PIN=.+$/m,"MANIFEST_PIN="+JSON.stringify(pin(I.manifest.pin))).replace(/^AUTHORITY_PIN=.+$/m,"AUTHORITY_PIN="+JSON.stringify(pin(I.authority.pin)));
 ck("entire current globals declared changes only",head,relevantGlobalOld);
 const marker="    for t in m[\"build_order\"]:"; const slice=s=>s.slice(s.indexOf(marker),s.indexOf('    require(' ,s.indexOf(marker)+marker.length));
 const tail=s=>s.slice(s.indexOf("if __name__"));
 ck("whole module failure and finally tail literal",tail(nf.main),tail(of.main));
 const srcGate=s=>s.slice(s.indexOf('        blockers='),s.indexOf('    dependency_calls='));
 ck("source type disposition loop literal after origin",srcGate(nf.main),srcGate(of.main).replaceAll("ORIGINAL_GUARD30_SOURCE_BUILD","ORIGINAL_GUARD31_SOURCE_BUILD"));
 const positions=["restore_saved_affine(","restore_adopted_guard30(","install_runtime(","invoke_original_guard("].map(s=>nf.main.indexOf(s));
 ck("affine copy then adopted30 then runtime then source order",positions.every((v,i)=>v>=0&&(i===0||v>positions[i-1])));
 for(const literal of ['len(ready)==len(restored)==49','len(saved_restored)==49','34788784','len(native_restored)==24','len(external_restored)==25'])ck("main fixed count "+literal,nf.main.includes(literal));
 for(const literal of ['"guard30_consumption_snapshot":m["guard30_consumption_snapshot"]','"adopted_guard30_descriptor":m["adopted_guard30_descriptor"]','"adopted_guard30_restore_result":adopted30'])ck("main current snapshot "+literal,nf.main.includes(literal));
 ck("all old restoration helper bytes literal",["restore_saved38","restore_adopted_guard25","restore_adopted_guard26","restore_adopted_guard27","restore_adopted_guard28","restore_saved_affine"].every(k=>of[k]===nf[k]));
 ck("whole type/private runtime routines literal",["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","emit_cloud_files"].every(k=>of[k]===nf[k]));
 const w=D("workflow_inverse");ck("workflow full original",w.whole_before_utf8,P("parent_workflow"));ck("workflow full current",w.whole_after_utf8,P("workflow"));
 ck("workflow parent hash",w.before,pin(H.textPin(w.whole_before_utf8)));ck("workflow current hash",w.after,pin(H.textPin(w.whole_after_utf8)));
 ck("workflow controller identity",P("workflow").includes(I.controller.pin.git_blob));ck("temp writer and reader agree",P("workflow").includes("original-guard31-ACTIVATE.json")&&nf.activation_guard.includes("original-guard31-ACTIVATE.json"));
 ck("uppercase controller stage path",nf.activation_guard.includes('CHECKPOINT_ROOT+"/CONTROLLER.py"'));
 ck("no active old temp activation path",!nf.activation_guard.includes("original-guard30-ACTIVATE.json")&&!P("workflow").includes("original-guard30-ACTIVATE.json"));
 ck("disabled authority schema",a.schema,"P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1");ck("disabled authority status",a.status,"DISABLED_REVIEW_REQUIRED");ck("disabled authority not authorized",a.execution_authorized,false);
 ck("template no stage",D("template").stage_commit,null);ck("template current controller",D("template").controller,pin(I.controller.pin));
 ck("interface artifacts exact",Object.entries(inter.artifacts).every(([k,p])=>I[k]&&eq(pin(p),pin(I[k].pin))));
 return {schema:"FRONTIER_GUARD31_WHOLE_BODY_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
