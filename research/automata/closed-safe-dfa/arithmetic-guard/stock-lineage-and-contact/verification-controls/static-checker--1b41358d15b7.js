function checkGuard31(I,H) {
  const checks=[];
  function eq(label,a,b){const ok=H.equal(a,b);checks.push({label,ok});}
  function yes(label,v){eq(label,!!v,true);}
  const p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const at=(a,p)=>p.reduce((v,k)=>v[k],a);
  for(const [name,entry] of Object.entries(I.raws))eq("Immutable "+name,H.textPin(entry.raw),entry.pin);
  const m=I.manifest,a=I.authority,s=I.selection,ts=m.build_order;
  eq("fixed14 source count",ts.length,14);
  eq("authority fixed schema",a.schema,"P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1");
  eq("disabled authority",a.status,"DISABLED_REVIEW_REQUIRED");eq("no authorization",a.execution_authorized,false);
  eq("disabled controller",I.controller.includes('PLAN_STATUS="DISABLED_REVIEW_REQUIRED"'),true);
  eq("selection manifest identity",Object.fromEntries(Object.entries(s).filter(([k])=>!["schema","status"].includes(k))),Object.fromEntries(Object.entries(m).filter(([k])=>!["schema","selection"].includes(k))));
  for(const k of I.shared)eq("literal authority "+k,m[k],a[k]);
  eq("source0 Growth",ts[0].source.git_blob,"01f1ae453fe5e3e0a30991e4ea6fe6b9ee001665");
  eq("source1 Lineage",ts[1].source.git_blob,"6eed976d2b7b75ddeecbe205804421a3130d3970");
  eq("source12 Stratum",ts[12].source.git_blob,"6fe2f84407e68f48c24c40171283d475fad41be4");
  eq("source13 corrected Candidate",ts[13].source.git_blob,"16e73c00d2fad2877c06087032ca9dec13626a8d");
  eq("exact type counts",ts.map(t=>t.public_type_count),[13,15,6,7,2,6,5,3,2,2,3,3,6,16]);
  eq("exact audit counts",ts.map(t=>t.audits.length),[11,11,5,4,2,6,4,3,2,2,3,3,3,7]);
  eq("source bytes",ts.reduce((n,t)=>n+t.source.bytes,0),213148);
  eq("driver bytes",ts.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),78858);
  eq("type total",I.types.rows.length,89);eq("audit total",ts.reduce((n,t)=>n+t.audits.length,0),66);
  eq("current context count",I.context.count,945);eq("prior context count",I.context.prior_count,941);
  eq("entered exactly4",I.context.entered_guard30.map(x=>x.index),[0,1,2,3]);
  eq("actual partition",I.batch.results.map(x=>x.status),["PASS","PASS","REJECTED","REJECTED"]);
  eq("admissions exactly2",I.adoption.source_and_type_admissions.map(x=>x.index),[0,1]);
  eq("actual consumed marker rows",I.context.entered_guard30,I.adoption.consumed);
  eq("no duplicate consumed identities",new Set(I.context.excluded_source_ids).size,945);
  yes("all current sources fresh",ts.every(t=>!I.context.excluded_source_ids.includes(t.source.git_blob)));
  eq("ten old uninvoked",I.context.guard30_uninvoked.map(x=>x.source.git_blob),ts.slice(2,12).map(t=>t.source.git_blob));
  eq("all original47 provider rows unchanged",I.graph.providers.slice(0,47),I.priorGraph.providers);
  eq("two exact new provider rows",I.graph.providers.slice(47).map(r=>({module:r.module,source:r.source,object:r.object,imports:r.imports,kind:r.kind})),I.copyDescriptor.providers.map(r=>({module:r.module,source:r.source,object:r.object,imports:r.imports,kind:r.kind})));
  eq("prior scope unchanged",I.owner.current_owners.slice(0,47),I.priorOwner.current_owners.slice(0,47));
  eq("new provider count",I.graph.providers.length,49);
  eq("new object bytes",I.copyDescriptor.providers.reduce((n,r)=>n+r.object.bytes,0),536560);
  eq("all provider bytes",I.graph.providers.reduce((n,r)=>n+r.object.bytes,0),34788784);
  eq("external25 scope count",I.graph.providers.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length,25);
  eq("native/affine24 count",I.graph.providers.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length,24);
  eq("old38 omission count",I.interface.actual_result_contract.omitted_prior_payloads,38);
  eq("all11 additional objects emitted",I.interface.actual_result_contract.fully_emitted_saved_objects,11);
  eq("all11 emitted bytes",I.interface.actual_result_contract.fully_emitted_saved_object_bytes,5111344);
  const seen=new Set(["Std","Lean"]);
  for(const r of [...I.graph.providers,...I.graph.selected]){yes("topological "+r.module,!seen.has(r.module)&&r.imports.every(x=>seen.has(x)));seen.add(r.module);}
  const by=new Map([...I.graph.providers,...I.graph.selected].map(r=>[r.module,r])),reached=new Set();
  function visit(n){if(["Std","Lean"].includes(n)||reached.has(n))return;const r=by.get(n);if(!r)throw Error("missing "+n);reached.add(n);r.imports.forEach(visit);}
  ts.forEach(t=>visit(t.module));eq("exact required63 closure",reached.size,63);
  eq("module order",I.graph.module_order,[...I.graph.providers,...I.graph.selected].map(r=>r.module));
  for(const [label,i] of [["growth",0],["lineage",1],["stratum",12],["candidate",13]]){
    const api=I.currentAPIs[label],peer=I.currentPeers[label],t=ts[i],br=I.bundle.rows[i];
    eq(label+" source",p3(api.subject.source),t.source);
    eq(label+" closed peer source",p3(peer.subject.source),t.source);
    eq(label+" closed peer driver",p3(peer.subject.driver),t.public_type_audit.source);
    eq(label+" peer status",peer.status,t.source_authority_binding.peer_status);
    eq(label+" API driver path",p3(at(api,t.driver_authority.api_driver_path)),t.public_type_audit.source);
    eq(label+" API driver text",at(api,t.driver_authority.api_driver_text_path),br.full_driver);
    const ds=api.own_declarations.filter(d=>d.visibility==="public"),rows=I.types.rows.filter(r=>r.source_index===i);
    eq(label+" public order",ds.map(d=>d.qualified_name),rows.map(r=>r.qualified_name));
    for(const r of rows){
      const d=at(api,r.source_declaration_path),typed=at(api,r.type_contract_path);
      eq(r.qualified_name+" declaration",d.full_declaration,r.complete_source_declaration);
      eq(r.qualified_name+" literal header",typed[r.type_header_key],r.complete_source_header);
      eq(r.qualified_name+" complete type",typed.full_type??typed.complete_type??typed.complete_source_type,r.complete_source_type);
      eq(r.qualified_name+" complete example",typed.imported_example??typed.complete_imported_example??typed.full_example??typed.full_imported_example,r.complete_imported_example);
      eq(r.qualified_name+" source extent",br.full_source.slice(r.source_header_start_utf16,r.source_header_end_utf16),r.complete_source_header);
      eq(r.qualified_name+" driver extent",br.full_driver.slice(r.driver_example_start_utf16,r.driver_example_end_utf16),r.complete_imported_example);
      eq(r.qualified_name+" header identity",H.textPin(r.complete_source_header),r.source_header_identity);
      eq(r.qualified_name+" example identity",H.textPin(r.complete_imported_example),r.imported_example_identity);
    }
    eq(label+" full driver examples",(br.full_driver.match(/^example\b/gm)||[]).length,t.public_type_count);
    eq(label+" audits",br.full_source.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),t.literal_ordered_audits);
  }
  for(let i=2;i<12;i++){
    const now=I.bundle.rows[i],old=I.priorBundle.rows[i+2];
    eq(now.module+" unchanged source",now.full_source,old.full_source);
    eq(now.module+" unchanged driver",now.full_driver,old.full_driver);
    eq(now.module+" unchanged full types",I.types.rows.filter(r=>r.source_index===i),I.priorTypes.rows.filter(r=>r.source_index===i+2).map(r=>({...r,source_index:i})));
  }
  const functionNames=["restore_saved38","restore_adopted_guard25","restore_adopted_guard26","restore_adopted_guard27","restore_adopted_guard28","restore_saved_affine","invoke_original_guard","import_type_audit","install_fresh_object","install_runtime"];
  function body(text,name){const start=text.indexOf("def "+name+"(");if(start<0)throw Error(name);const end=text.indexOf("\ndef ",start+1);return text.slice(start,end<0?text.length:end);}
  for(const n of functionNames)eq("literal inherited "+n,body(I.controller,n),body(I.priorController,n));
  yes("new helper literal",I.controller.includes(I.copyHelper));
  yes("new helper precedes main",I.controller.indexOf("def restore_adopted_guard30(")<I.controller.indexOf("def main("));
  eq("source/type loop literal",I.main.slice(I.main.indexOf("    for index,target"),I.main.indexOf("    dependency_calls")),I.priorMain.slice(I.priorMain.indexOf("    for index,target"),I.priorMain.indexOf("    dependency_calls")).replaceAll("ORIGINAL_GUARD30_SOURCE_BUILD","ORIGINAL_GUARD31_SOURCE_BUILD"));
  yes("current temp writer",I.workflow.includes('root/"original-guard31-ACTIVATE.json"'));
  yes("current temp reader",I.controller.includes('/"original-guard31-ACTIVATE.json"'));
  yes("uppercase staged controller",I.controller.includes('CHECKPOINT_ROOT+"/CONTROLLER.py"'));
  eq("bootstrap source logic",I.workflow.replace(/^          CONTROLLER_PIN=.*$/m,"          CONTROLLER_PIN=PIN"),I.priorWorkflow.replaceAll("guard30","guard31").replaceAll("with47 copied providers","with49 copied providers").replaceAll("Copy47 saved qualified providers","Copy49 saved qualified providers").replaceAll("audit82 types","audit89 types").replace(/^          CONTROLLER_PIN=.*$/m,"          CONTROLLER_PIN=PIN"));
  yes("fixed authority schema predicate",I.controller.includes('a["schema"]=="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1"'));
  eq("controller whole inverse before",I.controllerInverse.whole_before_utf8,I.priorController);
  eq("controller original inverse historical after",I.controllerInverse.whole_after_utf8,I.historicalController);
  eq("workflow whole inverse before",I.workflowInverse.whole_before_utf8,I.priorWorkflow);
  eq("workflow original inverse historical after",I.workflowInverse.whole_after_utf8,I.historicalWorkflow);
  eq("manifest pin in controller",JSON.parse(I.controller.match(/^MANIFEST_PIN=(.*)$/m)[1]),I.interface.artifacts.manifest);
  eq("authority pin in controller",JSON.parse(I.controller.match(/^AUTHORITY_PIN=(.*)$/m)[1]),I.interface.artifacts.authority);
  eq("controller pin in workflow",JSON.parse(I.workflow.match(/^          CONTROLLER_PIN=(.*)$/m)[1]),I.interface.artifacts.controller);
  for(const [k,n] of [["new_sources",14],["new_source_bytes",213148],["new_full_public_types",89],["new_ordered_source_audits",66],["providers_to_copy",49],["saved_git_providers_to_copy",49],["native_providers_to_copy",24],["provider_object_bytes",34788784],["excluded_previously_entered_or_qualified_source_ids",945]])yes("actual INPUTS_VERIFIED "+k,I.validate.includes('"'+k+'":'+n));

  for(let i=0;i<ts.length;i++){
    const t=ts[i],br=I.bundle.rows[i],tm=I.types.modules[i];
    yes(t.module+" audit names are strings",t.audits.every(n=>typeof n==="string"));
    eq(t.module+" driver audit names",t.public_type_audit.audits,t.audits);
    eq(t.module+" bundle audit names",br.driver.audits,t.audits);
    eq(t.module+" type audit names",tm.ordered_qualified_audits,t.audits);
    eq(t.module+" by-module audit names",m.public_type_audits_by_module[t.module].audits,t.audits);
    eq(t.module+" selection audit names",s.build_order[i].audits,t.audits);
    eq(t.module+" all source text unchanged by correction",br.full_source,I.historicalBundle.rows[i].full_source);
    eq(t.module+" all driver text unchanged by correction",br.full_driver,I.historicalBundle.rows[i].full_driver);
  }
  eq("Lineage exact qualified-name projection",ts[1].audits,I.currentAPIs.lineage.ordered_audits.map(r=>r.qualified_name));
  eq("all complete type rows unchanged by audit correction",I.types.rows,I.historicalTypesRows);
  eq("validator byte-literal after audit correction",I.validate,I.validatorBefore);
  eq("eight audit arrays corrected",I.auditCorrection.documents.flatMap(d=>(d.edits||[]).filter(e=>typeof e.before==="object"&&e.before!==null&&typeof e.after==="string")).length,88);
  for(const d of I.auditCorrection.documents){
    const pair=I.correctionInputs[d.name];
    eq("correction before "+d.name,H.textPin(pair.before),d.before);
    eq("correction after "+d.name,H.textPin(pair.after),d.after);
    if(d.edits){
      const f=JSON.parse(pair.before),r=JSON.parse(pair.after);
      for(const e of d.edits){
        eq("forward old "+d.name+"."+e.path.join("."),at(f,e.path),e.before);
        const parent=at(f,e.path.slice(0,-1));parent[e.path[e.path.length-1]]=e.after;
      }
      for(const e of [...d.edits].reverse()){
        eq("reverse new "+d.name+"."+e.path.join("."),at(r,e.path),e.after);
        const parent=at(r,e.path.slice(0,-1));parent[e.path[e.path.length-1]]=e.before;
      }
      eq("whole correction forward "+d.name,JSON.stringify(f,null,2)+"\n",pair.after);
      eq("whole correction reverse "+d.name,JSON.stringify(r,null,2)+"\n",pair.before);
    }else{
      eq("whole correction before text "+d.name,d.complete_before_utf8,pair.before);
      eq("whole correction after text "+d.name,d.complete_after_utf8,pair.after);
    }
  }
  eq("controller correction only two pinned constants",I.controller.replace(/^MANIFEST_PIN=.*$/m,I.historicalController.match(/^MANIFEST_PIN=.*$/m)[0]).replace(/^AUTHORITY_PIN=.*$/m,I.historicalController.match(/^AUTHORITY_PIN=.*$/m)[0]),I.historicalController);
  eq("workflow correction only controller pin",I.workflow.replace(/^          CONTROLLER_PIN=.*$/m,I.historicalWorkflow.match(/^          CONTROLLER_PIN=.*$/m)[0]),I.historicalWorkflow);
  const findings=checks.filter(c=>!c.ok);
  return {schema:"P196_GUARD31_CORRECTED_AUTHOR_STATIC_CHECKS_V2",status:findings.length?"FINDINGS":"PASS_STATIC_ONLY",comparisons:checks.length,findings,checks,execution:{controller:0,provider:0,source:0,type:0,original_endpoints:0,refs:0}};
}
