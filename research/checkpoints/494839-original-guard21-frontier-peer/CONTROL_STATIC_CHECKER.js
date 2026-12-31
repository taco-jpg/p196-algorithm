function reviewGuard21Controls(x,H){
 const checks=[],ok=(label,pass)=>checks.push({label,pass:!!pass}),canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}",eq=(a,b)=>canon(a)===canon(b),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const parts=s=>{const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)/gm)],e=s.indexOf("\nif __name__");return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:e)]));};
 const old=x.parent.raw,cur=x.controller.raw,b=parts(old),c=parts(cur),I=x.interface.doc,M=x.manifest.doc,A=x.authority.doc,S=x.selection.doc,D=x.descriptor.doc,V=x.validation.raw,N=x.main.raw,F=x.finalizer.raw;
 for(const [k,w]of Object.entries(x))if(w&&typeof w.raw==="string"&&w.pin)ok(k+" UTF8 byte/Git/SHA identity",eq(H.textPin(w.raw),pin(w.pin)));
 function inverse(label,d,pre,post){
  ok(label+" exact whole before",d.before_source===pre);ok(label+" exact whole after",d.after_source===post);
  ok(label+" parent pin",eq(H.textPin(pre),pin(d.parent)));ok(label+" current pin",eq(H.textPin(post),pin(d.current)));
  let s=pre;
  for(let i=0;i<d.operations.length;i++){const o=d.operations[i];ok(label+" region"+i+" valid offset",Number.isInteger(o.offset)&&o.offset>=0&&o.offset+o.before.length<=s.length);ok(label+" region"+i+" exact old text",s.slice(o.offset,o.offset+o.before.length)===o.before);s=s.slice(0,o.offset)+o.after+s.slice(o.offset+o.before.length);}
  ok(label+" full forward equality",s===post);
  for(let i=d.operations.length-1;i>=0;i--){const o=d.operations[i];ok(label+" region"+i+" exact reverse text",s.slice(o.offset,o.offset+o.after.length)===o.after);s=s.slice(0,o.offset)+o.before+s.slice(o.offset+o.after.length);}
  ok(label+" full reverse equality",s===pre);
 }
 inverse("whole20to21",x.controller_inverse.doc,old,cur);
 for(const[k,n]of [["validation","validate_inputs"],["main","main"],["finalizer","finalize_prior_cloud_inventory"]]){
  const w=x[k],d=x[k+"_inverse"].doc;inverse(k,d,d.before_source,w.raw);
  ok(k+" actual old function",b[n].startsWith(d.before_source)&&b[n].slice(d.before_source.length).trim()==="");
  ok(k+" exact embedded current function",c[n].startsWith(w.raw)&&c[n].slice(w.raw.length).trim()==="");
  ok(k+" parent controller",eq(d.parent_controller,pin(x.parent.pin)));ok(k+" interface component",eq(I.components[n],pin(w.pin)));
  ok(k+" interface inverse",eq(I.component_inverses[k],pin(x[k+"_inverse"].pin)));
 }
 ok("exact top-level function/class set",eq(Object.keys(c),Object.keys(b).map(n=>n==="restore_guard19_subset"?"restore_guard20_subset":n)));
 const changed=new Set(["activation_guard","validate_inputs","restore_guard20_subset","finalize_prior_cloud_inventory","main"]);
 for(const n of Object.keys(c))if(!changed.has(n))ok("literal inherited "+n,c[n]===b[n]);
 ok("activation path is sole guard edit",c.activation_guard===b.activation_guard.replace("original-guard20-ACTIVATE.json","original-guard21-ACTIVATE.json"));
 ok("closed restoration exact embedded function",c.restore_guard20_subset.startsWith(x.restorer.raw)&&c.restore_guard20_subset.slice(x.restorer.raw.length).trim()==="");
 ok("closed restoration inverse pin",eq(x.controller_inverse.doc.restoration_inverse,pin(x.restorer_inverse.pin)));
 const tail=s=>s.slice(s.indexOf("\nif __name__"));
 ok("whole failure/finally tail literal",tail(old)===tail(cur));
 ok("one main entry",cur.match(/^if __name__=="__main__":$/gm)?.length===1);
 ok("disabled controller",cur.includes('PLAN_STATUS="DISABLED_PREPARATION"'));
 ok("disabled authority",A.status==="DISABLED_PREPARATION"&&A.execution_authorized===false);
 for(const[k,n]of [["manifest","MANIFEST_PIN"],["authority","AUTHORITY_PIN"]])ok("exact "+n,eq(JSON.parse(cur.match(new RegExp("^"+n+"=(.+)$","m"))[1]),pin(x[k].pin)));
 ok("task header",cur.includes("TASK="+JSON.stringify(M.task))&&M.task===A.task);
 ok("workflow header",cur.includes("WORKFLOW_PATH="+JSON.stringify(M.workflow_path)));
 ok("checkpoint header",cur.includes("CHECKPOINT_ROOT="+JSON.stringify(M.checkpoint_root)));
 ok("official SDK module tuple literal",cur.match(/^OFFICIAL_SDK_MODULES=.*$/m)[0]===old.match(/^OFFICIAL_SDK_MODULES=.*$/m)[0]);
 ok("runtime inherited exactly",eq(M.runtime,x.parent_manifest.doc.runtime));
 ok("limits inherited exactly",eq(M.limits,x.parent_manifest.doc.limits)&&eq(M.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 for(const[k,v]of Object.entries({restored_qualified_objects:24,native_qualified_objects:22,external_original_objects:2,restored_object_bytes:29846296,native_object_bytes:29374472,external_object_bytes:471824,external_new_full_public_type_credit:0,dependency_cache_sources:0,new_guard_sources:4,source_processes_max:4,source_bytes:30192,total_source_ordered_axioms:18,new_public_types:26,imported_type_audits_max:4,driver_bytes:14762,bounded_computational_sources:0,quarantined_objects:0,quarantined_type_audits:0,old_source_or_type_replays:0}))ok("fixed count "+k,M.counts[k]===v);
 for(const k of ["selection","counts","limits","guard20_snapshot","restoration_helper","current_consumption_context","source_bundle","public_types","current_dependency_bindings","source_reviews","prior_carrier_catalog","current_owner_overlay","workflow_path","activation_path"])ok("authority exact "+k,eq(M[k],A[k]));
 ok("selection complete equality",eq(Object.fromEntries(Object.entries(S).filter(([k])=>!["schema","status"].includes(k))),Object.fromEntries(Object.entries(M).filter(([k])=>!["schema","selection"].includes(k)))));
 for(const[k,v]of Object.entries({controller:"controller",workflow:"workflow",authority:"authority",manifest:"manifest",selection:"selection",activation_template:"template",restoration_helper:"restorer",prior_carrier_catalog:"catalogue",source_bundle:"bundle",public_types:"types",dependency_graph:"graph",current_owner_overlay:"owner",nonreentry_context:"consumption",controller_inverse:"controller_inverse",workflow_inverse:"workflow_inverse",guard20_snapshot:"descriptor"}))ok("interface exact "+k,eq(I[k],pin(x[v].pin)));
 const T=x.template.doc;ok("inert activation template",T.status==="DISABLED_TEMPLATE_NOT_AN_ACTIVATION"&&T.stage_commit===null&&T.automatic_retry_allowed===false);
 for(const k of ["controller","authority","manifest","selection","workflow"])ok("template "+k,eq(T[k],pin(x[k].pin)));
 const required={
  validation:[
   ['exact921 distinct consumed source ids','len(set(consumed["excluded_source_ids"]))==921'],
   ['all six actual20 entries','["PASS","PASS","REJECTED","REJECTED","PASS","PASS"]'],
   ['actual source process witness','started["new_guard_source_compiler_invocations"]==1'],
   ['fresh source identities absent ledger','not set(ids).intersection(consumed["excluded_source_ids"])'],
   ['all source/driver whole bytes bound','row["full_driver"].encode("utf-8")==driver_raw'],
   ['mandatory imported audit mapping','m["public_type_audits_by_module"]=={t["module"]:t["public_type_audit"] for t in targets}'],
   ['all public declarations covered','len(contracts)==len(declarations)==t["public_type_count"]==tm["public_type_count"]'],
   ['complete public type contract','contract["complete_source_type"]==declaration["full_type"]'],
   ['exact necessary dependency closure','reached==set(all_rows) and len(reached)==28']
  ],main:[
   ['empty isolated cache','imports.mkdir(exist_ok=False)'],
   ['only current24 restorer','ready,restored=restore_guard20_subset(m,imports)'],
   ['only fresh manifest iteration','for index,target in enumerate(m["build_order"]):'],
   ['blocked import exits before process','uninvoked.append(row);continue'],
   ['dependency bytes checked','ready[name]["object"],"Unchanged exact dependency "+name'],
   ['unready initial qualification','"usable_fresh_object":False'],
   ['source PASS required','if receipt["status"]=="PASS":'],
   ['same candidate after type audit','check(dest.read_bytes(),receipt["candidate_object"],"Object unchanged by imported-type audit")'],
   ['type failure removes object','final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'],
   ['ready only after final PASS','if final["status"]=="PASS":\n                final["usable_fresh_object"]=True'],
   ['current source provenance','"origin":"ORIGINAL_GUARD21_SOURCE_BUILD"'],
   ['four complete source dispositions','len(results)+len(uninvoked)==4'],
   ['zero old compiler entry','dependency_calls==0'],
   ['one type audit per source PASS','len(type_results)==sum(r["original"]["status"]=="PASS" for r in results)'],
   ['exit requires all four usable','return 0 if len(results)==4 and all(r["usable_fresh_object"] for r in results) else 1'],
   ['new admissions separate from prior rows','"rows":[],"verified_new_guard_objects"'],
   ['global qualification unchanged','"global_prior_qualification_scope_unchanged":True'],
   ['exact inherited omissions','"omitted_available_current":21,"historical_qualified_omissions_retained":48'],
   ['no passed type reentry','"prior_passed_type_audit_reexecutions":0'],
   ['no original endpoint/archive','"old_original_endpoint_requests":0,"old_archive_downloads":0']
  ],finalizer:[
   ['only allowlisted prior paths','PRIOR_CARRIER_ALLOWLIST[name]==pin and name not in EMITTED_CLOUD_FILES'],
   ['artifact bytes retained','require(path.is_file(),"Omitted payload remains in the uploaded artifact")'],
   ['retained exact bytes rehashed','check(path.read_bytes(),pin,"Final retained prior payload "+name)'],
   ['catalogue fully emitted','require("prior_object_carriers/CARRIER_CATALOG.json" in EMITTED_CLOUD_FILES'],
   ['incomplete missing inventory retained','"complete":PRIOR_CARRIER_CATALOG_PIN is not None and not missing'],
   ['no fresh cloud omission','"new_source_type_object_payloads_omitted":0'],
   ['current inventory schema','P196_GUARD21_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1'],
   ['final inventory copied to cloud evidence','shutil.copyfile(OUT/"CLOUD_CARRIER_INVENTORY.json",evidence/"CLOUD_CARRIER_INVENTORY.json")']
  ]};
 for(const[k,rows]of Object.entries(required))for(const[label,s]of rows)ok(k+" "+label,x[k].raw.includes(s));
 ok("NAME-only extraction retained twice",V.split('[x.removeprefix("#print axioms ")').length-1===2);
 ok("qualified or local name accepted twice",V.split('cmd==name.removeprefix(t["audit_namespace"]+".")').length-1===2);
 ok("restore before runtime then source",N.indexOf("restore_guard20_subset(")<N.indexOf("install_runtime(")&&N.indexOf("install_runtime(")<N.indexOf("invoke_original_guard("));
 ok("type audit before readiness",N.indexOf("audit=import_type_audit(")<N.indexOf('final["usable_fresh_object"]=True'));
 ok("no stale fresh-source provenance",!N.includes("ORIGINAL_GUARD20_SOURCE_BUILD"));
 ok("whole failure path markers preserved",tail(cur).includes('"consumed_markers":consumed,"confirmed_process_starts":starts'));
 ok("all directories emitted before inventory finalization",tail(cur).indexOf("if folder.is_dir(): emit_cloud_files(folder)")<tail(cur).indexOf("finalize_prior_cloud_inventory()"));
 for(let i=0;i<M.build_order.length;i++){const t=M.build_order[i],d=t.public_type_audit;ok("target"+i+" role",t.role==="new_guard_source"&&t.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE");ok("target"+i+" mandatory audit",eq(M.public_type_audits_by_module[t.module],d)&&eq(M.new_source_public_type_audits[i],d));ok("target"+i+" not restored",!D.rows.some(p=>p.module===t.module));ok("target"+i+" full types/audits",d.public_type_count===t.public_type_count&&eq(d.audits,t.audits));}
 ok("RunOutput depends on fresh TwoAnchor",M.build_order[3].imports.includes(M.build_order[2].module));
 ok("no old role or held replay",A.dependency_cache_rebuild_authorized===false&&A.dependency_cache_source_ids.length===0&&M.counts.quarantined_type_audits===0);
 return{schema:"P196_GUARD21_WHOLE_CONTROL_INDEPENDENT_STATIC_CHECKS_V1",scope:"Pure static text/hash/data review only. No controller/helper/source/provider/type evaluation.",comparisons:checks.length,failures:checks.filter(r=>!r.pass),checks};
}
