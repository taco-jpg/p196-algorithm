function checkGuard27MainFinalizer(I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p});
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 for(const [name,w]of Object.entries(I)){eq("Whole text identity "+name,H.textPin(w.raw),pin(w.pin));ok("Whole readback "+name,w.readback===true);}
 for(const name of ["main","finalizer"]){
  const V=JSON.parse(I[name+"_inverse"].raw);
  eq(name+" inverse schema",V.schema,"P196_SEQUENTIAL_WHOLE_TEXT_INVERSE_V1");
  eq(name+" before complete identity",H.textPin(V.before_text),V.before);eq(name+" after complete identity",H.textPin(V.after_text),V.after);
  eq(name+" after exact current component",V.after_text,I[name].raw);
  ok(name+" before exact executed parent span",I.parent_controller.raw.includes(V.before_text));
  eq(name+" inverse region count",V.operations.length,name==="main"?18:4);
  let f=V.before_text;
  for(let n=0;n<V.operations.length;n++){const x=V.operations[n];eq(name+" forward region "+n,f.slice(x.before_start_utf16,x.before_start_utf16+x.old_text.length),x.old_text);f=f.slice(0,x.before_start_utf16)+x.new_text+f.slice(x.before_start_utf16+x.old_text.length);}
  eq(name+" complete forward",f,V.after_text);
  let r=V.after_text;
  for(let n=V.operations.length-1;n>=0;n--){const x=V.operations[n];eq(name+" reverse region "+n,r.slice(x.before_start_utf16,x.before_start_utf16+x.new_text.length),x.new_text);r=r.slice(0,x.before_start_utf16)+x.old_text+r.slice(x.before_start_utf16+x.new_text.length);}
  eq(name+" complete reverse",r,V.before_text);
  eq(name+" no author execution",V.execution,0);
 }
 const MV=JSON.parse(I.main_inverse.raw),FV=JSON.parse(I.finalizer_inverse.raw),m=I.main.raw,f=I.finalizer.raw,oldM=MV.before_text,oldF=FV.before_text;
 const block=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
 eq("Whole source/type/disposition gate literal with current origin",block(m,'    for index,target in enumerate(m["build_order"]):','    dependency_calls='),block(oldM,'    for index,target in enumerate(m["build_order"]):','    dependency_calls=').replaceAll("ORIGINAL_GUARD26_SOURCE_BUILD","ORIGINAL_GUARD27_SOURCE_BUILD"));
 eq("Whole exception and finally tail literal",m.slice(m.indexOf('if __name__=="__main__":')),oldM.slice(oldM.indexOf('if __name__=="__main__":')));
 const order=['ready,restored=restore_saved38(m,imports)','adopted25=restore_adopted_guard25(m,imports,ready,restored)','adopted26=restore_adopted_guard26(m,imports,ready,restored)','lean=install_runtime(m)','for index,target in enumerate(m["build_order"]):'];
 ok("All copying before runtime/source entry",order.every((x,n)=>m.indexOf(x)>=0&&(n===0||m.indexOf(x)>m.indexOf(order[n-1]))));
 for(const token of ['len(ready)==len(restored)==40 and len(saved_restored)==40','len(native_restored)==15 and len(external_restored)==25','sum(r["object"]["bytes"] for r in restored)==31143904','len(results)+len(uninvoked)==7','len(type_results)==sum(r["original"]["status"]=="PASS" for r in results)','return 0 if len(results)==7 and all(r["usable_fresh_object"] for r in results) else 1'])ok("Current main count/gate "+token,m.includes(token));
 for(const token of ['"guard26_consumption_snapshot":m["guard26_consumption_snapshot"]','"adopted_guard26_descriptor":m["adopted_guard26_descriptor"]','"adopted_guard26_restore_result":adopted26','"saved_git_objects_copied":40','"new_external_archive_acquisitions":0'])eq("Both batch/cache field "+token,m.split(token).length-1,2);
 for(const token of ['"guard23_snapshot":m["guard23_snapshot"]','"guard24_consumption_snapshot":m["guard24_consumption_snapshot"]','"guard25_consumption_snapshot":m["guard25_consumption_snapshot"]','"adopted_guard25_descriptor":m["adopted_guard25_descriptor"]','"adopted_guard25_restore_result":adopted25'])eq("Literal earlier authority in both outputs "+token,m.split(token).length-1,2);
 eq("Original38 omission/catalogue prefix literal",f.slice(0,f.indexOf("    adopted=None")),oldF.slice(0,oldF.indexOf("    adopted=None")));
 eq("Entire admitted25 finalizer block literal",block(f,"    adopted=None","    adopted26=None"),block(oldF,"    adopted=None","    missing="));
 ok("Old admitted25 result schema retained",f.includes('"P196_GUARD26_ADOPTED_GUARD25_COPY_RESULT_V1"'));
 ok("Added admitted26 result schema bound",f.includes('"P196_GUARD27_ADOPTED_GUARD26_COPY_RESULT_V1"'));
 ok("Finalizer requires both copy gates",f.includes('and adopted is not None and adopted["complete"] and\n            adopted26 is not None and adopted26["complete"]'));
 eq("Both admitted objects require retained/emitted/result",f.split('"complete":retained_new and emitted_new and result_pin is not None').length-1,2);
 eq("Both admitted objects excluded from allowlist",f.split('spec["path"] not in PRIOR_CARRIER_ALLOWLIST').length-1,2);
 eq("Both admitted objects excluded from actual omissions",f.split('spec["path"] not in OMITTED_PRIOR_CLOUD_FILES').length-1,2);
 ok("Missing copy result remains incomplete",f.includes('result_pin=None')&&f.includes('if result_path.is_file():'));
 ok("Current inventory outer schema",f.includes('"P196_GUARD27_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1"'));
 ok("Original38 omission scope unchanged",f.includes('"scope":"PRIOR38_PROVIDER_PAYLOADS_ONLY"'));
 ok("New source/type/object bytes never omitted",f.includes('"new_source_type_object_payloads_omitted":0'));
 eq("Final exact inventory emission tail literal",f.slice(f.indexOf('    evidence=OUT/"control_evidence"')),oldF.slice(oldF.indexOf('    evidence=OUT/"control_evidence"')));
 return {schema:"P196_GUARD27_MAIN_FINALIZER_DISTINCT_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(c=>!c.pass),execution:{controller:0,source:0,provider:0,type:0,original_endpoint:0,ref:0}};
}
