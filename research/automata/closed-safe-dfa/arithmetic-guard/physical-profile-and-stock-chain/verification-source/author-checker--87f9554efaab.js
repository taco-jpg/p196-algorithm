function checkGuard26(i,H){
 const checks=[],ck=(label,p)=>checks.push({label,pass:!!p}),eq=(label,a,b)=>ck(label,H.equal(a,b));
 const J=k=>JSON.parse(i[k].raw),pin3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),at=(x,p)=>p.reduce((a,k)=>a[k],x),omit=(x,keys)=>Object.fromEntries(Object.entries(x).filter(([k])=>!keys.includes(k)));
 const sections=s=>{const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*/gm)];return Object.fromEntries(a.map((x,j)=>[x[1],s.slice(x.index,j+1<a.length?a[j+1].index:s.length).trimEnd()+"\n"]));};
 const cur=sections(i.controller.raw),old=sections(i.old_controller.raw),m=J("manifest"),a=J("authority"),it=J("interface"),sel=J("selection"),ctx=J("context"),oldM=J("old_manifest");
 for(const [k,v]of Object.entries(i))if(v&&typeof v.raw==="string"&&v.pin)eq("Whole text identity "+k,H.textPin(v.raw),v.pin);
 eq("Only new restoration function",Object.keys(cur).filter(k=>!Object.hasOwn(old,k)),["restore_adopted_guard25"]);
 eq("No removed function",Object.keys(old).filter(k=>!Object.hasOwn(cur,k)),[]);
 eq("Only four inherited bodies change",Object.keys(old).filter(k=>cur[k]!==old[k]),["activation_guard","validate_inputs","finalize_prior_cloud_inventory","main"]);
 for(const n of it.immutable_functions)eq("Inherited function literal "+n,cur[n],old[n]);eq("Redirect class literal",cur.SafeRedirect,old.SafeRedirect);
 for(const [name,fn]of [["validation","validate_inputs"],["main","main"],["finalizer","finalize_prior_cloud_inventory"],["helper","restore_saved38"],["addition_helper","restore_adopted_guard25"]])eq("Complete function component "+name,i[name].raw.trimEnd()+"\n",cur[fn]);
 const loop=s=>s.slice(s.indexOf('    for index,target in enumerate'),s.indexOf('    dependency_calls='));
 eq("Source/type disposition gate literal",loop(cur.main),loop(old.main).replaceAll("ORIGINAL_GUARD25_SOURCE_BUILD","ORIGINAL_GUARD26_SOURCE_BUILD"));
 eq("Exception and final emission tail literal",cur.main.slice(cur.main.indexOf('if __name__')),old.main.slice(old.main.indexOf('if __name__')));
 ck("Additive copy before runtime and source entry",cur.main.indexOf("restore_adopted_guard25(")<cur.main.indexOf("lean=install_runtime")&&cur.main.indexOf("restore_saved38(")<cur.main.indexOf("restore_adopted_guard25("));
 for(const name of ["controller","workflow","validation","main","finalizer"]){
  const v=J(name+"_inverse");eq("Inverse current "+name,pin3(v.current),i[name].pin);
  let f=v.previous.text;for(const r of v.operations){ck("Forward region "+name+":"+r.offset_utf16,f.slice(r.offset_utf16,r.offset_utf16+r.before.length)===r.before);f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);}
  eq("Whole forward "+name,f,v.current.text);
  for(const r of v.operations.slice().reverse()){ck("Reverse region "+name+":"+r.offset_utf16,f.slice(r.offset_utf16,r.offset_utf16+r.after.length)===r.after);f=f.slice(0,r.offset_utf16)+r.before+f.slice(r.offset_utf16+r.after.length);}
  eq("Whole reverse "+name,f,v.previous.text);eq("Parent inverse identity "+name,H.textPin(f),v.parent);
 }
 for(const k of ["selection","counts","limits","runtime","prior_descriptor","saved_carrier_catalog","restoration_helper","guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard25_retention","current_consumption_context","source_bundle","public_types","current_dependency_bindings","source_reviews","workflow_path","checkpoint_root","activation_path","global_qualification_policy","owner_freeze"])eq("Authority manifest "+k,a[k],m[k]);
 eq("Selection exact projection",omit(sel,["schema","status"]),omit(m,["schema","selection"]));
 eq("Disabled authority status",a.status,"DISABLED_AWAITING_ROOT_FREEZE");eq("Authority cannot execute",a.execution_authorized,false);
 ck("Disabled controller",i.controller.raw.includes('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"'));
 for(const k of ["controller","authority","manifest","selection","workflow","template"])eq("Interface primary "+k,it.primary[k],i[k].pin);
 for(const k of ["controller","authority","manifest","selection","workflow"])eq("Template "+k,J("template")[k],i[k].pin);eq("Inert template stage",J("template").stage_commit,null);
 for(const k of ["prior_descriptor","saved_carrier_catalog","restoration_helper","guard23_snapshot","guard24_consumption_snapshot","runtime","limits"])eq("Literal parent field "+k,m[k],oldM[k]);
 eq("Global qualification preservation with current cone count",m.global_qualification_policy,oldM.global_qualification_policy.replace("required38-provider","required39-provider"));
 eq("Current count934",ctx.count,934);eq("Previous932",ctx.prior_count,J("old_context").count);eq("Prior full pin",ctx.prior_context,i.old_context.pin);
 const adopted=J("adoption"),batch=J("batch"),cust=J("custody"),inv=J("inventory");
 eq("Actual25 admitted1",adopted.source_and_type_admissions.length,1);eq("Actual25 findings",adopted.findings,[]);
 eq("Entered actual25",ctx.entered_guard25,adopted.consumed);eq("Uninvoked actual25",ctx.guard25_uninvoked,adopted.uninvoked);
 eq("Only two new consumed identities",ctx.excluded_source_ids,J("old_context").excluded_source_ids.concat(adopted.consumed.map(r=>r.source.git_blob)));
 eq("934 distinct",new Set(ctx.excluded_source_ids).size,934);
 eq("Actual entered indices",batch.results.map(r=>r.index),[0,1]);eq("Actual whole statuses",batch.results.map(r=>r.status),["PASS","REJECTED"]);
 eq("Actual full-type entries",batch.imported_type_audit_results.map(r=>r.status),["PASS"]);eq("Five original uninvoked indices",batch.uninvoked.map(r=>r.index),[2,3,4,5,6]);
 eq("Original custody inventory",cust.original_inventory,i.inventory.pin);eq("Exact original run",cust.original_run.run_id,batch.run_id);
 const types=J("types"),oldTypes=J("old_types"),repair=J("repair_api"),g=J("bindings"),bundle=J("source_bundle");
 for(const row of types.rows){
  if(row.source_index===0){const c=at(repair,row.type_contract_path),decl=at(repair,row.source_declaration_path);
   eq("Fresh complete declaration "+row.type_index,decl[row.source_declaration_text_key],row.complete_source_declaration);
   eq("Fresh complete header "+row.type_index,c[row.type_header_key],row.complete_source_header);
   eq("Fresh complete type "+row.type_index,c.complete_type,row.complete_source_type);
   eq("Fresh complete imported example "+row.type_index,c.complete_imported_example,row.complete_imported_example);
  }else{const prior=oldTypes.rows.find(r=>r.module===row.module&&r.type_index===row.type_index);eq("Inherited full type literal "+row.source_index+":"+row.type_index,row,{...prior,source_index:row.source_index});}
 }
 eq("Six exact type counts",m.build_order.map(t=>t.public_type_count),[8,24,18,9,6,13]);
 eq("Six exact audit counts",m.build_order.map(t=>t.audits.length),[3,4,4,4,5,11]);
 eq("Full78 type table",types.rows.length,78);eq("Source bytes76964",bundle.rows.reduce((n,r)=>n+r.source.bytes,0),76964);eq("Driver bytes28990",bundle.rows.reduce((n,r)=>n+r.driver.source.bytes,0),28990);
 ck("No selected consumed source",m.build_order.every(t=>!ctx.excluded_source_ids.includes(t.source.git_blob)));
 eq("Accepted RunPairing only provider",g.providers.filter(r=>r.module==="P196.CarrySwitchRunPairing").length,1);
 ck("RunPairing absent fresh selection",m.build_order.every(t=>t.module!=="P196.CarrySwitchRunPairing"));
 eq("Current additive original adoption",J("addition_descriptor").authorities.adoption,i.adoption.pin);
 eq("Original38 omission catalogue",J("catalogue").rows.length,38);
 ck("New saved object outside omission allowlist",!J("catalogue").rows.some(r=>r.path===m.adopted_guard25_retention.path));
 ck("Saved1 before source loop",cur.main.indexOf("adopted25=restore_adopted_guard25")<cur.main.indexOf("for index,target"));
 ck("Final inventory separately requires retained emitted copied1",cur.finalize_prior_cloud_inventory.includes('adopted["complete"]')&&cur.finalize_prior_cloud_inventory.includes('"adopted_guard25_saved_object":adopted'));
 guard26ProvidersAndIntake({input:i,H,ck,eq,P:J,omit});
 const failures=checks.filter(c=>!c.pass);
 return{schema:"P196_GUARD26_AUTHOR_STATIC_CHECKS_V1",status:failures.length?"FINDINGS":"CLOSED_STATIC_AUTHOR",comparisons:checks.length,findings:failures.length,checks,failures,execution:{controller:0,helper:0,lean_source:0,driver:0,provider:0,original_endpoint:0,archive:0,refs:0}};
}
function guard26ProvidersAndIntake(z){
 const {input,H,ck,eq,P,omit}=z,m=P("manifest"),d=P("descriptor"),cat=P("catalogue"),graph=P("bindings"),bundle=P("source_bundle"),oldBundle=P("old_bundle"),types=P("types");
 eq("catalogue row count",cat.rows.length,38);eq("descriptor row count",d.saved_git_providers.length,38);
 eq("Prior38 provider graph literal",graph.providers.slice(0,38),P("old_graph").providers);
 eq("provider selected current",graph.selected,m.build_order.map(t=>({index:t.index,module:t.module,source:t.source,imports:t.imports})));
 const seen=new Set(["Std","Lean"]),all=new Map([...graph.providers,...graph.selected].map(r=>[r.module,r]));
 const ap=P("addition_descriptor").provider;
 for(const r of graph.providers){
  if(r.module===ap.module){for(const k of ["module","source","object","imports","kind"])eq("Adopted provider "+k,r[k],ap[k]);ck("Adopted provider topological",r.imports.every(x=>seen.has(x)));seen.add(r.module);continue;}
  ck("provider topological imports "+r.module,r.imports.every(x=>seen.has(x)));
  const dr=d.saved_git_providers.find(x=>x.module===r.module),cr=cat.rows.find(x=>x.module===r.module);
  for(const k of ["source","object","imports"])eq("provider descriptor "+k+" "+r.module,r[k],dr[k]);
  eq("provider catalogue "+r.module,omit(r,["transport_kind"]),Object.fromEntries(["module","source","object","imports","kind"].map(k=>[k,cr[k]])));
  seen.add(r.module);
 }
 for(let i=0;i<m.build_order.length;i++){
  const t=m.build_order[i],r=bundle.rows[i],text=r.full_source,driver=r.full_driver,tm=types.modules[i],tr=types.rows.filter(x=>x.source_index===i);
  eq("bundle source identity "+i,H.textPin(text),t.source);eq("bundle driver identity "+i,H.textPin(driver),t.public_type_audit.source);
  eq("bundle target source "+i,r.source,t.source);eq("bundle driver descriptor "+i,r.driver,t.public_type_audit);
  eq("source imports "+i,[...text.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)),t.imports);
  ck("selected topological imports "+i,t.imports.every(x=>seen.has(x)));ck("selected no duplicate "+i,!seen.has(t.module));seen.add(t.module);
  const labels=text.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),dl=driver.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14));
  eq("source literal label names "+i,labels,t.literal_ordered_audits);eq("driver literal names "+i,dl,t.public_type_audit.literal_ordered_audits);
  ck("source label qualification "+i,labels.every((x,j)=>x===t.audits[j]||t.audit_namespace+"."+x===t.audits[j]));
  ck("driver label qualification "+i,dl.every((x,j)=>x===t.audits[j]||t.audit_namespace+"."+x===t.audits[j]));
  eq("example count "+i,[...driver.matchAll(/^example\b/gm)].length,t.public_type_count);
  eq("type module source "+i,tm.source,t.source);eq("type module driver "+i,tm.driver,t.public_type_audit.source);
  eq("type module API "+i,tm.api,t.author_api);eq("type module driver API "+i,tm.type_api,t.driver_authority.api);
  eq("type count "+i,tr.length,t.public_type_count);
  for(const row of tr){
   eq("full header slice "+i+":"+row.type_index,text.slice(row.source_header_start_utf16,row.source_header_end_utf16),row.complete_source_header);
   eq("full example slice "+i+":"+row.type_index,driver.slice(row.driver_example_start_utf16,row.driver_example_end_utf16),row.complete_imported_example);
   eq("header identity "+i+":"+row.type_index,H.textPin(row.complete_source_header),row.source_header_identity);
   eq("example identity "+i+":"+row.type_index,H.textPin(row.complete_imported_example),row.imported_example_identity);
  }
  if(i)eq("Other complete source/driver literal "+i,r,{...oldBundle.rows[i+1],index:i});
 }
 const reached=new Set();function visit(name){if(["Std","Lean"].includes(name)||reached.has(name))return;ck("closure present "+name,all.has(name));if(!all.has(name))return;reached.add(name);for(const n of all.get(name).imports)visit(n);}
 for(const t of m.build_order)visit(t.module);
 eq("necessary45 cone",reached.size,45);eq("no extra module",[...reached].sort(),[...all.keys()].sort());
 eq("Provider count39",graph.providers.length,39);eq("provider bytes",graph.providers.reduce((n,r)=>n+r.object.bytes,0),30611144);
 eq("Native/external14/25",[graph.providers.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length,graph.providers.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length],[14,25]);
}
