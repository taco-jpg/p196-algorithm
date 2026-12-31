function guard25ReviewState(input,H){
 const checks=[],ck=(label,pass)=>checks.push({label,pass:!!pass}),eq=(label,x,y)=>ck(label,H.equal(x,y));
 const P=k=>JSON.parse(input[k].raw),pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const omit=(o,ks)=>Object.fromEntries(Object.entries(o).filter(([k])=>!ks.includes(k)));
 const at=(o,path)=>path.reduce((a,k)=>a[k],o),clone=o=>JSON.parse(JSON.stringify(o));
 function sections(s){const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*/gm)];return Object.fromEntries(ms.map((x,i)=>[x[1],s.slice(x.index,i+1<ms.length?ms[i+1].index:s.length).trimEnd()+"\n"]));}
 return {input,H,checks,ck,eq,P,pin,omit,at,clone,cur:sections(input.controller.raw),old:sections(input.parent_controller.raw)};
}
function guard25CodeAndInverses(z){
 const {input,H,checks,ck,eq,P,pin,omit,at,clone,cur,old}=z,it=P("current_interface");
 for(const [k,v] of Object.entries(input))if(v&&typeof v.raw==="string"&&v.pin)eq("text identity "+k,H.textPin(v.raw),v.pin);
 eq("whole function inventory unchanged",Object.keys(cur),Object.keys(old));
 eq("only four existing functions change",Object.keys(cur).filter(k=>cur[k]!==old[k]),["activation_guard","validate_inputs","finalize_prior_cloud_inventory","main"]);
 for(const name of it.immutable_functions)eq("literal inherited function "+name,cur[name],old[name]);
 eq("redirect authorization stripping literal",cur.SafeRedirect,old.SafeRedirect);
 for(const [key,name] of [["main","main"],["validation","validate_inputs"],["finalizer","finalize_prior_cloud_inventory"],["helper","restore_saved38"]]){
  ck("complete section embedded "+key,input.controller.raw.includes(input[key].raw));
  if(key!=="main")eq("whole section isolated "+key,cur[name].trimEnd(),input[key].raw.trimEnd());
 }
 eq("activation gate only local filename",cur.activation_guard,old.activation_guard.replaceAll("original-guard24-ACTIVATE.json","original-guard25-ACTIVATE.json"));
 eq("finalizer only inventory schema",input.finalizer.raw,P("finalizer_inverse").previous.text.replaceAll("P196_GUARD24_","P196_GUARD25_"));
 const tail="if __name__==";
 eq("whole exception/final emission tail literal",input.main.raw.slice(input.main.raw.indexOf(tail)),old.main.slice(old.main.indexOf(tail)));
 const cut=s=>s.slice(s.indexOf('    for index,target in enumerate(m["build_order"]):'),s.indexOf('    save(OUT/"FRESH_CACHE_MANIFEST.json",'));
 eq("complete source/type/dependency loop literal",cut(input.main.raw),cut(old.main).replaceAll("ORIGINAL_GUARD24_SOURCE_BUILD","ORIGINAL_GUARD25_SOURCE_BUILD"));
 function textInverse(name,currentRaw,parentRaw){
  const x=P(name);eq(name+" parent text",x.previous.text,parentRaw);eq(name+" current text",x.current.text,currentRaw);
  eq(name+" previous identity",H.textPin(x.previous.text),pin(x.previous));eq(name+" current identity",H.textPin(x.current.text),pin(x.current));
  eq(name+" coordinate convention",x.offset_unit,"UTF16_SEQUENTIAL_INTERMEDIATE");
  let value=x.previous.text;
  for(let i=0;i<x.operations.length;i++){const op=x.operations[i];eq(name+" forward region "+i,value.slice(op.offset_utf16,op.offset_utf16+op.before.length),op.before);value=value.slice(0,op.offset_utf16)+op.after+value.slice(op.offset_utf16+op.before.length);}
  eq(name+" whole forward",value,x.current.text);
  for(let i=x.operations.length-1;i>=0;i--){const op=x.operations[i];eq(name+" reverse region "+i,value.slice(op.offset_utf16,op.offset_utf16+op.after.length),op.after);value=value.slice(0,op.offset_utf16)+op.before+value.slice(op.offset_utf16+op.after.length);}
  eq(name+" whole reverse",value,x.previous.text);
 }
 textInverse("controller_inverse",input.controller.raw,input.parent_controller.raw);
 textInverse("workflow_inverse",input.workflow.raw,input.parent_workflow.raw);
 for(const k of ["main","validation","finalizer"]){const iv=P(k+"_inverse");ck(k+" prior section belongs to parent",input.parent_controller.raw.includes(iv.previous.text));textInverse(k+"_inverse",input[k].raw,iv.previous.text);}
 const di=P("data_inverse"),aliases={bundle:"source_bundle",graph:"bindings",selection:"selection",manifest:"manifest",authority:"authority",template:"template"};
 function editData(value,pair,forward){
  let obj=clone(value),edits=forward?pair.edits:pair.edits.slice().reverse();
  for(let i=0;i<edits.length;i++){
   const e=edits[i],parent=at(obj,e.path.slice(0,-1)),key=e.path.at(-1),has=Object.prototype.hasOwnProperty.call(parent,key);
   const op=forward?e.op:({add:"remove",remove:"add",replace:"replace"}[e.op]),before=forward?e.before:e.after,after=forward?e.after:e.before;
   if(op==="add"){ck(pair.component+" "+(forward?"forward":"reverse")+" absent "+i,!has);parent[key]=clone(after);}
   else{eq(pair.component+" "+(forward?"forward":"reverse")+" field "+i,parent[key],before);if(op==="remove")delete parent[key];else parent[key]=clone(after);}
  }
  for(const order of pair.orders){const node=at(obj,order.path),ks=forward?order.after_keys:order.before_keys;
   eq(pair.component+" exact ordered key set "+JSON.stringify(order.path),Object.keys(node).slice().sort(),ks.slice().sort());
   const ordered=Object.fromEntries(ks.map(k=>[k,node[k]]));if(order.path.length)at(obj,order.path.slice(0,-1))[order.path.at(-1)]=ordered;else obj=ordered;
  }
  return obj;
 }
 for(const pair of di.pairs){
  const curKey=aliases[pair.component],oldKey="old_"+pair.component;
  eq("data before pin "+pair.component,pair.before,input[oldKey].pin);eq("data after pin "+pair.component,pair.after,input[curKey].pin);
  eq("data whole forward "+pair.component,JSON.stringify(editData(P(oldKey),pair,true),null,2)+"\n",input[curKey].raw);
  eq("data whole reverse "+pair.component,JSON.stringify(editData(P(curKey),pair,false),null,2)+"\n",input[oldKey].raw);
 }
}
function guard25AuthorityAndConsumption(z){
 const {input,H,ck,eq,P,pin,omit}=z,m=P("manifest"),sel=P("selection"),a=P("authority"),it=P("current_interface"),oldM=P("old_manifest"),ctx=P("context"),oldCtx=P("prior_context"),oldBatch=P("actual24_batch"),adopt=P("adoption24"),inv=P("actual24_inventory"),cust=P("actual24_custody");
 const shared=["selection","counts","limits","runtime","prior_descriptor","saved_carrier_catalog","restoration_helper","guard23_snapshot","guard24_consumption_snapshot","current_consumption_context","source_bundle","public_types","current_dependency_bindings","source_reviews","workflow_path","checkpoint_root","activation_path","global_qualification_policy","owner_freeze"];
 for(const k of shared)eq("authority/manifest "+k,a[k],m[k]);
 eq("selection exact projection",omit(sel,["schema","status"]),omit(m,["schema","selection"]));
 eq("disabled authority status",a.status,"DISABLED_AWAITING_ROOT_FREEZE");
 eq("disabled authority execution",a.execution_authorized,false);
 ck("disabled controller constant",input.controller.raw.includes('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"'));
 eq("template stage null",P("template").stage_commit,null);
 for(const k of ["controller","authority","manifest","selection","workflow"])eq("template "+k,P("template")[k],input[k].pin);
 for(const k of ["controller","authority","manifest","selection","workflow","template"])eq("current interface "+k,it.primary[k],input[k].pin);
 for(const k of ["limits","runtime","global_qualification_policy","prior_descriptor","saved_carrier_catalog","restoration_helper","guard23_snapshot"])eq("literal parent authority "+k,m[k],oldM[k]);
 for(const [k,ref] of [["prior_descriptor","descriptor"],["saved_carrier_catalog","catalogue"],["restoration_helper","helper"]])eq("current selected "+k,m[k],input[ref].pin);
 eq("prior count",ctx.prior_count,oldCtx.count);eq("prior count931",oldCtx.count,931);eq("current count932",ctx.count,932);
 eq("old context reference",ctx.prior_context,input.prior_context.pin);
 eq("consumed only actual entry",ctx.entered_guard24,adopt.consumed);
 eq("uninvoked qualification literal",ctx.guard24_uninvoked,adopt.uninvoked);
 eq("context concatenation",ctx.excluded_source_ids,oldCtx.excluded_source_ids.concat(adopt.consumed.map(r=>r.source.git_blob)));
 eq("context unique count",new Set(ctx.excluded_source_ids).size,932);
 eq("Root adoption zero admission",adopt.source_and_type_admissions,[]);eq("Root adoption no findings",adopt.findings,[]);
 eq("actual result indices",oldBatch.results.map(x=>x.index),[0]);eq("actual result rejected",oldBatch.results.map(x=>x.status),["REJECTED"]);
 eq("actual source receipt rejected",oldBatch.results[0].original.status,"REJECTED");
 eq("no actual new usable object",oldBatch.results[0].usable_fresh_object,false);eq("no actual type entries",oldBatch.imported_type_audit_results,[]);
 eq("actual uninvoked indices",oldBatch.uninvoked.map(x=>x.index),[1,2,3,4,5,6]);
 eq("actual custody run",cust.original_run.run_id,oldBatch.run_id);eq("actual custody head",cust.original_run.head,oldBatch.head);
 eq("actual custody inventory",cust.original_inventory,input.actual24_inventory.pin);eq("adoption custody",adopt.original_custody,input.actual24_custody.pin);
 const members=new Map(inv.files.map(x=>[x.path,x.pin])),readMember=path=>input.members.find(x=>x.path===path).data;
 eq("actual batch member",members.get("control_evidence/BATCH_RECEIPT.json"),input.actual24_batch.pin);
 eq("actual cache member",members.get("control_evidence/FRESH_CACHE_MANIFEST.json"),m.guard24_consumption_snapshot.cache);
 for(const r of ctx.entered_guard24){
  const path="source_"+r.index,marker=readMember(path+"/SOURCE_CONSUMED.json"),start=readMember(path+"/PROCESS_STARTED.json");
  eq("entry marker pin",members.get(path+"/SOURCE_CONSUMED.json"),r.marker);
  eq("marker source",pin(marker.target.source),r.source);eq("started source",pin(start.source),r.source);
  eq("marker status",marker.status,"CONSUMED_BEFORE_PROCESS_ENTRY");eq("marker forbids reentry",marker.reentry_allowed,false);
  eq("row forbids reentry",r.reentry_allowed,false);eq("actual source call",start.new_guard_source_compiler_invocations,1);eq("actual provider calls",start.dependency_cache_compiler_invocations,0);
 }
 for(const r of ctx.guard24_uninvoked){
  const path="source_"+r.index,u=readMember(path+"/UNINVOKED.json"),batch=oldBatch.uninvoked.find(v=>v.index===r.index);
  eq("uninvoked original member "+r.index,members.get(path+"/UNINVOKED.json"),r.evidence.uninvoked);
  eq("uninvoked original schema "+r.index,u,batch);eq("uninvoked zero entry "+r.index,u.compiler_invocations,0);
  ck("uninvoked real blockers "+r.index,Array.isArray(u.blocked_imports)&&u.blocked_imports.length>0);
  ck("uninvoked no consumed marker "+r.index,!members.has(path+"/SOURCE_CONSUMED.json"));
  ck("uninvoked no process marker "+r.index,!members.has(path+"/PROCESS_STARTED.json"));
  eq("uninvoked current identity "+r.index,m.build_order[r.index].source,r.source);
  ck("uninvoked identity not consumed "+r.index,!ctx.excluded_source_ids.includes(r.source.git_blob));
 }
 eq("new target source0",m.build_order[0].source,input.current_source.pin);eq("new target driver0",m.build_order[0].public_type_audit.source,input.current_driver.pin);
 eq("source0 complete API",m.build_order[0].author_api,input.current_api.pin);eq("current88 packet",m.public_types,input.types.pin);
 eq("target count",m.build_order.length,7);eq("target public counts",m.build_order.map(t=>t.public_type_count),[10,8,24,18,9,6,13]);
 eq("target audit counts",m.build_order.map(t=>t.audits.length),[6,3,4,4,4,5,11]);
 eq("source bytes97821",m.build_order.reduce((n,t)=>n+t.source.bytes,0),97821);eq("driver bytes32634",m.build_order.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),32634);
 eq("all targets authority",m.build_order.map(t=>t.source.git_blob),a.source_ids);eq("new targets authority",a.source_ids,a.new_guard_source_ids);
 ck("no consumed target",m.build_order.every(t=>!ctx.excluded_source_ids.includes(t.source.git_blob)));
 eq("six remaining targets literal",m.build_order.slice(1),oldM.build_order.slice(1));
 eq("seven type audit descriptors literal",m.public_type_audits_by_module,oldM.public_type_audits_by_module);
}
function guard25ProvidersAndIntake(z){
 const {input,H,ck,eq,P,omit}=z,m=P("manifest"),d=P("descriptor"),cat=P("catalogue"),graph=P("bindings"),bundle=P("source_bundle"),oldBundle=P("old_bundle"),types=P("types");
 eq("catalogue row count",cat.rows.length,38);eq("descriptor row count",d.saved_git_providers.length,38);
 eq("provider graph literal",graph.providers,P("old_graph").providers);
 eq("provider selected current",graph.selected,m.build_order.map(t=>({index:t.index,module:t.module,source:t.source,imports:t.imports})));
 const seen=new Set(["Std","Lean"]),all=new Map([...graph.providers,...graph.selected].map(r=>[r.module,r]));
 for(const r of graph.providers){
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
  if(i)eq("other complete source/driver literal "+i,r,oldBundle.rows[i]);
 }
 const reached=new Set();function visit(name){if(["Std","Lean"].includes(name)||reached.has(name))return;ck("closure present "+name,all.has(name));if(!all.has(name))return;reached.add(name);for(const n of all.get(name).imports)visit(n);}
 for(const t of m.build_order)visit(t.module);
 eq("necessary45 cone",reached.size,45);eq("no extra module",[...reached].sort(),[...all.keys()].sort());
 eq("provider count38",graph.providers.length,38);eq("provider bytes",graph.providers.reduce((n,r)=>n+r.object.bytes,0),29677440);
 eq("native/external13/25",[graph.providers.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length,graph.providers.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length],[13,25]);
}
function reviewGuard25Control(input,H){
 const z=guard25ReviewState(input,H);guard25CodeAndInverses(z);guard25AuthorityAndConsumption(z);guard25ProvidersAndIntake(z);
 const failures=z.checks.filter(x=>!x.pass);
 return {schema:"P196_GUARD25_DISTINCT_CONTROL_CHECKS_V1",status:failures.length?"FINDINGS":"CLOSED_STATIC_CORE",comparisons:z.checks.length,findings:failures.length,checks:z.checks,failures,execution:{subject_controller:0,restoration_helper:0,lean_source:0,driver:0,provider:0,original_endpoint:0,archive:0,refs:0}};
}
