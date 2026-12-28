
function reviewStructuralData(inputs,H){
 const checks=[],details={union_transitions:[],descriptors:[],plan_groups:[],cache_selected_origins:[]};
 const stable=x=>JSON.stringify(sort(x));
 function sort(x){return Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;}
 const same=(a,b)=>stable(a)===stable(b), pick=(o,ks)=>Object.fromEntries(ks.map(k=>[k,o[k]]));
 function C(name,pass,context){checks.push({name,pass:!!pass,...(!pass?{context}: {})});}
 const F=inputs.files, J=n=>JSON.parse(F[n].content), P=(f,p)=>["bytes","sha256","git_blob"].every(k=>p[k]===undefined||f.hash[k]===p[k]);
 for(const [n,f] of Object.entries(F))C("whole input pins: "+n,same(H(f.content),f.hash));
 for(const [n,f] of Object.entries(inputs.descriptors))C("whole descriptor pins: "+n,same(H(f.content),f.hash));
 const project=J("PROJECT_CLOSURE.json"),scope=J("scope.json"),union=J("PROVIDER_UNION123.json");
 const byModule=Object.fromEntries(union.providers.map(p=>[p.module,p]));
 C("all123 project rows equal exact seven-field provider projection",same(project.old_modules,union.providers.map(n=>pick(n,["module","imports","source","object","restoration","accepted_key","acceptance_kind"]))));
 C("complete125 project order",same(project.project_order,[...union.order,...scope.targets.map(t=>t.module)]));
 C("full new modules projection",same(project.new_modules,scope.targets.map(t=>pick(t,["module","imports","endpoints"]))));
 C("complete project counts",project.old_module_count===123&&project.new_module_count===2&&project.new_endpoint_count===5&&project.new_native_stages===6&&project.native_reexecution_of_old===0&&same(project.unselected_dependencies,[]));
 C("fixed scope counts",scope.old_module_count===123&&scope.new_module_count===2&&scope.new_endpoint_count===5&&scope.new_native_stages===6&&scope.targets.length===2&&scope.targets.flatMap(t=>t.endpoints).length===5);
 const nodes=[...union.providers,...scope.targets],order=project.project_order;
 for(const n of nodes){const deps=n.imports.filter(x=>x.startsWith("P196."));
   C("exact ordered dependencies: "+n.module,same(project.project_edges[n.module],deps)&&deps.every(d=>order.includes(d)&&order.indexOf(d)<order.indexOf(n.module)));
 }
 const unionNames=["PROVIDER_UNION.json","PROVIDER_UNION94.json","PROVIDER_UNION98.json","PROVIDER_UNION104.json","PROVIDER_UNION110.json","PROVIDER_UNION111.json","PROVIDER_UNION114.json","PROVIDER_UNION117.json","PROVIDER_UNION118.json","PROVIDER_UNION119.json","PROVIDER_UNION122.json","PROVIDER_UNION123.json"];
 const unions=unionNames.map(name=>({name,file:F[name],value:J(name)}));
 for(let i=0;i<unions.length;i++){
   const {name,value:u}=unions[i];
   C("union rows/order/count: "+name,same(u.order,u.providers.map(p=>p.module))&&new Set(u.order).size===u.provider_count&&u.provider_count===u.providers.length);
   if(i){const b=unions[i-1];C("complete inherited rows unchanged: "+name,b.value.providers.every(row=>u.providers.some(v=>v.module===row.module&&same(v,row)))&&(name!=="PROVIDER_UNION104.json"||same(u.providers.slice(0,94),b.value.providers.slice(0,94))));
     details.union_transitions.push({base:b.name,complete:name,added:u.order.slice(b.value.provider_count)});
   }
 }
 const manifest=J("GIT_ORIGIN_CACHE_MANIFEST.json"),binding=J("ORIGIN_CACHE_BINDING.json");
 const entries=manifest.entries,index=new Map(entries.map(e=>[e.original_commit+":"+e.original_path,e]));
 C("467 distinct cache addresses and97 commits",entries.length===467&&index.size===467&&Object.keys(manifest.original_api_commits).length===97);
 C("45 opaque entries are metadata-only",entries.filter(e=>e.content_kind==="opaque_binary").length===45);
 C("actual cache binding schema/counts/pins",binding.schema==="p196-git-origin-cache-binding-v1"&&binding.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&P(F["GIT_ORIGIN_CACHE_MANIFEST.json"],binding.manifest_origin)&&binding.manifest_origin.commit===binding.snapshot_commit&&binding.historical_git_fetches===0&&binding.original_endpoint_requests===0&&binding.opaque_payloads_read_during_preparation===0);
 let allPaths=true;
 for(const e of entries){
   let tree=manifest.original_api_commits[e.original_commit]?.tree?.sha;
   const parts=e.original_path.split("/"),chain=e.original_path_chain;
   let ok=tree===e.original_root_tree&&chain.length===parts.length&&e.cache_path===binding.cache_prefix+"/"+e.original_commit+"/"+e.original_path;
   for(let i=0;i<chain.length;i++){
     const z=chain[i];ok=ok&&z.parent_tree_sha===tree&&z.path===parts[i];
     if(i+1<chain.length){ok=ok&&z.type==="tree"&&z.mode==="040000";tree=z.sha;}
     else ok=ok&&z.type==="blob"&&z.mode==="100644"&&z.sha===e.expected.git_blob_sha1&&z.size===e.expected.bytes&&["path","mode","type","sha","size"].every(k=>z[k]===e.original_leaf[k]);
   }
   allPaths=allPaths&&ok;
 }
 C("all467 complete cache origin path chains",allPaths);
 function origin(o,label,cap){
   const e=index.get(o.commit+":"+o.path);
   C("selected origin metadata: "+label,!!e&&o.bytes===e.expected.bytes&&o.sha256===e.expected.sha256&&o.git_blob===e.expected.git_blob_sha1&&(cap===undefined||o.bytes<=cap),{origin:o,expected:e?.expected,cap});
   details.cache_selected_origins.push({label,commit:o.commit,path:o.path,bytes:o.bytes,kind:e?.content_kind,maximum_bytes:cap??null});
 }
 const descriptors=Object.values(inputs.descriptors);
 function desc(o){return descriptors.find(f=>f.ref===o.commit&&f.path===o.path);}
 const plans=Object.keys(F).filter(n=>/^EXTRA_.*PLAN\.json$/.test(n));
 const planGroupRows=[];
 for(const n of plans){
   const p=J(n),base=unions.find(u=>u.file.hash.sha256===p.base_union_pin?.sha256),complete=unions.find(u=>u.file.hash.sha256===p.complete_union_pin?.sha256);
   C("plan exact base pin: "+n,!!base&&P(base.file,p.base_union_pin));
   C("plan historical counts: "+n,!!base&&base.value.provider_count===p.provider_count_before&&p.provider_count_after>=p.provider_count_before&&p.source_object_files_before===2*p.provider_count_before&&p.source_object_files_after===2*p.provider_count_after);
   if(p.complete_union_pin)C("plan complete union pin: "+n,!!complete&&P(complete.file,p.complete_union_pin)&&complete.value.provider_count===p.provider_count_after);
   if(p.validator_pin)C("plan validator pin: "+n,P(F["validate_received_originals.py"],p.validator_pin));
   C("plan no operations: "+n,["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created"].every(k=>p[k]===0));
   if(p.module_order)C("plan modules are exact selected union rows: "+n,p.module_order.every(m=>!!byModule[m])&&new Set(p.module_order).size===p.module_order.length&&p.module_order.length===p.provider_count_after-p.provider_count_before);
   const groups=p.groups??(p.case_pin?[{...p,case_file:"RECEIVED174_ORIGINAL_CASE.json",case_id:undefined,historical_context_provider_count:undefined}]:[]);
   let measured=0,maxObject=0;
   for(const g of groups){
     const cf=F[g.case_file],df=desc(g.descriptor_origin);
     C("group whole case pin: "+n+"/"+g.case_file,!!cf&&P(cf,g.case_pin));
     C("group whole descriptor pin: "+n+"/"+g.case_file,!!df&&P(df,g.descriptor_origin));
     if(!cf||!df)continue;
     const c=JSON.parse(cf.content),d=JSON.parse(df.content),mods=g.module_order??p.module_order;
     C("group identities: "+n+"/"+g.case_file,same(d.module_order,mods)&&same(c.providers.map(r=>r.module),mods)&&same(c.original,d.original)&&same(c.original_partition,d.original_partition)&&d.original_source_packet_commit===c.original_source_packet_commit&&d.case_id===c.case_id);
     C("group case/descriptor full history: "+n+"/"+g.case_file,same(c.expected_old_objects,d.expected_old_objects)&&same(c.original_accepted_records.filter(r=>mods.includes(r.module)),d.accepted_records)&&c.dependency_context_sha256===d.dependency_context_sha256&&c.original_old_module_count===d.historical_context_provider_count);
     if(g.original)C("group pinned original identity: "+n+"/"+g.case_file,same(g.original,d.original));
     if(g.original_partition)C("group pinned original partition: "+n+"/"+g.case_file,same(g.original_partition,d.original_partition));
     if(g.carrier)C("group complete carrier: "+n+"/"+g.case_file,same(g.carrier,d.carrier));
     if(g.case_origin)C("group case origin: "+n+"/"+g.case_file,same(g.case_origin,d.case_origin)&&P(cf,g.case_origin));
     if(g.receiver_identity)C("group receiver identity: "+n+"/"+g.case_file,same(g.receiver_identity,d.receiver));
     if(g.historical_context_provider_count!==undefined)C("group historical provider count: "+n+"/"+g.case_file,g.historical_context_provider_count===d.historical_context_provider_count);
     const wanted={...c.shared_member_paths};for(const r of c.providers)for(const [role,path]of Object.entries(r.member_paths))wanted[r.module+"/"+role]=path;
     C("group exact selected role set: "+n+"/"+g.case_file,same(Object.keys(wanted).sort(),Object.keys(d.carrier.members).sort())&&Object.keys(wanted).length===c.selected_member_count&&c.selected_member_count===d.selected_member_count);
     if(g.selected_member_count!==undefined)C("group selected count: "+n+"/"+g.case_file,g.selected_member_count===d.selected_member_count);
     let selected=0;
     origin(g.descriptor_origin,n+"/descriptor",p.limits.max_metadata_bytes);
     for(const [role,o] of Object.entries(d.carrier.members)){
       const obj=role.endsWith("/object"),cap=obj?p.limits.max_object_bytes:p.limits.max_metadata_bytes;
       C("carrier exact role path: "+n+"/"+role,o.original_member===wanted[role]&&o.commit===d.carrier.commit&&o.path.endsWith("/members/"+wanted[role]));
       origin(o,n+"/"+role,cap);selected+=o.bytes;if(obj)maxObject=Math.max(maxObject,o.bytes);
     }
     measured+=selected+df.hash.bytes;
     C("group selected total under cap: "+n+"/"+g.case_file,selected<=(p.limits.max_total_bytes??Number.MAX_SAFE_INTEGER));
     for(const r of c.providers){
       const u=byModule[r.module],dp=d.providers[r.module];
       C("selected provider complete pair/import authority: "+r.module,same(u.imports,r.imports)&&same(dp.imports,r.imports)&&["source","object"].every(role=>same(pick(u[role],["bytes","sha256"]),pick(r[role],["bytes","sha256"]))&&same(dp[role],pick(r[role],["bytes","sha256"]))));
       C("selected provider current Git transport: "+r.module,u.object.commit===d.carrier.commit&&u.object.path===d.carrier.members[r.module+"/object"].path&&u.object.git_blob===d.carrier.members[r.module+"/object"].git_blob&&(u.source.received_commit!==undefined?(u.source.received_commit===d.carrier.commit&&u.source.received_path===d.carrier.members[r.module+"/source"].path&&u.source.received_git_blob===d.carrier.members[r.module+"/source"].git_blob):(u.source.git_blob===d.carrier.members[r.module+"/source"].git_blob&&((u.source.commit===d.carrier.commit&&u.source.path===d.carrier.members[r.module+"/source"].path)||(u.source.commit===r.source_authority?.commit&&u.source.path===r.source_authority?.path)))));
       C("selected provider full API and accepted record: "+r.module,same(r.full_type,d.full_public_types[r.module])&&d.accepted_records.some(a=>same(a,r.accepted_record))&&dp.accepted_key===null&&u.accepted_key===null&&u.acceptance_kind===dp.acceptance_kind);
       C("selected provider all direct dependencies: "+r.module,r.imports.filter(m=>m.startsWith("P196.")).every(m=>byModule[m]&&same(r.direct_dependency_pins[m],{source:pick(byModule[m].source,["bytes","sha256"]),object:pick(byModule[m].object,["bytes","sha256"])})));
     }
     planGroupRows.push({plan:n,case_file:g.case_file,modules:mods,selected_member_count:d.selected_member_count,selected_bytes:selected,descriptor_bytes:df.hash.bytes,historical_provider_count:d.historical_context_provider_count});
   }
   if(p.measured_selected_and_descriptor_bytes!==undefined)C("plan exact aggregate selected/descriptor bytes: "+n,measured===p.measured_selected_and_descriptor_bytes,{measured,claimed:p.measured_selected_and_descriptor_bytes});
   if(p.measured_largest_object_bytes!==undefined)C("plan largest selected object bytes: "+n,maxObject===p.measured_largest_object_bytes,{measured:maxObject,claimed:p.measured_largest_object_bytes});
 }

 const controller=F["prepare_next_history_gate.py"].content;
 function literal(source,name,seen=new Set()){
   if(seen.has(name))throw Error("cyclic literal "+name);seen.add(name);
   const re=new RegExp("^"+name+"\\s*=\\s*","m"),m=re.exec(source);if(!m)throw Error("missing literal "+name);
   const start=m.index+m[0].length,open=source[start];
   if(open==="{"||open==="["){
     let depth=0,q=false,esc=false;
     for(let i=start;i<source.length;i++){const z=source[i];
       if(q){if(esc)esc=false;else if(z==="\\")esc=true;else if(z==='"')q=false;}
       else if(z==='"')q=true;else if(z==="["||z==="{")depth++;else if(z==="]"||z==="}"){depth--;if(depth===0)return JSON.parse(source.slice(start,i+1));}
     }throw Error("unclosed literal "+name);
   }
   const expr=source.slice(start).split("\n")[0].trim();
   if(/^[A-Z][A-Z0-9_]*(?:\+[A-Z][A-Z0-9_]*)*$/.test(expr))return expr.split("+").flatMap(n=>literal(source,n,new Set(seen)));
   if(/^\d+$/.test(expr))return Number(expr);
   if(/^"[^"]*"$/.test(expr))return JSON.parse(expr);
   throw Error("unsupported literal "+name);
 }
 const controllerPins=literal(controller,"INPUT_PINS");
 C("all65 corrected executable input pins",Object.keys(controllerPins).length===65&&Object.entries(controllerPins).every(([n,p])=>F[n]&&P(F[n],p)));
 const constants=[["EXPECTED_MODULES",scope.targets.map(t=>t.module)],["EXPECTED_ENDPOINTS",scope.targets.flatMap(t=>t.endpoints)],["EXPECTED_OLD_MODULES",union.order],["EXPECTED_BASE_MODULES",J("PROVIDER_UNION.json").order],["EXPECTED_PREVIOUS_MODULES",J("PROVIDER_UNION94.json").order],["EXPECTED_INTERMEDIATE_MODULES",J("PROVIDER_UNION98.json").order],["EXPECTED_BASE104_MODULES",J("PROVIDER_UNION104.json").order],...["110","111","114","117","118","119","122"].map(n=>["EXPECTED_UNION"+n+"_MODULES",J("PROVIDER_UNION"+n+".json").order])];
 for(const [name,value] of constants)C("controller exact complete vector: "+name,same(literal(controller,name),value));
 const targetHash=H(stable(scope.targets).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))).sha256;
 C("Python canonical target descriptor hash",targetHash===literal(controller,"TARGET_DESCRIPTOR_SHA"));
 const oldController=inputs.baseline_controller.content,oldProject=JSON.parse(inputs.baseline_project.content),oldPin=literal(oldController,"INPUT_PINS")["PROJECT_CLOSURE.json"];
 const oldBlock=JSON.stringify(oldPin),newPin=controllerPins["PROJECT_CLOSURE.json"];
 const newToOld=controller.replace('"bytes": '+newPin.bytes,'"bytes": '+oldPin.bytes).replace('"sha256": "'+newPin.sha256+'"','"sha256": "'+oldPin.sha256+'"').replace('"git_blob": "'+newPin.git_blob+'"','"git_blob": "'+oldPin.git_blob+'"');
 C("entire controller literal except corrected project pin",newToOld===oldController);
 let delta=[];
 function diff(a,b,path){if(same(a,b))return;if(a&&b&&typeof a==="object"&&typeof b==="object"){for(const k of new Set([...Object.keys(a),...Object.keys(b)]))diff(a[k],b[k],path+"/"+k);}else delta.push({path,before:a,after:b});}
 diff(oldProject,project,"");
 C("project correction exactly seven received fields",same(delta.map(d=>d.path).sort(),["/old_modules/122/source/received_commit","/old_modules/122/source/received_path","/old_modules/122/source/received_git_blob","/old_modules/122/object/commit","/old_modules/122/object/path","/old_modules/122/object/git_blob","/old_modules/122/acceptance_kind"].sort()));
 details.corrected_project_fields=delta;
 const tr=F["restore_received_task16.py"].content,tp=J("EXTRA_RECEIVED_TASK16_PLAN.json"),tg=tp.groups[0];
 for(const [name,file] of [["PLAN_PIN","EXTRA_RECEIVED_TASK16_PLAN.json"],["BASE_UNION_PIN","PROVIDER_UNION122.json"],["COMPLETE_UNION_PIN","PROVIDER_UNION123.json"],["VALIDATOR_PIN","validate_received_originals.py"]])C("Task16 restorer exact hardcoded pin: "+name,P(F[file],literal(tr,name)));
 C("Task16 restorer exact case pins",same(literal(tr,"CASE_PINS"),{[tg.case_id]:tg.case_pin}));
 C("Task16 restorer exact module bindings",same(literal(tr,"CASE_MODULES"),{[tg.case_id]:tg.module_order}));
 C("Task16 restorer exact purpose",same(literal(tr,"CASE_PURPOSES"),{[tg.case_id]:tg.purpose}));
 C("Task16 restorer exact historical context",same(literal(tr,"CASE_CONTEXT_COUNTS"),{[tg.case_id]:tg.historical_context_provider_count}));
 C("Task16 restorer exact caps",literal(tr,"MAX_OBJECT_BYTES")===tp.limits.max_object_bytes&&literal(tr,"MAX_METADATA_BYTES")===tp.limits.max_metadata_bytes&&literal(tr,"MAX_TOTAL_BYTES")===tp.limits.max_total_bytes);
 const inventory=J("FULL_TYPE_INVENTORY.json");
 for(let i=0;i<scope.targets.length;i++){
   const t=scope.targets[i],short=t.module.split(".").pop(),sf=F[t.source_path.slice(inputs.prefix.length+1)],af=F[t.audit_path.slice(inputs.prefix.length+1)],rf=F[t.original_source_review.local_file],r=JSON.parse(rf.content),iv=inventory.modules[i];
   C("target source/audit complete pins: "+short,["source","audit"].every(role=>P(role==="source"?sf:af,{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]})));
   C("target actual source review pins/schema/status: "+short,P(rf,t.original_source_review)&&r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.module===t.module&&same(r.endpoints,t.endpoints)&&r.reviewed_commit===t.review_snapshot_commit);
   for(const role of ["source","audit"]){
     const o={commit:t[role+"_origin_commit"],path:t[role+"_origin_path"],bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};
     C("target full origin binding: "+short+"/"+role,same(pick(r[role],Object.keys(o)),o));origin(o,"target "+short+"/"+role,o.bytes);
   }
   C("target numeric explicit types: "+short,r.explicit_imported_types===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
   C("target exact source imports: "+short,same([...sf.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.imports));
   C("target exact audit imports: "+short,same([...af.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[t.module]));
   for(const name of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])C("target complete report/inventory map: "+short+"/"+name,same(r[name],iv[name]));
   const examples=[...af.content.matchAll(/^example\b/gm)].map(m=>m.index);
   C("target exact expanded example count: "+short,examples.length===t.endpoints.length);
   for(let n=0;n<t.endpoints.length;n++){
     const ep=t.endpoints[n],name=ep.split(".").pop(),m=new RegExp("^theorem "+name+"\\b","m").exec(sf.content);
     const start=m.index+m[0].length,end=sf.content.indexOf(":=",start),raw=sf.content.slice(start,end);
     const ast=examples[n]+7,aend=af.content.indexOf(":=",ast),araw=af.content.slice(ast,aend);
     C("target actual full/raw source and audit type: "+ep,raw===r.raw_public_types[ep]&&araw===r.raw_expanded_types[ep]&&raw.trim()===r.full_public_types[ep]&&araw.trim()===r.full_expanded_types[ep]&&raw.trim()===araw.trim());
     C("target exact caller vector: "+ep,same(r.argument_order[ep],t.argument_order[ep])&&r.explicit_argument_counts[ep]===t.explicit_argument_counts[ep]&&r.explicit_argument_counts[ep]===r.argument_order[ep].length);
   }
 }

 details.plan_groups=planGroupRows;
 for(const f of descriptors){const d=JSON.parse(f.content);details.descriptors.push({ref:f.ref,path:f.path,schema:d.schema,module_order:d.module_order??[d.module],bytes:f.hash.bytes});}
 return {schema:"p196-bounded-native123-structural-data-review-results-v1",checks,check_count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,details,qualification:"Pure JavaScript over complete ordinary immutable UTF-8 data and source. No native/preflight/restorer execution, object payload, archive, original log, parser, or ref/workflow operation."};
}

if(typeof module!=="undefined")module.exports={reviewStructuralData};
