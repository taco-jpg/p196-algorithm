const {H}=require("./hash_runtime.js");
function diffJson(before,after,path=[]){const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);if(equal(before,after))return[];const object=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);if(object(before)&&object(after)){let frames=[];for(const k of new Set([...Object.keys(before),...Object.keys(after)])){const b=Object.hasOwn(before,k),a=Object.hasOwn(after,k);if(!b||!a)frames.push({path:path.concat(k),before_exists:b,after_exists:a,...(b?{before:before[k]}:{}),...(a?{after:after[k]}:{})});else frames.push(...diffJson(before[k],after[k],path.concat(k)));}return frames;}return[{path,before_exists:true,after_exists:true,before,after}];}
function applyJsonFrames(input,frames,inverse=false){let x=JSON.parse(JSON.stringify(input));const ordered=inverse?frames.slice().reverse():frames;for(const f of ordered){const from=inverse?"after":"before",to=inverse?"before":"after";if(f.path.length===0){if(JSON.stringify(x)!==JSON.stringify(f[from]))throw Error("Root JSON frame mismatch");x=JSON.parse(JSON.stringify(f[to]));continue;}let at=x;for(const k of f.path.slice(0,-1))at=at[k];const key=f.path[f.path.length-1];if(Object.hasOwn(at,key)!==f[from+"_exists"]||(f[from+"_exists"]&&JSON.stringify(at[key])!==JSON.stringify(f[from])))throw Error("JSON frame mismatch "+f.path.join("/"));if(f[to+"_exists"])at[key]=JSON.parse(JSON.stringify(f[to]));else delete at[key];}return x;}
function objectOrders(before,after,path=[]){
 const obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);if(!obj(before)||!obj(after))return[];
 const out=[];if(JSON.stringify(Object.keys(before))!==JSON.stringify(Object.keys(after)))out.push({path,before:Object.keys(before),after:Object.keys(after)});
 for(const k of Object.keys(before))if(Object.hasOwn(after,k))out.push(...objectOrders(before[k],after[k],path.concat(k)));return out;
}
function restoreOrders(input,orders,inverse=false){
 const side=inverse?"before":"after",by=new Map(orders.map(o=>[JSON.stringify(o.path),o[side]]));
 function walk(x,path=[]){if(Array.isArray(x))return x.map((v,i)=>walk(v,path.concat(i)));if(x===null||typeof x!=="object")return x;
 const order=by.get(JSON.stringify(path))||Object.keys(x);if(order.length!==Object.keys(x).length||order.some(k=>!Object.hasOwn(x,k)))throw Error("Object-order key set mismatch "+path.join("/"));
 return Object.fromEntries(order.map(k=>[k,walk(x[k],path.concat(k))]));}return walk(input);
}
function applyCacheDelta(input,r,inverse=false){
 const copy=x=>JSON.parse(JSON.stringify(x)),meta=Object.fromEntries(Object.entries(input).filter(([k])=>k!=="entries"&&k!=="original_api_commits"));
 const outmeta=restoreOrders(applyJsonFrames(meta,r.metadata_frames,inverse),r.metadata_key_orders,inverse);
 let entries;if(!inverse){if(input.entries.length!==r.old_count)throw Error("Cache before count");entries=input.entries.map(e=>{const x=copy(e);if(!x.cache_path.startsWith(r.old_cache_prefix+"/"))throw Error("Old cache prefix");x.cache_path=r.new_cache_prefix+x.cache_path.slice(r.old_cache_prefix.length);return x;}).concat(copy(r.appended_entries));}
 else {if(input.entries.length!==r.new_count||JSON.stringify(input.entries.slice(r.old_count))!==JSON.stringify(r.appended_entries))throw Error("Exact cache appended records");entries=input.entries.slice(0,r.old_count).map(e=>{const x=copy(e);if(!x.cache_path.startsWith(r.new_cache_prefix+"/"))throw Error("Current cache prefix");x.cache_path=r.old_cache_prefix+x.cache_path.slice(r.new_cache_prefix.length);return x;});}
 let commits=copy(input.original_api_commits);for(const [k,v] of Object.entries(r.added_original_api_commits)){if(inverse){if(JSON.stringify(commits[k])!==JSON.stringify(v))throw Error("Current added origin");delete commits[k];}else{if(Object.hasOwn(commits,k))throw Error("Duplicate added origin");commits[k]=copy(v);}}
 const ck=inverse?r.origin_keys_before:r.origin_keys_after;if(ck.length!==Object.keys(commits).length)throw Error("Origin count");commits=Object.fromEntries(ck.map(k=>{if(!Object.hasOwn(commits,k))throw Error("Missing origin");return[k,commits[k]];}));
 const all={...outmeta,original_api_commits:commits,entries},rk=inverse?r.root_keys_before:r.root_keys_after;return Object.fromEntries(rk.map(k=>[k,all[k]]));
}
function receiverBlocks(s){const ds=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],o={};for(let i=0;i<ds.length;i++)o[ds[i][1]]=s.slice(ds[i].index,i+1<ds.length?ds[i+1].index:s.length);return o;}
function methods(s){const body=receiverBlocks(s).NativeGate,ms=[...body.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],body.slice(m.index,ms[i+1]?.index??body.length)]));}
function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}
function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function canonical(value){return JSON.stringify(stable(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}

function checkNext3(input){
 const files=input.files,m=input.metadata,checks=[],failed=[];
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const exact=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,passed,detail){const row={id,passed:!!passed};if(detail!==undefined)row.detail=detail;checks.push(row);if(!row.passed)failed.push(row);}
 const f=key=>{if(typeof files[key]!=="string")throw Error("Missing full ordinary input "+key);return files[key];};
 const j=key=>JSON.parse(f(key)),local=path=>{if(!path.startsWith(m.prefix+"/"))throw Error("Wrong current path");return path.slice(m.prefix.length+1);};
 const pin=origin=>({bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob});
 const delta=j("current/CONTROL_DELTA.json"),controller=f("current/prepare_next_history_gate.py"),oldController=f("baseline/prepare_next_history_gate.py");
 const scope=j("current/scope.json"),contract=j("current/CONTROL_REVIEW_CONTRACT.json"),oldContract=j("baseline/CONTROL_REVIEW_CONTRACT.json"),ready=j("current/READINESS.json");
 const targets=j("current/RUNTIME_TARGETS.json").targets,project=j("current/PROJECT_CLOSURE.json"),oldProject=j("baseline/PROJECT_CLOSURE.json");
 const inventory=j("current/FULL_TYPE_INVENTORY.json"),allow=j("current/SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),union=j("current/PROVIDER_UNION122.json"),oldUnion=j("baseline/PROVIDER_UNION122.json");
 const moduleOrder=targets.map(t=>t.module),endpointOrder=targets.flatMap(t=>t.endpoints);
 check("Actual retained source baseline",m.baseline_runtime==="2e41cd746530afd284d926065223b7e140f4f080");
 check("Actual current DATA",m.actual_data_snapshot==="03daaf059c0a7f7659485d3fca8b7fced66320b6"&&m.actual_data_metadata.sha===m.actual_data_snapshot);
 check("Approved DATA parent",m.actual_data_metadata.parents.length===1&&m.actual_data_metadata.parents[0].sha==="7b7b86f432be608abbe6e964b0de723dd9fac333");
 check("Exact current cohort",targets.length===3&&endpointOrder.length===7&&new Set(moduleOrder).size===3&&new Set(endpointOrder).size===7);
 check("Scope exact3/7/9/122",scope.new_module_count===3&&scope.new_endpoint_count===7&&scope.new_native_stages===9&&scope.old_module_count===122&&scope.provider_union_count===122);
 check("Scope targets literal complete descriptor",exact(scope.targets,targets));
 check("Inactive five freeze fields",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 check("Prepared source identity is not invented",contract.reviewed_commit===null&&contract.source_identity_binding_pending===true&&ready.source_core===null&&ready.current_source_identity_bound===false);
 check("Fixed control schema and counts",contract.schema==="p196-next-three-union122-review-contract-v1"&&contract.required_report_schema==="p196-next-three-union122-control-review-v1"&&contract.new_module_count===3&&contract.new_endpoint_count===7&&contract.new_native_stages===9&&contract.old_module_count===122);
 check("Two distinct genuine runtime controls",contract.controls_required.length===2&&contract.distinct_reviewer_strings_required===true&&contract.current_approval===null);
 check("All inherited control guard fields literal",eq(contract.required_literals,oldContract.required_literals)&&eq(contract.required_positive_fields,oldContract.required_positive_fields)&&eq(contract.required_nonempty_fields,oldContract.required_nonempty_fields)&&eq(contract.freeze_fields,oldContract.freeze_fields));
 check("Current readiness3/7/9/122/125",ready.new_module_count===3&&ready.new_endpoint_count===7&&ready.new_native_stages===9&&ready.old_module_count===122&&ready.dag_count===125&&ready.new_receiving_required===false);
 check("No new external or native actions",["native_processes","original_requests","opaque_body_reads","ref_mutations"].every(k=>ready[k]===0));
 check("Whole21 ordinary reversible pairs",delta.file_pairs.length===21);
 for(const pair of delta.file_pairs){
  const before=f("baseline/"+pair.path),after=f("current/"+pair.path);
  check(pair.path+" complete baseline pin",eq(H(before),pin(pair.before)));
  check(pair.path+" complete current pin",eq(H(after),pair.after_pin));
  check(pair.path+" actual baseline path",pair.before.commit===m.baseline_runtime&&pair.before.path===m.baseline_prefix+"/"+pair.path);
  try{
   if(pair.kind==="exact-text-frames"){
    let forward=before,inverse=after;
    for(const frame of pair.frames){const count=forward.split(frame.before).length-1;check(pair.path+"/"+frame.id+" exact forward count",count===frame.count);if(count!==frame.count)throw Error("Forward frame count");forward=forward.split(frame.before).join(frame.after);}
    for(const frame of pair.frames.slice().reverse()){const count=inverse.split(frame.after).length-1;check(pair.path+"/"+frame.id+" exact inverse count",count===frame.count);if(count!==frame.count)throw Error("Inverse frame count");inverse=inverse.split(frame.after).join(frame.before);}
    check(pair.path+" exact whole forward",forward===after);check(pair.path+" exact whole inverse",inverse===before);
   }else{
    check(pair.path+" exact JSON frame kind",pair.kind==="json-leaf-frames-with-key-order");
    const forward=JSON.stringify(restoreOrders(applyJsonFrames(JSON.parse(before),pair.frames),pair.key_orders),null,2)+"\n";
    const inverse=JSON.stringify(restoreOrders(applyJsonFrames(JSON.parse(after),pair.frames,true),pair.key_orders,true),null,2)+"\n";
    check(pair.path+" exact whole forward",forward===after);check(pair.path+" exact whole inverse",inverse===before);
   }
  }catch(e){check(pair.path+" complete delta execution",false,String(e));}
 }
 const cache=j("current/GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=j("baseline/GIT_ORIGIN_CACHE_MANIFEST.json"),cacheRecipe=delta.cache_manifest_delta;
 check("Complete cache baseline pin",eq(H(f("baseline/GIT_ORIGIN_CACHE_MANIFEST.json")),pin(cacheRecipe.before)));
 check("Complete cache current pin",eq(H(f("current/GIT_ORIGIN_CACHE_MANIFEST.json")),cacheRecipe.after_pin));
 check("Cache exact forward",JSON.stringify(applyCacheDelta(oldCache,cacheRecipe),null,2)+"\n"===f("current/GIT_ORIGIN_CACHE_MANIFEST.json"));
 check("Cache exact inverse",JSON.stringify(applyCacheDelta(cache,cacheRecipe,true),null,2)+"\n"===f("baseline/GIT_ORIGIN_CACHE_MANIFEST.json"));
 check("Cache exact450/89/44",cache.entries.length===450&&Object.keys(cache.original_api_commits).length===89&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===44);
 check("Cache exact old441",oldCache.entries.length===441&&cacheRecipe.appended_entries.length===9);
 for(let i=0;i<oldCache.entries.length;i++){
  const prior=JSON.parse(JSON.stringify(oldCache.entries[i]));prior.cache_path=cache.cache_prefix+prior.cache_path.slice(oldCache.cache_prefix.length);
  check("Old cache address literal "+i,exact(prior,cache.entries[i]));
 }
 for(const[k,v]of Object.entries(oldCache.original_api_commits))check("Old original commit metadata literal "+k,exact(v,cache.original_api_commits[k]));
 const addresses=new Set(cache.entries.map(e=>e.original_commit+"/"+e.original_path));check("450 unique original addresses",addresses.size===450);
 for(const entry of cache.entries.slice(441)){
  const ref=Object.values(m.source_references).find(r=>r.commit===entry.original_commit&&r.path===entry.original_path);
  const key=Object.keys(m.source_references).find(k=>m.source_references[k]===ref);
  check("New ordinary address source-bound "+entry.original_path,!!ref&&entry.content_kind==="utf8");
  if(!ref)continue;
  check("New ordinary body whole pin "+entry.original_path,eq(H(f("origin/"+key)),pin(ref))&&entry.expected.bytes===ref.bytes&&entry.expected.sha256===ref.sha256&&entry.expected.git_blob_sha1===ref.git_blob);
  check("New ordinary leaf pin "+entry.original_path,entry.original_leaf.sha===ref.git_blob&&entry.original_leaf.size===ref.bytes&&entry.original_leaf.mode==="100644"&&entry.original_leaf.type==="blob");
  const commit=cache.original_api_commits[entry.original_commit];let tree=commit.tree.sha,parts=[];
  for(const edge of entry.original_path_chain){check("Original path edge "+entry.original_path+"/"+edge.path,edge.parent_tree_sha===tree);parts.push(edge.path);tree=edge.sha;}
  check("Whole original path authority "+entry.original_path,entry.original_root_tree===commit.tree.sha&&parts.join("/")===entry.original_path&&tree===ref.git_blob&&entry.cache_path===cache.cache_prefix+"/"+ref.commit+"/"+ref.path);
 }
 check("Retained union complete literal bytes",f("current/PROVIDER_UNION122.json")===f("baseline/PROVIDER_UNION122.json"));
 check("Retained122/244 exact",union.provider_count===122&&union.source_object_files===244&&union.providers.length===122&&new Set(union.order).size===122);
 check("Old122 project rows literal",exact(project.old_modules,oldProject.old_modules)&&project.old_modules.length===122);
 check("Prospective125 order",exact(project.project_order,union.order.concat(moduleOrder))&&new Set(project.project_order).size===125);
 const oldNames=new Set(union.order);check("No selected new target already accepted",moduleOrder.every(name=>!oldNames.has(name)));
 for(const name of union.order)check("Old dependency edges literal "+name,exact(project.project_edges[name],oldProject.project_edges[name]));
 for(const t of targets){check("New project edge exact "+t.module,exact(project.project_edges[t.module],t.imports));check("New dependency order "+t.module,t.imports.every(dep=>project.standard_modules.includes(dep)||project.project_order.indexOf(dep)>=0&&project.project_order.indexOf(dep)<project.project_order.indexOf(t.module)));}
 check("Previous two accepted candidates excluded",delta.excluded_previous_targets.length===2&&delta.excluded_previous_targets.every(name=>!project.project_order.includes(name)&&!moduleOrder.includes(name)));
 check("No accepted rebuild or replay promised",project.native_reexecution_of_old===0&&union.accepted_module_rebuilds===0&&union.accepted_module_replays===0);


 const maps=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"],tags=["task16","task32","task33"];
 check("Current inventory3/7",inventory.new_module_count===3&&inventory.new_endpoint_count===7&&inventory.modules.length===3);
 for(let i=0;i<targets.length;i++){
  const t=targets[i],tag=tags[i],source=f("current/"+local(t.source_path)),audit=f("current/"+local(t.audit_path)),reportText=f("current/"+t.original_source_review.local_file),report=JSON.parse(reportText),api=j("origin/"+tag+"_api");
  const sourceRef=m.source_references[tag+"_source"],auditRef=m.source_references[tag+"_audit"],reviewRef=m.source_references[tag+"_review"];
  check(t.module+" source exact original complete bytes",source===f("origin/"+tag+"_source")&&eq(H(source),pin(sourceRef))&&t.source_bytes===sourceRef.bytes&&t.source_sha256===sourceRef.sha256&&t.source_git_blob===sourceRef.git_blob);
  check(t.module+" audit exact original complete bytes",audit===f("origin/"+tag+"_audit")&&eq(H(audit),pin(auditRef))&&t.audit_bytes===auditRef.bytes&&t.audit_sha256===auditRef.sha256&&t.audit_git_blob===auditRef.git_blob);
  check(t.module+" genuine exact original complete bytes",reportText===f("origin/"+tag+"_review")&&eq(H(reportText),pin(reviewRef)));
  check(t.module+" exact current source/audit authorities",t.source_origin_commit===sourceRef.commit&&t.source_origin_path===sourceRef.path&&t.audit_origin_commit===auditRef.commit&&t.audit_origin_path===auditRef.path);
  check(t.module+" exact genuine origin",t.original_source_review.commit===reviewRef.commit&&t.original_source_review.path===reviewRef.path&&eq(pin(t.original_source_review),pin(reviewRef)));
  check(t.module+" reviewed snapshot equals source authority",report.reviewed_commit===sourceRef.commit&&t.review_snapshot_commit===sourceRef.commit&&report.source.commit===sourceRef.commit&&report.audit.commit===auditRef.commit&&exact(t.review_snapshot_files,{}));
  check(t.module+" genuine source-only pass",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.checks_passed>0&&report.checks_failed===0&&Array.isArray(report.blockers)&&report.blockers.length===0);
  const actual=extractNative119(source,audit,t.module),inv=inventory.modules[i];
  check(t.module+" exact endpoint inventory",exact(actual.public_names,t.endpoints)&&exact(actual.public_names,inv.endpoints)&&actual.example_count===t.endpoints.length);
  for(const key of maps){
   check(t.module+" complete actual/api "+key,exact(actual[key],api[key]));
   check(t.module+" complete actual/genuine "+key,exact(actual[key],report[key]));
   check(t.module+" complete actual/inventory "+key,exact(actual[key],inv[key]));
  }
  for(const endpoint of t.endpoints){
   check(endpoint+" explicit caller has same full endpoint",actual.calls[endpoint].endpoint===endpoint);
   check(endpoint+" complete argument order",exact(actual.calls[endpoint].args,actual.argument_order[endpoint])&&actual.calls[endpoint].args.length===t.explicit_argument_counts[endpoint]);
   check(endpoint+" source/audit raw type equality",actual.raw_public_types[endpoint]===actual.raw_expanded_types[endpoint]);
   check(endpoint+" source/audit full type equality",actual.full_public_types[endpoint]===actual.full_expanded_types[endpoint]);
  }
  const commands=text=>text.split("\n").filter(line=>line.startsWith("#print axioms ")).map(line=>line.slice(14));
  const sourceCommands=commands(source),auditCommands=commands(audit),resolved=sourceCommands.map(name=>name.includes(".")?name:t.module+"."+name);
  check(t.module+" source axiom commands exact complete set",exact(sourceCommands,t.source_axiom_commands)&&exact(resolved,t.endpoints)&&exact(resolved,t.source_axiom_resolved_endpoints));
  check(t.module+" imported audit axiom commands exact complete set",exact(auditCommands,t.endpoints)&&exact(auditCommands,t.audit_axiom_commands));
  check(t.module+" explicit imported exact numeric count",typeof report.explicit_imported_types==="number"&&report.explicit_imported_types===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length&&allow.explicit_imported_types_representation_per_module[t.module]==="exact-count");
  check(t.module+" exact standard schema and representation",report.schema==="p196-independent-source-api-review-v1"&&t.source_review_representation==="standard-endpoint-maps-trimmed"&&allow.per_module[t.module]===report.schema&&allow.representation_per_module[t.module]===t.source_review_representation);
  check(t.module+" direct source imports exact",exact(source.split("\n").filter(line=>line.startsWith("import ")).map(line=>line.slice(7)),t.imports));
  check(t.module+" preparation does not edit source/audit",t.source_or_audit_edited===false&&t.native_status==="SOURCE_REVIEWED_UNCOMPILED");
  if(i===0){
   const sourcePrefix=source.slice(0,-224),auditPrefix=audit.slice(0,-224),suffix=source.slice(-224),auditSuffix=audit.slice(-224);
   check("Task16 exact original8698 source prefix",eq(H(sourcePrefix),pin(report.original_source)));
   check("Task16 exact original980 audit prefix",eq(H(auditPrefix),pin(report.original_audit)));
   check("Task16 same224 diagnostic suffix",suffix===auditSuffix&&H(suffix).bytes===224&&suffix==="\n"+t.endpoints.map(e=>"#print axioms "+e).join("\n")+"\n");
   check("Task16 original whole math authority retained",report.original_source.commit==="4752fac4016e45aad500d10cc0aeb0f637393463"&&report.original_mathematical_review.report.commit==="5fcbb6ba3c90d554f59af21fddeb9a0d251a9cd4");
  }
 }


 function assigned(c,name){
  const start=c.indexOf("\n"+name+"=")+1;if(start===0)throw Error("Missing assignment "+name);const valueStart=start+name.length+1;let end=c.indexOf("\n",valueStart),first=c[valueStart];
  if(first==="{"||first==="["){let depth=0,str=false,esc=false;for(let i=valueStart;i<c.length;i++){const ch=c[i];if(str){if(esc)esc=false;else if(ch==="\\")esc=true;else if(ch==='"')str=false;}else{if(ch==='"')str=true;else if(ch==="{"||ch==="[")depth++;else if(ch==="}"||ch==="]"){depth--;if(!depth){end=i+1;break;}}}}}
  return JSON.parse(c.slice(valueStart,end));
 }
 const pins=assigned(controller,"INPUT_PINS"),oldPins=assigned(oldController,"INPUT_PINS");
 check("Exact61 INPUT_PINS keys retained",Object.keys(pins).length===61&&exact(Object.keys(pins),Object.keys(oldPins))&&exact(oldPins,m.baseline_input_pins));
 check("Expected controller modules exactly current3",exact(assigned(controller,"EXPECTED_MODULES"),moduleOrder));
 check("Expected controller endpoints exactly current7",exact(assigned(controller,"EXPECTED_ENDPOINTS"),endpointOrder));
 const descriptorHash=H(canonical(targets)).sha256;
 check("Python canonical target descriptor matches",assigned(controller,"TARGET_DESCRIPTOR_SHA")===descriptorHash&&contract.target_descriptor_sha256===descriptorHash&&ready.target_descriptor_sha256===descriptorHash);
 const roles=contract.roles,oldRoles=m.baseline_roles;
 check("Current64 roles retain exact role names",Object.keys(roles).length===64&&exact(Object.keys(roles),Object.keys(oldRoles)));
 const changedRoles=[];
 for(const [role,row]of Object.entries(roles)){
  const old=oldRoles[role],relative=local(row.path),body=files["current/"+relative];
  check("Current role path "+role,row.path===m.prefix+"/"+old.path.slice(m.baseline_prefix.length+1));
  if(typeof body==="string")check("Current role complete body pin "+role,eq(H(body),pin(row)));
  else check("Unchanged role exact inherited pin "+role,eq(pin(row),pin(old)));
  if(!eq(pin(row),pin(old)))changedRoles.push(role);
 }
 check("Only nine current role identities change",exact(changedRoles.sort(),["controller","workflow","project_closure","origin_cache_adapter","origin_cache_binding","origin_cache_manifest","source_review_schema_allowlist","source_review_contract","full_type_inventory"].sort()),changedRoles);
 for(const [path,expected]of Object.entries(pins)){
  const body=files["current/"+path],role=Object.values(roles).find(r=>r.path===m.prefix+"/"+path);
  check("INPUT_PINS complete role binding "+path,!!role&&eq(expected,pin(role)));
  if(typeof body==="string")check("INPUT_PINS current full body "+path,eq(expected,H(body)));
  else check("INPUT_PINS unmodified inherited body identity "+path,eq(expected,oldPins[path]));
 }
 const ledger=j("current/FUNCTION_BINDINGS.json"),beforeBlocks=receiverBlocks(oldController),afterBlocks=receiverBlocks(controller),beforeMethods=methods(oldController),afterMethods=methods(controller);
 check("Exact28 controller blocks",Object.keys(beforeBlocks).length===28&&exact(Object.keys(beforeBlocks),Object.keys(afterBlocks))&&ledger.controller.length===28);
 for(const row of ledger.controller)check("Current function body "+row.name,eq(H(beforeBlocks[row.name]),row.before)&&eq(H(afterBlocks[row.name]),row.after)&&row.literal===(beforeBlocks[row.name]===afterBlocks[row.name]));
 check("Exactly24 literal controller blocks",ledger.controller.filter(row=>row.literal).length===24);
 check("Exactly7 native methods",Object.keys(beforeMethods).length===7&&exact(Object.keys(beforeMethods),Object.keys(afterMethods)));
 for(const row of ledger.native_methods)check("Current native method "+row.name,eq(H(beforeMethods[row.name]),row.before)&&eq(H(afterMethods[row.name]),row.after)&&row.literal===(beforeMethods[row.name]===afterMethods[row.name]));
 check("Exactly6 literal native methods",ledger.native_methods.filter(row=>row.literal).length===6&&ledger.native_methods.filter(row=>!row.literal)[0].name==="execute");
 check("Literal complete native stage5290",beforeMethods.stage===afterMethods.stage&&H(afterMethods.stage).bytes===5290&&eq(H(afterMethods.stage),ledger.native_stage.after));
 check("Literal complete prepare42510",beforeBlocks.prepare===afterBlocks.prepare&&H(afterBlocks.prepare).bytes===42510);
 check("Literal original import restoration5581",beforeBlocks.restore_original_imports===afterBlocks.restore_original_imports&&H(afterBlocks.restore_original_imports).bytes===5581);
 check("All proof resource/official-checker methods literal",beforeBlocks.native_limits===afterBlocks.native_limits&&beforeBlocks.child_limits===afterBlocks.child_limits&&beforeMethods.__init__===afterMethods.__init__&&beforeMethods.require_integrity===afterMethods.require_integrity);
 const readerBefore=receiverBlocks(f("baseline/git_origin_cache.py")),readerAfter=receiverBlocks(f("current/git_origin_cache.py"));
 for(const name of Object.keys(readerBefore))check("Literal cache reader callable "+name,readerBefore[name]===readerAfter[name]);
 check("Literal14 provider/restorer/validator programs",ledger.restoration_programs.length===14&&ledger.restoration_programs.every(row=>{const old=m.baseline_listing.find(x=>x.name===row.path),current=Object.values(roles).find(r=>r.path===m.prefix+"/"+row.path);return row.literal===true&&old&&current&&old.sha===row.git_blob&&current.git_blob===row.git_blob&&old.size===row.bytes&&current.bytes===row.bytes;}));
 const inheritance=j("current/INHERITANCE.json"),changedPaths=new Set(delta.file_pairs.map(row=>row.path).concat(["GIT_ORIGIN_CACHE_MANIFEST.json","CONTROL_DELTA.json","AUTHOR_CHECKS.json"]));
 check("Current inheritance is not historical cohort authority",inheritance.current_prefix===m.prefix&&inheritance.actual_data_snapshot===m.actual_data_snapshot&&inheritance.current_cache_addresses===450&&inheritance.current_origin_count===89&&inheritance.current_opaque_count===44);
 check("Current inheritance links exclude modified files",inheritance.inherited_links.every(row=>!changedPaths.has(row.path)));
 for(const row of inheritance.inherited_links){const old=m.baseline_listing.find(x=>x.name===row.path);check("Inherited actual Git leaf "+row.path,!!old&&old.sha===row.sha&&(row.type==="tree"||old.size===row.bytes));}
 check("Current source/control author disclosure",/native117_retry/.test(contract.author_disclosure)&&/Root and R134/.test(contract.author_disclosure));
 check("No new restoration append or mathematical edit",delta.restoration_program_changes===0&&delta.selected_math_changes===0&&delta.review_scope.old_modules===122&&delta.review_scope.new_modules===3&&delta.review_scope.new_endpoints===7&&delta.review_scope.new_native_stages===9&&delta.review_scope.prospective_modules===125);
 return {schema:"p196-next-three-union122-author-checks-v1",status:failed.length?"AUTHOR_SOURCE_CHECK_FAILED":"AUTHOR_SOURCE_PASS_CURRENT_CONTROLS_PENDING",checks_passed:checks.filter(c=>c.passed).length,checks_failed:failed.length,checks,failures:failed,
  qualification:"These are current author source, exact-delta, type-map and provenance checks. No Python, Lean, native subprocess, original/log/archive/opaque body request, accepted proof replay, graph census, ref mutation or activation is performed. Actual source identity and both independent runtime controls are separate gates.",
  original_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0,original196_status:"UNDECIDED"};
}

module.exports={checkNext3};
