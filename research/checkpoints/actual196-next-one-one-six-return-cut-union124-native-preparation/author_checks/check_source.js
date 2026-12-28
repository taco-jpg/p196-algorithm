const {H}=require("./hash_runtime.js");
function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function canonical(value){return JSON.stringify(stable(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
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


function receiverBlocks(s){const d=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(d.map((m,i)=>[m[1],s.slice(m.index,d[i+1]?.index??s.length)]));}
function methods(s){const b=receiverBlocks(s).NativeGate,d=[...b.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(d.map((m,i)=>[m[1],b.slice(m.index,d[i+1]?.index??b.length)]));}
function diffJson(b,a,p=[]){if(JSON.stringify(b)===JSON.stringify(a))return[];const obj=x=>x&&typeof x==="object"&&!Array.isArray(x);if(obj(b)&&obj(a)){let out=[];for(const k of new Set([...Object.keys(b),...Object.keys(a)])){const be=Object.hasOwn(b,k),ae=Object.hasOwn(a,k);if(!be||!ae)out.push({path:p.concat(k),before_exists:be,after_exists:ae,...(be?{before:b[k]}:{}),...(ae?{after:a[k]}:{})});else out.push(...diffJson(b[k],a[k],p.concat(k)));}return out;}return[{path:p,before_exists:true,after_exists:true,before:b,after:a}];}
function applyFrames(input,frames,inverse=false){let x=JSON.parse(JSON.stringify(input));for(const f of inverse?[...frames].reverse():frames){const from=inverse?"after":"before",to=inverse?"before":"after";if(!f.path.length){if(JSON.stringify(x)!==JSON.stringify(f[from]))throw Error("Root frame");x=JSON.parse(JSON.stringify(f[to]));continue;}let at=x;for(const k of f.path.slice(0,-1))at=at[k];const k=f.path.at(-1);if(Object.hasOwn(at,k)!==f[from+"_exists"]||(f[from+"_exists"]&&JSON.stringify(at[k])!==JSON.stringify(f[from])))throw Error("Frame precondition");if(f[to+"_exists"])at[k]=JSON.parse(JSON.stringify(f[to]));else delete at[k];}return x;}
function objectOrders(b,a,p=[]){const obj=x=>x&&typeof x==="object"&&!Array.isArray(x);if(!obj(b)||!obj(a))return[];const out=[];if(JSON.stringify(Object.keys(b))!==JSON.stringify(Object.keys(a)))out.push({path:p,before:Object.keys(b),after:Object.keys(a)});for(const k of Object.keys(b))if(Object.hasOwn(a,k))out.push(...objectOrders(b[k],a[k],p.concat(k)));return out;}
function restoreOrders(input,orders,inverse=false){const key=inverse?"before":"after",by=new Map(orders.map(o=>[JSON.stringify(o.path),o[key]]));function walk(x,p=[]){if(Array.isArray(x))return x.map((v,i)=>walk(v,p.concat(i)));if(!x||typeof x!=="object")return x;const order=by.get(JSON.stringify(p))||Object.keys(x);if(order.length!==Object.keys(x).length||order.some(k=>!Object.hasOwn(x,k)))throw Error("Order keys");return Object.fromEntries(order.map(k=>[k,walk(x[k],p.concat(k))]));}return walk(input);}

function pyAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m"),m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 const start=m.index+m[0].length;let end=start,quote=null,escape=false,depth=0,started=false;
 for(;end<source.length;end++){const c=source[end];
  if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}
  if(c==='"'||c==="'"){quote=c;started=true;continue;}
  if("([{".includes(c)){depth++;started=true;}else if(")]}".includes(c)){depth--;if(depth===0){end++;break;}}
  else if(c==="\n"&&depth===0)break;else if(!/\s/.test(c))started=true;
 }
 const raw=source.slice(start,end).trimEnd();return{name,from:m.index,to:start+raw.length,raw,whole:source.slice(m.index,start+raw.length)};
}
function pyJSON(raw){return JSON.parse(raw.replace(/\bNone\b/g,"null").replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false"));}
function pyDump(v,indent=1){return JSON.stringify(v,null,indent).replace(/\bnull\b/g,"None").replace(/\btrue\b/g,"True").replace(/\bfalse\b/g,"False");}


function checkNext123(files) {
 const checks=[], test=(id,pass)=>{checks.push({id,passed:!!pass});if(!pass)throw Error(id);};
 const eq=(a,b)=>canonical(a)===canonical(b), parse=k=>JSON.parse(files[k]);
 const b=n=>files["baseline/"+n], c=n=>files["current/"+n], bound=n=>files["bound/"+n];
 const delta=parse("current/CONTROL_DELTA.json"),md=parse("current/METADATA_DELTA.json"),scope=parse("current/scope.json"),targets=parse("current/RUNTIME_TARGETS.json"),contract=parse("current/CONTROL_REVIEW_CONTRACT.json");
 const controller=c("prepare_next_history_gate.py"),base=b("prepare_next_history_gate.py");
 const textFrames=(input,frames,reverse,label)=>{
  let out=input;
  for(const x of reverse?[...frames].reverse():frames){const from=reverse?x.after:x.before,to=reverse?x.before:x.after;
   test(label+" occurrence "+x.id,out.split(from).length-1===x.count);
   if(x.before_pin)test(label+" before pin "+x.id,eq(H(x.before),x.before_pin));
   if(x.after_pin)test(label+" after pin "+x.id,eq(H(x.after),x.after_pin));
   out=out.split(from).join(to);
  }return out;
 };
 test("complete controller forward",textFrames(base,delta.controller_frames,false,"controller forward")===controller);
 test("complete controller inverse",textFrames(controller,delta.controller_frames,true,"controller inverse")===base);
 test("controller pin",eq(H(controller),delta.controller_after));
 for(const h of delta.helper_frames){
  const frames=h.substitutions.map((x,i)=>({...x,id:h.file+"-"+i}));
  test("complete helper forward "+h.file,textFrames(b(h.file),frames,false,"helper forward")===c(h.file));
  test("complete helper inverse "+h.file,textFrames(c(h.file),frames,true,"helper inverse")===b(h.file));
 }
 const rest=c("restore_received_task16.py"),donor=files["donor/restore_received_width_eleven.py"];
 test("complete installer forward",textFrames(donor,delta.new_restorer.frames,false,"installer forward")===rest);
 test("complete installer inverse",textFrames(rest,delta.new_restorer.frames,true,"installer inverse")===donor);
 for(const p of md.pairs){
  test("JSON original pin "+p.file,eq(H(b(p.file)),p.before));
  test("JSON current pin "+p.file,eq(H(c(p.file)),p.after));
  const bj=JSON.parse(b(p.file)),aj=JSON.parse(c(p.file));
  test("whole JSON forward "+p.file,JSON.stringify(restoreOrders(applyFrames(bj,p.frames),p.key_orders),null,2)+"\n"===c(p.file));
  test("whole JSON inverse "+p.file,JSON.stringify(restoreOrders(applyFrames(aj,p.frames,true),p.key_orders,true),null,2)+"\n"===b(p.file));
 }
 const bb=receiverBlocks(base),cb=receiverBlocks(controller),bm=methods(base),cm=methods(controller);
 const changed=["load_scope","bind_control_review","preflight","prepare","NativeGate"];
 test("exact28 blocks",Object.keys(bb).length===28&&eq(Object.keys(bb),Object.keys(cb)));
 for(const k of Object.keys(bb))test("bounded block "+k,changed.includes(k)?bb[k]!==cb[k]:bb[k]===cb[k]);
 test("exact7 native methods",Object.keys(bm).length===7&&eq(Object.keys(bm),Object.keys(cm)));
 for(const k of Object.keys(bm))test("bounded native method "+k,["__init__","execute"].includes(k)?bm[k]!==cm[k]:bm[k]===cm[k]);
 test("exact5290 stage",cm.stage===bm.stage&&H(cm.stage).bytes===5290);
 for(const v of ['FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]',"CAP=8*1024**3","BUDGET=1200",'FREEZE_FIELDS={"status","source_commit","activation_base","root_control_review","independent_control_review"}'])test("strict inherited "+v,base.includes(v)&&controller.includes(v));
 const assignment=(s,n)=>pyAssignment(s,n).raw, literal=(s,n)=>pyJSON(assignment(s,n));
 for(const m of base.matchAll(/^(EXPECTED_[A-Z0-9_]+)\s*=/gm)){const n=m[1];if(["EXPECTED_MODULES","EXPECTED_ENDPOINTS","EXPECTED_OLD_MODULES"].includes(n))continue;test("literal provider constant "+n,assignment(base,n)===assignment(controller,n));}
 test("base122 array preserved",assignment(base,"EXPECTED_OLD_MODULES")===assignment(controller,"EXPECTED_UNION122_MODULES"));
 const task16="P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound";
 test("new target set",targets.length===2&&eq(targets.map(x=>x.module),literal(controller,"EXPECTED_MODULES"))&&!targets.some(x=>x.module===task16));
 test("new five endpoints",targets.reduce((n,x)=>n+x.endpoints.length,0)===5&&eq(targets.flatMap(x=>x.endpoints),literal(controller,"EXPECTED_ENDPOINTS")));
 test("scope counts",scope.new_module_count===2&&scope.new_endpoint_count===5&&scope.new_native_stages===6&&scope.old_module_count===123&&scope.provider_union_count===123);
 test("scope exact targets",eq(scope.targets,targets));
 test("scope unarmed",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 test("ready source inputs",literal(controller,"RECOVERY_INPUTS_READY")===true&&scope.received_task16_restoration_binding_pending===false&&scope.portable_provider_ready_count===123);
 test("target descriptor digest",H(canonical(targets)).sha256===literal(controller,"TARGET_DESCRIPTOR_SHA")&&contract.target_descriptor_sha256===literal(controller,"TARGET_DESCRIPTOR_SHA"));
 const inv=parse("current/FULL_TYPE_INVENTORY.json"),allow=parse("current/SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 const adapterSchema=/schemas\["schema"\]\s*==\s*"([^"]+)"/.exec(c("source_review_contract.py"));
 const controllerSchema=/schemas\["schema"\]\s*==\s*"([^"]+)"/.exec(cb.preflight);
 test("independent regression: adapter current allowlist schema",!!adapterSchema&&adapterSchema[1]===allow.schema);
 test("independent regression: controller current allowlist schema",!!controllerSchema&&controllerSchema[1]===allow.schema);
 test("independent regression: exact next-two schema",allow.schema==="p196-next-two-source-review-schema-allowlist-v1");
 const correction=parse("current/RUNTIME_SCHEMA_CORRECTION.json");
 test("independent blocker disclosure",correction.reviewer==="R134 /root/verification_access"&&correction.superseded_core==="ece455e5cf719638f652861ed742f6c121456856");
 for(const x of correction.workflow_display_frames)test("current workflow display "+x.id,c("research-serotine95-next-history.yml.txt").includes(x.after)&&!c("research-serotine95-next-history.yml.txt").includes(x.before));
 test("full inventory2/5",inv.new_module_count===2&&inv.new_endpoint_count===5&&inv.modules.length===2);
 const prefix=md.current_prefix;
 for(const [i,t] of targets.entries()){
  const source=c(t.source_path.slice(prefix.length+1)),audit=c(t.audit_path.slice(prefix.length+1)),reportText=c(t.original_source_review.local_file),r=JSON.parse(reportText),api=extractNative119(source,audit,t.module);
  test(t.module+" source pin",eq(H(source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
  test(t.module+" audit pin",eq(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  test(t.module+" report pin",eq(H(reportText),{bytes:t.original_source_review.bytes,sha256:t.original_source_review.sha256,git_blob:t.original_source_review.git_blob}));
  test(t.module+" current genuine",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.blockers.length===0);
  test(t.module+" current origins",r.reviewed_commit===t.review_snapshot_commit&&r.source_origin_commit===t.source_origin_commit&&r.audit_origin_commit===t.audit_origin_commit&&r.source_origin_path===t.source_origin_path&&r.audit_origin_path===t.audit_origin_path);
  test(t.module+" explicit numeric count",typeof t.explicit_imported_types==="number"&&t.explicit_imported_types===t.endpoints.length&&r.explicit_imported_types===t.endpoints.length);
  test(t.module+" exact endpoint set",eq(Object.keys(api.full_public_types),t.endpoints));
  for(const endpoint of t.endpoints)test("exact imported caller "+endpoint,api.calls[endpoint].endpoint===endpoint&&eq(api.calls[endpoint].args,api.argument_order[endpoint]));
  for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
   test(t.module+" genuine "+field,eq(api[field],r[field]));test(t.module+" inventory "+field,eq(api[field],inv.modules[i][field]));
  }
  test(t.module+" schema allowlist",allow.per_module[t.module]===r.schema&&allow.representation_per_module[t.module]==="standard-endpoint-maps-trimmed"&&allow.explicit_imported_types_representation_per_module[t.module]==="exact-count"&&allow.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit);
  test(t.module+" exact imports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports));
  test(t.module+" axiom source commands",[...source.matchAll(/^#print axioms /gm)].length===t.endpoints.length);
  test(t.module+" axiom audit commands",[...audit.matchAll(/^#print axioms /gm)].length===t.endpoints.length);
  test(t.module+" measured tactics repaired",!/\bby_contra\b|\bnorm_num\b|\bsorry\b|\badmit\b/.test(source));
 }
 const u0=parse("baseline/PROVIDER_UNION122.json"),u=parse("current/PROVIDER_UNION123.json"),plan=parse("current/EXTRA_RECEIVED_TASK16_PLAN.json"),cas=parse("current/received-task16-groups/run-52229843513/CASE.json"),desc=parse("received/descriptor.json"),batch=parse("received/batch.json");
 test("base122 union preserved",eq(plan.base_union_pin,H(b("PROVIDER_UNION122.json"))));
 test("complete123 pin",eq(plan.complete_union_pin,H(c("PROVIDER_UNION123.json"))));
 test("123 unique provider rows",u.provider_count===123&&u.source_object_files===246&&u.providers.length===123&&new Set(u.order).size===123&&eq(u.order,u.providers.map(x=>x.module)));
 for(let i=0;i<122;i++)test("literal provider "+u0.providers[i].module,eq(u.providers[i],u0.providers[i]));
 test("only Task16 appended",u.providers[122].module===task16&&u.order[122]===task16&&u.providers[122].restoration==="received_task16"&&u.providers[122].accepted_key===null&&u.providers[122].acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
 test("Task16 pair authority",eq(desc.providers[task16].source,{bytes:u.providers[122].source.bytes,sha256:u.providers[122].source.sha256})&&eq(desc.providers[task16].object,{bytes:u.providers[122].object.bytes,sha256:u.providers[122].object.sha256}));
 test("ready installer plan",plan.schema==="p196-next2-received-task16-restoration-plan-v1"&&plan.status==="VERIFIED_RECEIVED_MEMBERS"&&plan.provider_count_before===122&&plan.provider_count_after===123&&plan.source_object_files_before===244&&plan.source_object_files_after===246&&plan.groups.length===1);
 for(const name of ["PLAN_PIN","COMPLETE_UNION_PIN","BASE_UNION_PIN"])test("installer constant "+name,eq(literal(rest,name),name==="PLAN_PIN"?H(c("EXTRA_RECEIVED_TASK16_PLAN.json")):name==="COMPLETE_UNION_PIN"?H(c("PROVIDER_UNION123.json")):H(b("PROVIDER_UNION122.json"))));
 test("fixed installer caps",literal(rest,"MAX_OBJECT_BYTES")===8388608&&literal(rest,"MAX_METADATA_BYTES")===1048576&&literal(rest,"MAX_TOTAL_BYTES")===16777216&&eq(plan.limits,{max_object_bytes:8388608,max_metadata_bytes:1048576,max_total_bytes:16777216}));
 test("unchanged validator pin",assignment(rest,"VALIDATOR_PIN")===assignment(donor,"VALIDATOR_PIN"));
 test("ten selected members and three receipts",cas.selected_member_count===10&&desc.selected_member_count===10&&desc.original_stage_receipts===3&&Object.keys(desc.carrier.members).length===10&&batch.selected_member_count===10&&batch.original_stage_receipts===3&&batch.full_endpoint_count===2);
 for(const key of ["case_id","purpose","original","original_partition","original_source_packet_commit","dependency_context_sha256","expected_old_objects"])test("descriptor case "+key,eq(desc[key],cas[key]));
 test("exact accepted records",eq(desc.accepted_records,cas.providers.map(x=>x.accepted_record)));
 test("exact accepted types",eq(desc.full_public_types,Object.fromEntries(cas.providers.map(x=>[x.module,x.full_type]))));
 test("actual descriptor group",eq(plan.groups[0].descriptor_origin,u.received_group_descriptor)&&eq(plan.groups[0].carrier,desc.carrier)&&eq(plan.groups[0].case_origin,desc.case_origin)&&eq(plan.groups[0].receiver_identity,desc.receiver)&&eq(batch.groups[0].descriptor_origin,plan.groups[0].descriptor_origin));
 test("case pin",eq(plan.groups[0].case_pin,H(c("received-task16-groups/run-52229843513/CASE.json"))));
 test("old context count122",cas.original_old_module_count===122&&desc.historical_context_provider_count===122);
 const by=Object.fromEntries(u0.providers.map(x=>[x.module,x]));
 for(const [m,p] of Object.entries(cas.expected_old_objects))test("original object context "+m,eq(p,{bytes:by[m].object.bytes,sha256:by[m].object.sha256}));
 const provider=cas.providers[0];
 for(const dep of provider.imports)for(const role of ["source","object"])test("direct Task16 import "+dep+" "+role,eq(provider.direct_dependency_pins[dep][role],{bytes:by[dep][role].bytes,sha256:by[dep][role].sha256}));
 for(const [i,role] of ["compile","replay","audit"].entries()){
  const text=files["received/members/"+task16+"/"+role+"_receipt"];
  test("original receipt hash "+role,H(text).sha256===provider.accepted_record.stage_receipts.find(x=>x.name==="01-"+role).sha256);
  test("complete original receipt "+role,eq(JSON.parse(text),provider.saved_stage_records[i]));
 }
 for(const [key,o] of Object.entries(desc.carrier.members)){
  test("received member origin "+key,o.commit===desc.carrier.commit&&o.path===cas.output_prefix+"/members/"+o.original_member);
  if(!key.endsWith("/object"))test("whole ordinary member "+key,eq(H(files["received/members/"+key]),{bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob}));
 }
 test("no accepted process",plan.original_endpoint_requests===0&&plan.accepted_proof_replays===0&&plan.native_processes===0&&plan.ref_mutations===0&&desc.accepted_proof_processes===0&&desc.native_processes===0&&desc.ref_mutations===0);
 test("received data total cap",plan.measured_selected_and_descriptor_bytes===Object.values(desc.carrier.members).reduce((n,x)=>n+x.bytes,H(files["received/descriptor.json"]).bytes)&&plan.measured_selected_and_descriptor_bytes<16777216);
 const project=parse("current/PROJECT_CLOSURE.json"),oldProject=parse("baseline/PROJECT_CLOSURE.json");
 test("project125 order and edges literal",project.project_order.length===125&&eq(project.project_order,oldProject.project_order)&&eq(project.project_edges,oldProject.project_edges));
 test("project reclassification only",project.old_module_count===123&&project.new_module_count===2&&project.new_endpoint_count===5&&project.new_native_stages===6&&eq(project.old_modules.map(x=>typeof x==="string"?x:x.module),u.order));
 const cache=parse("current/GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=parse("baseline/GIT_ORIGIN_CACHE_MANIFEST.json");
 test("cache467/97/45",cache.entries.length===467&&Object.keys(cache.original_api_commits).length===97&&cache.entries.filter(x=>x.content_kind==="opaque_binary").length===45);
 for(let i=0;i<452;i++){const e=JSON.parse(JSON.stringify(oldCache.entries[i]));e.cache_path=e.cache_path.replace(md.cache_delta.baseline_prefix,md.cache_delta.current_prefix);test("literal inherited cache "+i,eq(e,cache.entries[i]));}
 for(const [commit,v] of Object.entries(oldCache.original_api_commits))test("literal original metadata "+commit,eq(cache.original_api_commits[commit],v));
 test("exact cache append",eq(cache.entries.slice(452),md.cache_delta.added_entries)&&Object.keys(md.cache_delta.added_original_commits).length===6);
 const cd=md.cache_delta,headerKeys=Object.keys(oldCache).filter(k=>!["entries","original_api_commits"].includes(k)),oldHeader=Object.fromEntries(headerKeys.map(k=>[k,oldCache[k]]));
 const nextHeader=restoreOrders(applyFrames(oldHeader,cd.header_frames),cd.header_key_orders);
 const forwardCache=JSON.parse(JSON.stringify(oldCache));Object.assign(forwardCache,nextHeader);
 forwardCache.entries=forwardCache.entries.map(e=>({...e,cache_path:e.cache_path.replace(cd.baseline_prefix,cd.current_prefix)})).concat(cd.added_entries);
 Object.assign(forwardCache.original_api_commits,cd.added_original_commits);
 test("whole cache manifest forward",JSON.stringify(forwardCache,null,2)+"\n"===c("GIT_ORIGIN_CACHE_MANIFEST.json"));
 const reverseCache=JSON.parse(JSON.stringify(cache)),currentHeader=Object.fromEntries(Object.keys(cache).filter(k=>!["entries","original_api_commits"].includes(k)).map(k=>[k,cache[k]]));
 Object.assign(reverseCache,restoreOrders(applyFrames(currentHeader,cd.header_frames,true),cd.header_key_orders,true));
 reverseCache.entries=reverseCache.entries.slice(0,452).map(e=>({...e,cache_path:e.cache_path.replace(cd.current_prefix,cd.baseline_prefix)}));
 for(const k of Object.keys(cd.added_original_commits))delete reverseCache.original_api_commits[k];
 test("whole cache manifest inverse",JSON.stringify(reverseCache,null,2)+"\n"===b("GIT_ORIGIN_CACHE_MANIFEST.json"));
 const cab=parse("current/ORIGIN_CACHE_BINDING.json"),gitLeaves=JSON.parse(bound("binding/ACTUAL_GIT_LEAVES.json")),id=JSON.parse(bound("binding/ACTUAL_SOURCE_BINDING.json"));
 test("actual DATA binding",cab.snapshot_commit===id.ready_data_core&&cab.snapshot_tree===id.ready_data_tree&&cab.address_count===467&&cab.original_api_commit_count===97&&cab.opaque_member_count===45&&eq(cab.manifest_origin,{commit:cab.snapshot_commit,path:prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json",...H(c("GIT_ORIGIN_CACHE_MANIFEST.json"))}));
 let tree=cab.snapshot_tree;
 for(const p of cab.snapshot_cache_path_chain){test("connected cache tree "+p.path,p.tree===tree&&p.type==="tree"&&p.mode==="040000");tree=p.sha;}
 test("actual cache subtree",tree===cab.snapshot_cache_tree);
 for(const e of cache.entries.slice(452)){
  const actual=gitLeaves.new_cache_leaves.find(x=>x.origin.path===e.cache_path);
  test("actual new cache leaf "+e.original_commit+"/"+e.original_path,!!actual&&!!actual.actual_leaf&&actual.actual_leaf.sha===e.expected.git_blob_sha1&&actual.actual_leaf.size===e.expected.bytes);
  test("complete current cache path "+e.original_path,actual.actual_path_chain.length===actual.origin.path.split("/").length);let atr=id.ready_data_tree;for(const node of actual.actual_path_chain){test("connected current cache path "+e.original_path+" "+node.path,node.parent_tree_sha===atr);atr=node.sha;}test("complete current cache final leaf "+e.original_path,atr===e.expected.git_blob_sha1);
  let tr=e.original_root_tree;
  for(const p of e.original_path_chain){test("origin path "+e.original_commit+" "+p.path,p.parent_tree_sha===tr);tr=p.sha;}
  test("original leaf "+e.original_path,tr===e.expected.git_blob_sha1&&e.original_leaf.sha===tr);
 }
 const pins=literal(controller,"INPUT_PINS"),oldPins=literal(base,"INPUT_PINS");
 test("65 input pins and68 roles",Object.keys(pins).length===65&&Object.keys(contract.roles).length===68&&gitLeaves.roles.length===68);
 for(const [name,p] of Object.entries(pins)){
  const actual=gitLeaves.roles.find(x=>x.path===prefix+"/"+name);
  test("actual input leaf "+name,!!actual&&actual.git_blob===p.git_blob&&actual.bytes===p.bytes);
  if(files["current/"+name]!==undefined)test("whole input pin "+name,eq(H(c(name)),p));
 }
 const allowedPinChanges=["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","source_review_contract.py"];
 for(const [name,p] of Object.entries(oldPins))test("bounded inherited input "+name,allowedPinChanges.includes(name)||eq(pins[name],p));
 for(const [role,p] of Object.entries(contract.roles)){
  const a=gitLeaves.roles.find(x=>x.role===role);test("actual control role "+role,!!a&&eq({path:a.path,bytes:a.bytes,sha256:a.sha256,git_blob:a.git_blob},p));test("complete current role path "+role,a.actual_path_chain.length===a.path.split("/").length);let tr=id.source_tree;for(const node of a.actual_path_chain){test("connected role "+role+" "+node.path,node.parent_tree_sha===tr);tr=node.sha;}test("role final leaf "+role,tr===a.git_blob);
 }
 const bc=JSON.parse(bound("CONTROL_REVIEW_CONTRACT.json")),br=JSON.parse(bound("READINESS.json"));
 test("exact source-bound contract",bc.reviewed_commit===id.source_core&&bc.source_identity_binding_pending===false&&eq(bc.roles,contract.roles)&&bc.current_approval===false);
 test("unarmed current readiness",br.source_core===id.source_core&&br.current_source_identity_bound===true&&br.activation_allowed===false&&br.current_control_reviews_complete===false&&br.recovery_inputs_ready===true);
 test("two distinct controls required",eq(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true&&contract.author_disclosure.current_control_author_excluded===true);
 test("native six-stage boundary",cm.execute.includes("assert len(self.receipts)==6 and len(self.accepted)==2")&&cm.execute.includes('"endpoint_count":5,"explicit_imported_types":5')&&cm.execute.includes('"old_source_object_files_unchanged":246'));
 test("prepare preserves old122 snapshot",cb.prepare.includes("old122_snapshot=canonical_json(old)")&&cb.prepare.includes('assert canonical_json({m:old[m] for m in EXPECTED_UNION122_MODULES})==old122_snapshot'));
 test("Task16 never selected",cb.prepare.includes("assert module not in old and module not in EXPECTED_MODULES")&&literal(controller,"EXPECTED_TASK16_MODULES").length===1);
 test("source intake no new receiving",parse("current/SOURCE_INTAKE_STATE.json").receiving_required===false&&scope.receiver_original_requests_in_this_gate===0&&scope.old_builds===0&&scope.old_replays===0);
 return {schema:"p196-next-two-union123-author-checks-v1",status:"SOURCE_PREPARED_CURRENT_CONTROLS_PENDING",checks_passed:checks.length,checks_failed:0,checks,source_math_replayed:false,original_endpoint_requests:0,original_parser_invocations:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0,original196_status:"UNDECIDED"};
}
module.exports={checkNext123};
