const {H}=require("./hash_runtime.js");
function pythonAssignment(source,name){
 const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(source);if(!m)throw Error("No assignment "+name);
 const start=m.index+m[0].length;let i=start,depth=0,quote=null,escape=false;
 if(!"[{(".includes(source[i])){i=source.indexOf("\n",i);if(i<0)i=source.length;}else{for(;i<source.length;i++){const ch=source[i];if(quote){if(escape)escape=false;else if(ch==="\\")escape=true;else if(ch===quote)quote=null;}else if(ch==='"'||ch==="'")quote=ch;else if("[{(".includes(ch))depth++;else if("]})".includes(ch)){depth--;if(depth===0){i++;break;}}}}
 return {start:m.index,end:i,text:source.slice(m.index,i),value:source.slice(start,i)};
}
function sfSorted(x){return Array.isArray(x)?x.map(sfSorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sfSorted(x[k])])):x;}
function sfPythonJson(x){return (JSON.stringify(sfSorted(x),null,2)+"\n").replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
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

function n122Clone(x){return JSON.parse(JSON.stringify(x));}
function n122Equal(x,y){return JSON.stringify(x)===JSON.stringify(y);}
function n122JsonDelta(before,after,path=[]){
 const ops=[];
 function walk(a,b,p){
  if(n122Equal(a,b))return;
  if(Array.isArray(a)&&Array.isArray(b)){
   if(a.length===b.length){for(let i=0;i<a.length;i++)walk(a[i],b[i],[...p,i]);return;}
   let left=0;while(left<Math.min(a.length,b.length)&&n122Equal(a[left],b[left]))left++;
   let tail=0;while(tail<Math.min(a.length,b.length)-left&&n122Equal(a[a.length-1-tail],b[b.length-1-tail]))tail++;
   ops.push({op:"splice",path:p,index:left,before:a.slice(left,a.length-tail),after:b.slice(left,b.length-tail)});return;
  }
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
   const ak=Object.keys(a),bk=Object.keys(b),intermediate=ak.filter(k=>Object.prototype.hasOwnProperty.call(b,k));
   for(const k of ak){if(!Object.prototype.hasOwnProperty.call(b,k))ops.push({op:"remove",path:[...p,k],before:a[k],index:ak.slice(0,ak.indexOf(k)).filter(x=>Object.prototype.hasOwnProperty.call(b,x)).length});else walk(a[k],b[k],[...p,k]);}
   for(const k of bk)if(!Object.prototype.hasOwnProperty.call(a,k)){ops.push({op:"add",path:[...p,k],after:b[k]});intermediate.push(k);}
   if(!n122Equal(intermediate,bk))ops.push({op:"order",path:p,before:intermediate,after:bk});
   return;
  }
  ops.push({op:"replace",path:p,before:a,after:b});
 }
 walk(before,after,path);return ops;
}
function n122ApplyJson(value,ops,reverse=false){
 let root=n122Clone(value);
 function get(path){return path.reduce((x,k)=>x[k],root);}
 function set(path,v){if(!path.length){root=v;return;}get(path.slice(0,-1))[path.at(-1)]=v;}
 for(const o of (reverse?[...ops].reverse():ops)){
  if(o.op==="replace"){const expected=reverse?o.after:o.before;if(!n122Equal(get(o.path),expected))throw Error("JSON replace guard");set(o.path,n122Clone(reverse?o.before:o.after));}
  else if(o.op==="splice"){const arr=get(o.path),gone=reverse?o.after:o.before,added=reverse?o.before:o.after;if(!n122Equal(arr.slice(o.index,o.index+gone.length),gone))throw Error("JSON splice guard");arr.splice(o.index,gone.length,...n122Clone(added));}
  else if(o.op==="order"){const target=get(o.path),order=reverse?o.before:o.after,prior=reverse?o.after:o.before;if(!n122Equal(Object.keys(target),prior))throw Error("JSON order guard");set(o.path,Object.fromEntries(order.map(k=>[k,target[k]])));}
  else if(o.op==="add"){const target=get(o.path.slice(0,-1)),k=o.path.at(-1);if(reverse){if(!n122Equal(target[k],o.after))throw Error("JSON inverse add");delete target[k];}else{if(Object.prototype.hasOwnProperty.call(target,k))throw Error("JSON add existing");target[k]=n122Clone(o.after);}}
  else if(o.op==="remove"){const target=get(o.path.slice(0,-1)),k=o.path.at(-1);if(reverse){if(Object.prototype.hasOwnProperty.call(target,k))throw Error("JSON inverse remove");const entries=Object.entries(target);entries.splice(o.index,0,[k,n122Clone(o.before)]);set(o.path.slice(0,-1),Object.fromEntries(entries));}else{if(!n122Equal(target[k],o.before))throw Error("JSON remove guard");delete target[k];}}
  else throw Error("Unknown JSON delta operation");
 }
 return root;
}


function checkNative122(input){
 const checks=[];
 function raw(key){const v=input.files[key];if(typeof v==="string")return v;if(v&&typeof v.content==="string")return v.content;throw Error("Missing complete ordinary text: "+key);}
 function json(key){return JSON.parse(raw(key));}
 function eq(a,b){return JSON.stringify(sfSorted(a))===JSON.stringify(sfSorted(b));}
 function check(id,condition){checks.push({id,passed:!!condition});}
 const m=input.metadata,p=m.prefix,bp=m.baseline_prefix,controller=raw("current/prepare_next_history_gate.py"),baseline=raw("baseline/prepare_next_history_gate.py");
 const scope=json("current/scope.json"),contract=json("current/CONTROL_REVIEW_CONTRACT.json"),readiness=json("current/READINESS.json"),targets=json("current/RUNTIME_TARGETS.json"),inventory=json("current/FULL_TYPE_INVENTORY.json"),schemas=json("current/SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 const targetList=Array.isArray(targets)?targets:targets.targets;
 const expectedNew=["P196.Actual196NongrowthAdjacency.SixteenNineSmallOldestForwardFourthProfile","P196.Actual196NongrowthAdjacency.TwoFourteenFourteenWidthFourteen"];
 const expectedReceived=["P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchFourthSelection","P196.Actual196NongrowthAdjacency.OneNineTwelveThreePredecessorProfile","P196.Actual196NongrowthAdjacency.SixteenNineSmallOldestGrowthSelection"];
 const oldUnion=json("baseline/PROVIDER_UNION119.json"),union=json("current/PROVIDER_UNION122.json"),project=json("current/PROJECT_CLOSURE.json"),oldProject=json("baseline/PROJECT_CLOSURE.json");
 check("Exact two current targets",eq(targetList.map(x=>x.module),expectedNew)&&eq(scope.targets,targetList));
 check("Exact two modules three endpoints six stages122 providers",scope.new_module_count===2&&scope.new_endpoint_count===3&&scope.new_native_stages===6&&scope.old_module_count===122&&scope.provider_union_count===122&&scope.portable_provider_ready_count===122);
 check("Unarmed five freeze fields",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 check("Prepared source-only readiness",readiness.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&readiness.new_module_count===2&&readiness.new_endpoint_count===3&&readiness.new_native_stages===6&&readiness.old_module_count===122);
 check("Exact prospective124 order",union.order.length===122&&new Set(union.order).size===122&&eq([...union.order,...expectedNew],oldProject.project_order)&&eq(project.project_order,oldProject.project_order)&&eq(project.project_edges,oldProject.project_edges));
 check("All119 old rows remain literal",eq(union.providers.slice(0,119),oldUnion.providers)&&eq(union.order.slice(0,119),oldUnion.order));
 check("Exact three received append rows",eq(union.order.slice(119),expectedReceived)&&eq(union.providers.slice(119).map(x=>x.module),expectedReceived)&&union.source_object_files===244);
 check("Accepted modules excluded from new targets",expectedReceived.every(x=>!expectedNew.includes(x))&&union.order.every(x=>!expectedNew.includes(x)));
 check("Exact project old and new roles",eq(project.old_modules,union.providers.map(n=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,n[k]]))))&&eq(project.new_modules,targetList.map(t=>Object.fromEntries(["module","imports","endpoints"].map(k=>[k,t[k]])))));
 check("No unresolved or replayed project dependency",project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0&&scope.pending122_dependencies.length===0&&["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0));
 check("Complete target descriptor digest",H(JSON.stringify(sfSorted(targetList))).sha256===contract.target_descriptor_sha256&&contract.target_descriptor_sha256===readiness.target_descriptor_sha256&&controller.includes('TARGET_DESCRIPTOR_SHA='+JSON.stringify(contract.target_descriptor_sha256)));
 check("No undefined EXPECTED constants",[...new Set([...controller.matchAll(/\bEXPECTED_[A-Z0-9_]+\b/g)].map(x=>x[0]))].every(k=>new RegExp("^"+k+"=","m").test(controller)));
 check("Fixed module and endpoint constants",eq(JSON.parse(pythonAssignment(controller,"EXPECTED_MODULES").value),expectedNew)&&eq(JSON.parse(pythonAssignment(controller,"EXPECTED_ENDPOINTS").value),targetList.flatMap(x=>x.endpoints)));
 check("Exact current schema allowlist",eq(schemas.allowed,["p196-independent-source-api-review-v1"])&&schemas.schema==="p196-next-two-source-review-schema-allowlist-v1"&&controller.includes('schemas["allowed"]==["p196-independent-source-api-review-v1"]'));
 check("Current source review statuses remain native-pending",targetList.every(x=>x.native_status==="SOURCE_REVIEWED_UNCOMPILED"));
 for(let i=0;i<targetList.length;i++){
  const t=targetList[i],source=raw("current/"+t.source_path.slice(p.length+1)),audit=raw("current/"+t.audit_path.slice(p.length+1)),report=json("current/"+t.original_source_review.local_file),actual=extractNative119(source,audit,t.module),row=inventory.modules[i];
  check(t.module+" complete source identity",eq(H(source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
  check(t.module+" complete original audit identity",eq(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  check(t.module+" whole genuine report identity",eq(H(raw("current/"+t.original_source_review.local_file)),{bytes:t.original_source_review.bytes,sha256:t.original_source_review.sha256,git_blob:t.original_source_review.git_blob}));
  check(t.module+" exact endpoint and imported caller counts",eq(actual.public_names,t.endpoints)&&actual.example_count===t.explicit_imported_types&&actual.example_count===t.endpoints.length);
  for(const map of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check(t.module+" "+map+" complete reconstruction",eq(actual[map],row[map]));
  for(const map of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check(t.module+" genuine "+map,eq(actual[map],report[map]));
  check(t.module+" selected direct imports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports)&&t.imports.filter(x=>x.startsWith("P196.")).every(x=>union.order.includes(x)));
  check(t.module+" source and audit origins retained",report.source.path===t.source_origin_path&&report.audit.path===t.audit_origin_path&&report.source.bytes===t.source_bytes&&report.audit.bytes===t.audit_bytes&&report.reviewed_commit===t.review_snapshot_commit);
  check(t.module+" exact schema representation",t.source_review_schema==="p196-independent-source-api-review-v1"&&t.source_review_representation==="standard-endpoint-maps-trimmed");
 }
 check("OldestForward repaired authority and original audit",targetList[0].source_origin_commit==="b2351eff5d9f34f52d2cd261fcf4066a6b90ee9f"&&targetList[0].audit_origin_commit==="ad5db125199cc76cdb6b39a98677882a50ea2f46"&&targetList[0].original_source_review.commit==="b059b83d9c4821617febef8efd56b04927d683b1");
 check("WidthFourteen original authority and distinct reviewed snapshot",targetList[1].source_origin_commit==="f65c6f63b504e05e68791a2cb02da7989993da74"&&targetList[1].audit_origin_commit===targetList[1].source_origin_commit&&targetList[1].review_snapshot_commit==="feff7491c461ed26886d4c65133bf22b3d7ae7f8"&&targetList[1].original_source_review.commit==="616aebeb43be2b8796f2ca849e39c7ea170e06f0"&&eq(Object.keys(targetList[1].review_snapshot_files).sort(),["audit","source"]));
 const oldTargets=json("baseline/scope.json").targets;
 check("All three remaining full types literal native119 suffix",eq(inventory.modules.map(x=>x.full_public_types),json("baseline/FULL_TYPE_INVENTORY.json").modules.slice(3).map(x=>x.full_public_types))&&eq(inventory.modules.map(x=>x.full_expanded_types),json("baseline/FULL_TYPE_INVENTORY.json").modules.slice(3).map(x=>x.full_expanded_types)));
 check("WidthFourteen original metadata literal except local paths",targetList[1].previous_target_index===5&&eq(Object.fromEntries(Object.entries({...targetList[1],source_path:oldTargets[4].source_path,audit_path:oldTargets[4].audit_path}).filter(([k])=>k!=="previous_target_index")),oldTargets[4]));


 const descriptor=json("received/VERIFIED_ORIGINALS.json"),theCase=json("received/CASE.json"),batch=json("received/VERIFIED_BATCH.json"),plan=json("current/EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json"),restorer=raw("current/restore_received_native119_three.py");
 check("Exact actual receiving descriptor and carrier",descriptor.status==="VERIFIED"&&descriptor.carrier.commit==="1cc3d941e51cd67fa79df51be2f396fa091f705a"&&descriptor.carrier.tree==="3becba99b8c728622800a3b74580b47f015561f9"&&H(raw("received/VERIFIED_ORIGINALS.json")).git_blob==="5223a1c6ce0cb02852cdaeda95fca8be28ce32f4");
 check("Actual receiver source and identity",descriptor.receiver.reviewed_source_commit==="9361e670427edc5d0db11a834d62db2846a3c406"&&descriptor.receiver.run_id===52213322964&&descriptor.receiver.run_attempt===1&&descriptor.receiver.head==="53bae034c7dd71b49c9b1732d35f4d25221a26b5");
 check("Exact old native119 original authority",descriptor.original.run_id===52209428152&&descriptor.original.job_id===161449575712&&descriptor.original.run_attempt===1&&descriptor.original_source_packet_commit===m.baseline_runtime&&eq(descriptor.original,theCase.original));
 check("Original119 context and complete partition",descriptor.historical_context_provider_count===119&&eq(descriptor.expected_old_objects,theCase.expected_old_objects)&&eq(descriptor.original_partition,theCase.original_partition)&&eq(descriptor.module_order,expectedReceived)&&eq(descriptor.original_partition.accepted,expectedReceived)&&eq(descriptor.original_partition.failed,[expectedNew[0]])&&eq(descriptor.original_partition.unattempted,[expectedNew[1]]));
 check("One original received with zero proof processes",descriptor.received_original_requests===1&&descriptor.native_processes===0&&descriptor.accepted_proof_processes===0&&descriptor.ref_mutations===0);
 check("Three providers four endpoints24 members9 receipts",descriptor.selected_member_count===24&&Object.keys(descriptor.carrier.members).length===24&&descriptor.original_stage_receipts===9&&batch.selected_member_count===24&&batch.selected_module_count===3&&batch.full_endpoint_count===4&&batch.original_stage_receipts===9&&batch.status==="VERIFIED");
 check("Actual plan and batch descriptor agree",eq(plan.groups[0].descriptor_origin,batch.groups[0].descriptor_origin)&&eq(plan.groups[0].carrier,descriptor.carrier)&&eq(plan.groups[0].case_origin,descriptor.case_origin)&&eq(plan.groups[0].receiver_identity,descriptor.receiver));
 check("Literal received CASE local input",raw("current/received-native119-groups/run-52209428152/CASE.json")===raw("received/CASE.json")&&eq(plan.groups[0].case_pin,H(raw("received/CASE.json"))));
 check("Historical CASE latch and current closed custody distinguished",theCase.archive_latch.state==="UNREQUESTED0"&&json("current/NATIVE119_RECEIVING_BINDING.json").original_archive_latch==="CLOSED_SPENT1"&&json("current/NATIVE119_RECEIVING_BINDING.json").original_log_latch==="CLOSED_SPENT1");
 check("Legacy receiving input restored literally",raw("current/RECEIVING_BINDING.json")===raw("baseline/RECEIVING_BINDING.json")&&H(raw("current/RECEIVING_BINDING.json")).git_blob==="bbd59f55cc1a43209dca94aea7fd8742a52f2774");
 check("New119 append exact sizes",plan.status==="VERIFIED_RECEIVED_MEMBERS"&&plan.schema==="p196-next2-received-native119-three-restoration-plan-v1"&&plan.provider_count_before===119&&plan.provider_count_after===122&&plan.extra_provider_count===3&&plan.source_object_files_before===238&&plan.source_object_files_added===6&&plan.source_object_files_after===244);
 check("Full union and validator pins",eq(plan.base_union_pin,H(raw("baseline/PROVIDER_UNION119.json")))&&eq(plan.complete_union_pin,H(raw("current/PROVIDER_UNION122.json")))&&plan.validator_pin.git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
 const selectedBytes=Object.values(descriptor.carrier.members).reduce((n,x)=>n+x.bytes,0)+H(raw("received/VERIFIED_ORIGINALS.json")).bytes;
 check("Measured descriptor and member cap",selectedBytes===8721967&&plan.measured_selected_and_descriptor_bytes===selectedBytes&&eq(plan.limits,{max_object_bytes:3289816,max_metadata_bytes:1048576,max_total_bytes:16777216})&&selectedBytes<=plan.limits.max_total_bytes);
 check("No receiving or proof action in append",["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(k=>plan[k]===0)&&plan.production_intake_performed_by_this_preparation===false);
 const actualContext=json("member/dependency_context");
 for(const row of oldUnion.providers)check("Original context pair "+row.module,eq(theCase.expected_old_objects[row.module],{bytes:row.object.bytes,sha256:row.object.sha256})&&["source","object"].every(role=>eq(actualContext.dependencies[row.module][role],{bytes:row[role].bytes,sha256:row[role].sha256})));
 for(let i=0;i<theCase.providers.length;i++){
  const q=theCase.providers[i],item=descriptor.providers[q.module],row=union.providers[119+i];
  check(q.module+" complete accepted type descriptor",eq(descriptor.full_public_types[q.module],q.full_type)&&eq(row.acceptance.record,q.accepted_record)&&descriptor.canonical_keys[q.module]===null);
  check(q.module+" exact source/object pair and direct imports",eq(item.source,{bytes:q.source.bytes,sha256:q.source.sha256})&&eq(item.object,q.object)&&eq(item.imports,q.imports)&&eq(row.imports,q.imports));
  check(q.module+" received standalone authority",row.restoration==="received_native119_three"&&row.accepted_key===null&&row.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&row.accepted_proof_replay_allowed===false&&row.object.commit===descriptor.carrier.commit);
  for(const role of["source","audit","accepted_record","compile_receipt","replay_receipt","audit_receipt"]){const origin=descriptor.carrier.members[q.module+"/"+role],body=raw("member/"+q.module+"/"+role);check(q.module+" "+role+" whole immutable body",eq(H(body),{bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob}));}
  for(const role of["compile","replay","audit"]){const record=q.saved_stage_records.find(x=>x.kind===role),body=raw("member/"+q.module+"/"+role+"_receipt"),accepted=q.accepted_record.stage_receipts.find(x=>x.name.endsWith("-"+role));check(q.module+" "+role+" original receipt exact",record.status==="PASS"&&sfPythonJson(record)===body&&accepted.status==="PASS"&&H(body).sha256===accepted.sha256);}
  check(q.module+" direct source/object dependency identity",q.imports.every(dep=>{const r=oldUnion.providers.find(x=>x.module===dep);return r&&["source","object"].every(role=>eq(q.direct_dependency_pins[dep][role],{bytes:r[role].bytes,sha256:r[role].sha256}));}));
 }
 check("Per-module receipt multiplier remains3",restorer.includes('descriptor["original_stage_receipts"] == 3 * len(modules)')&&!restorer.includes("9 * len(modules)"));
 const cache=json("current/GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=json("baseline/GIT_ORIGIN_CACHE_MANIFEST.json"),cacheBinding=json("current/ORIGIN_CACHE_BINDING.json"),index=new Map(cache.entries.map(e=>[e.original_commit+":"+e.original_path,e]));
 check("Cache441 addresses83 origins44 opaque",cache.entries.length===441&&index.size===441&&Object.keys(cache.original_api_commits).length===83&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===44&&cacheBinding.address_count===441&&cacheBinding.original_api_commit_count===83&&cacheBinding.opaque_member_count===44);
 for(const e of oldCache.entries){const z=index.get(e.original_commit+":"+e.original_path);check("Literal historical cache mapping "+e.original_commit+":"+e.original_path,!!z&&eq({...z,cache_path:e.cache_path},e)&&z.cache_path===e.cache_path.replace(bp,p));}
 for(const origin of[plan.groups[0].descriptor_origin,...Object.values(descriptor.carrier.members)]){
  const entry=index.get(origin.commit+":"+origin.path);let root=entry?.original_root_tree;const parts=origin.path.split("/");let exact=!!entry&&entry.original_path_chain.length===parts.length;
  if(entry)for(let i=0;i<parts.length;i++){const x=entry.original_path_chain[i];exact=exact&&x.parent_tree_sha===root&&x.path===parts[i]&&(i===parts.length-1?x.type==="blob"&&x.mode==="100644"&&x.sha===origin.git_blob&&x.size===origin.bytes:x.type==="tree"&&x.mode==="040000");root=x.sha;}
  check("Received cache path "+origin.path,exact&&eq(entry.expected,{bytes:origin.bytes,sha256:origin.sha256,git_blob_sha1:origin.git_blob,mode:"100644",type:"blob"}));
 }
 check("Actual corrected snapshot binding",cacheBinding.snapshot_commit===m.actual_data_snapshot&&cacheBinding.snapshot_actual_metadata.sha===m.actual_data_snapshot&&cacheBinding.snapshot_actual_metadata.tree.sha===cacheBinding.snapshot_tree&&cacheBinding.snapshot_cache_tree==="9b9e5cfdf7761509065aa30ffab0876a59e61289"&&cacheBinding.cache_prefix===p+"/origin-cache"&&eq(cacheBinding.manifest_origin,{commit:m.actual_data_snapshot,path:p+"/GIT_ORIGIN_CACHE_MANIFEST.json",...H(raw("current/GIT_ORIGIN_CACHE_MANIFEST.json"))}));
 check("Every source/audit/review address mapped",targetList.every(t=>["source","audit"].every(role=>{const e=index.get(t[role+"_origin_commit"]+":"+t[role+"_origin_path"]);return e&&e.expected.git_blob_sha1===t[role+"_git_blob"]&&e.expected.sha256===t[role+"_sha256"]&&e.expected.bytes===t[role+"_bytes"];})&&index.has(t.original_source_review.commit+":"+t.original_source_review.path)));
 check("WidthFourteen both reviewed snapshot addresses mapped",Object.values(targetList[1].review_snapshot_files).every(o=>{const e=index.get(o.commit+":"+o.path);return e&&e.expected.git_blob_sha1===o.git_blob&&e.expected.sha256===o.sha256&&e.expected.bytes===o.bytes;}));
 check("Cache adapter exact prefix and constants",raw("current/git_origin_cache.py").includes('CACHE_PREFIX = '+JSON.stringify(p+"/origin-cache"))&&raw("current/git_origin_cache.py").includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 441, 83, 44"));


 const beforeBlocks=receiverBlocks(baseline),afterBlocks=receiverBlocks(controller),beforeMethods=methods(baseline),afterMethods=methods(controller);
 check("All28 controller blocks accounted for",Object.keys(beforeBlocks).length===28&&eq(Object.keys(beforeBlocks),Object.keys(afterBlocks)));
 for(const name of Object.keys(beforeBlocks))if(!["load_scope","bind_control_review","preflight","prepare","NativeGate"].includes(name))check("Literal controller block "+name,beforeBlocks[name]===afterBlocks[name]);
 check("Seven native methods remain",eq(Object.keys(beforeMethods),Object.keys(afterMethods))&&Object.keys(afterMethods).length===7);
 for(const name of["sources","objects","require_integrity","direct_dependencies","stage"])check("Literal native method "+name,beforeMethods[name]===afterMethods[name]);
 check("Native stage exact5290 identity",eq(H(afterMethods.stage),{bytes:5290,sha256:"70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc",git_blob:"c42ff67d89c91817eccde743721f1a97c8fcdb7d"}));
 check("Strict command flags preserved",["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"].every(x=>controller.includes(x)));
 check("Native6 and old244 receipt counters",afterMethods.execute.includes("len(self.receipts)==6 and len(self.accepted)==2")&&afterMethods.execute.includes('"endpoint_count":3,"explicit_imported_types":3')&&afterMethods.execute.includes('"strict_compilations":2,"official_same_object_replays":2,"native_processes":6')&&afterMethods.execute.includes('"old_source_object_files_unchanged":244'));
 check("Three receipts per new module retained",afterMethods.execute.includes('"stage_receipts":self.receipts[-3:]')&&afterMethods.execute.includes('self.stage(index,"compile",target)')&&afterMethods.execute.includes('self.stage(index,"replay",target)')&&afterMethods.execute.includes('self.stage(index,"audit",target)'));
 check("Prior119 process boundary and append snapshots",afterBlocks.prepare.includes('assert canonical_json({m:old[m] for m in EXPECTED_UNION118_MODULES})==old118_snapshot')&&afterBlocks.prepare.includes('assert len(old)==119 and len(old)*2==238 and set(old)==set(EXPECTED_UNION119_MODULES)')&&afterBlocks.prepare.includes('assert canonical_json({m:old[m] for m in EXPECTED_UNION119_MODULES})==old119_snapshot')&&afterBlocks.prepare.includes('assert len(old)==122 and len(old)*2==244 and set(old)==set(EXPECTED_OLD_MODULES)'));
 check("Exact new preflight119-to122 sizes",afterBlocks.preflight.includes('assert union122["provider_count"]==122 and union122["source_object_files"]==244')&&afterBlocks.preflight.includes('union122["providers"][:119]==union119["providers"]')&&afterBlocks.preflight.includes('received-native119-groups/')&&!afterBlocks.preflight.includes("==644"));
 check("New restoration result enters full object integrity",afterMethods.__init__.includes('n119_result["selected_member_count"]==24')&&afterMethods.__init__.includes('existing3_result,native8_result,w11_result,sf_result,n119_result):')&&afterMethods.__init__.includes('self.bound["source_object_files"]==244'));
 check("New119 CASE constant and scope binding",controller.includes('EXPECTED_NATIVE119_CASES=["run-52209428152"]')&&scope.received_native119_three_restoration_binding_pending===false&&eq(scope.received_native119_three_descriptor,plan.groups[0].descriptor_origin));
 const rb=receiverBlocks(raw("baseline/git_origin_cache.py")),ra=receiverBlocks(raw("current/git_origin_cache.py"));
 for(const name of Object.keys(rb))check("Literal cache reader block "+name,ra[name]===rb[name]);
 const hb=receiverBlocks(raw("baseline/restore_received_small_fourth.py")),ha=receiverBlocks(restorer);
 for(const name of Object.keys(hb).filter(x=>x!=="restore"))check("Literal appended-restorer utility "+name,hb[name]===ha[name]);
 check("New restorer has no native or network operation",!/^(?:import|from)\s+(?:subprocess|requests|socket)\b|\b(?:Popen|urlopen)\s*\(/m.test(restorer)&&restorer.includes("No original endpoint, subprocess, proof replay, trace, ledger or ref operation."));
 check("Current source review contract exact three constant changes",raw("baseline/source_review_contract.py").replace("fixed five-module gate","fixed two-module gate").replace("p196-next-five-source-review-schema-allowlist-v1","p196-next-two-source-review-schema-allowlist-v1").replace('schemas["allowed"] == [STANDARD, OLDEST]','schemas["allowed"] == [STANDARD]')===raw("current/source_review_contract.py"));
 const workflow=raw("current/research-serotine95-next-history.yml.txt");
 check("Workflow is a source template with unchanged resource limits",workflow.includes("timeout-minutes: 40")&&workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -s 65536")&&workflow.includes("ulimit -t 1200")&&workflow.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200')&&workflow.includes('LEAN_NUM_THREADS: "1"'));
 check("Workflow fixed two-target language and restorer syntax input",workflow.startsWith("name: Verify two history modules against 122 restored accepted providers")&&workflow.includes("three full-type imported audits")&&workflow.includes(p+"/restore_received_small_fourth.py "+p+"/restore_received_native119_three.py"));
 const inputPins=JSON.parse(pythonAssignment(controller,"INPUT_PINS").value),oldPins=JSON.parse(pythonAssignment(baseline,"INPUT_PINS").value);
 check("Exact61 input pins",Object.keys(inputPins).length===61);
 for(const[name,pin]of Object.entries(inputPins)){const text=input.files["current/"+name];check("Complete input pin "+name,text!==undefined?eq(H(raw("current/"+name)),pin):eq(oldPins[name],pin));}
 check("All64 current control roles",Object.keys(contract.roles).length===64);
 for(const[role,pin]of Object.entries(contract.roles)){
  const name=pin.path.slice(p.length+1),text=input.files["current/"+name],oldRole=json("baseline/CONTROL_REVIEW_CONTRACT.json").roles[role];
  const physical=text!==undefined?eq(H(raw("current/"+name)),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}):oldRole&&eq({...pin,path:oldRole.path},oldRole);
  check("Current control role "+role,pin.path.startsWith(p+"/")&&physical&&afterBlocks.bind_control_review.includes(JSON.stringify(role)+": "+JSON.stringify(name)));
 }
 check("Two current controls required and author cannot freeze",contract.required_report_schema==="p196-next-two-union122-control-review-v1"&&eq(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true&&eq(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&afterBlocks.preflight.includes("len(reviewers)==len(set(reviewers))==2"));
 check("New current control literals required",contract.required_literals.base119_restoration_preserved===true&&contract.required_literals.received_native119_three_ready===true&&afterBlocks.bind_control_review.includes('review["base119_restoration_preserved"] is True')&&afterBlocks.bind_control_review.includes('review["received_native119_three_ready"] is True'));
 const delta=json("current/CONTROL_DELTA.json");
 check("Complete20 reversible file pairs",delta.file_pairs.length===20);
 for(const pair of delta.file_pairs){
  const before=raw("baseline/"+pair.path),after=raw("current/"+pair.path);
  check("Delta complete pins "+pair.path,eq(H(before),{bytes:pair.before.bytes,sha256:pair.before.sha256,git_blob:pair.before.git_blob})&&eq(H(after),pair.after_pin));
  if(pair.kind==="literal-text-frames"){
   let forward=before;for(const frame of pair.frames){if(forward.split(frame.before).length-1!==frame.count)throw Error("Forward text frame count: "+pair.path);forward=forward.split(frame.before).join(frame.after);}
   let inverse=after;for(const frame of [...pair.frames].reverse())inverse=inverse.split(frame.after).join(frame.before);
   check("Whole forward and inverse "+pair.path,forward===after&&inverse===before);
  }else if(pair.kind==="json-edits"){
   const forward=JSON.stringify(n122ApplyJson(JSON.parse(before),pair.edits),null,2)+"\n",inverse=JSON.stringify(n122ApplyJson(JSON.parse(after),pair.edits,true),null,2)+"\n";
   check("Whole forward and inverse "+pair.path,forward===after&&inverse===before);
  }else if(pair.kind==="cache-relocate-append-and-order"){
   const b=JSON.parse(before),a=JSON.parse(after),bm={...b},am={...a};delete bm.entries;delete am.entries;
   const combination=[...b.entries.map(e=>({...e,cache_path:e.cache_path.replace(pair.before_prefix,pair.after_prefix)})),...pair.added_entries],forwardEntries=pair.output_entry_permutation.map(i=>combination[i]),inverseEntries=new Array(a.entries.length);
   for(let i=0;i<pair.output_entry_permutation.length;i++)inverseEntries[pair.output_entry_permutation[i]]=a.entries[i];
   function join(obj,entries,index){const es=Object.entries(obj);es.splice(index,0,["entries",entries]);return Object.fromEntries(es);}
   const forward=join(n122ApplyJson(bm,pair.metadata_edits),forwardEntries,pair.after_entries_key_index),inverse=join(n122ApplyJson(am,pair.metadata_edits,true),inverseEntries.slice(0,pair.baseline_entries).map(e=>({...e,cache_path:e.cache_path.replace(pair.after_prefix,pair.before_prefix)})),pair.before_entries_key_index);
   check("Whole forward and inverse cache manifest",JSON.stringify(forward,null,2)+"\n"===after&&JSON.stringify(inverse,null,2)+"\n"===before);
  }else throw Error("Unknown delta pair kind");
 }
 let helperForward=raw("baseline/restore_received_small_fourth.py");for(const frame of delta.added_restorer.frames){if(helperForward.split(frame.before).length-1!==frame.count)throw Error("Restorer forward frame");helperForward=helperForward.split(frame.before).join(frame.after);}let helperInverse=restorer;for(const frame of [...delta.added_restorer.frames].reverse())helperInverse=helperInverse.split(frame.after).join(frame.before);
 check("Whole40-frame added-restorer derivation",delta.added_restorer.frames.length===40&&helperForward===restorer&&helperInverse===raw("baseline/restore_received_small_fourth.py"));
 const inheritance=json("current/INHERITANCE.json"),dataReadiness=json("current/DATA_READINESS.json"),intake=json("current/SOURCE_INTAKE_STATE.json");
 check("Current inheritance122 and historical119 distinction",inheritance.status==="CURRENT_NATIVE122_INHERITANCE"&&inheritance.current_prefix===p&&inheritance.provider_rows_before===119&&inheritance.provider_rows_after===122&&inheritance.current_cache_addresses===441&&inheritance.current_origin_count===83&&inheritance.current_opaque_count===44&&inheritance.prior_inheritance_document.status==="HISTORICAL_NATIVE119_RECORD_ONLY");
 check("Current source and data readiness actual binding",dataReadiness.status==="ACTUAL_NATIVE122_INPUTS_READY"&&dataReadiness.controller_pending===false&&dataReadiness.actual_data_snapshot===m.actual_data_snapshot&&intake.status==="SOURCE_API_BOUND_ACTUAL_RECEIVING_BOUND"&&intake.carrier_origin.commit===descriptor.carrier.commit&&eq(intake.descriptor_origin,plan.groups[0].descriptor_origin)&&intake.receiving_final==="e57f7d5a03a01d07e951165c0a64261c90c464d0");
 check("No native acceptance claimed by source preparation",["native_processes","original_requests","opaque_body_reads","ref_mutations"].every(k=>readiness[k]===0)&&contract.current_approval===null&&contract.future_activation_base===null);
 if(input.actual_role_leaves)for(const[role,pin]of Object.entries(contract.roles)){const actual=input.actual_role_leaves[role];check("Actual Git role leaf "+role,actual&&actual.path===pin.path&&actual.sha===pin.git_blob&&actual.size===pin.bytes&&actual.mode==="100644"&&actual.type==="blob");}
 const failed=checks.filter(c=>!c.passed);
 return {schema:"p196-native122-current-source-author-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,qualification:"Current ordinary source, API, metadata, complete reversible delta and Git-leaf checks only. No original endpoint, log body, archive, opaque object, native process or accepted proof replay is used."};
}

module.exports={checkNative122};
