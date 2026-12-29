"use strict";
const {H,eq,pyJson,literal,blocks,replaceAt,patch,rawTypes,auditTypes,imports,pins,pair,originKey}=require("./review_utils.cjs");
function check(I){
 const checks=[], summary={}, cacheHash=new Map();
 function C(group,name,condition){checks.push({group,name,pass:condition===true});}
 function E(g,n,a,b){C(g,n,eq(a,b));}
 function hash(t){if(!cacheHash.has(t))cacheHash.set(t,H(t));return cacheHash.get(t);}
 const P=JSON.parse,cur=I.current,id=I.identity,m=P(I.manifest),bound=P(I.binding.source),contract=P(I.binding.contract),leaves=P(I.binding.leaves),bm=P(I.baseline.manifest);
 const core=P(I.metadata.core),bind=P(I.metadata.binding),data=P(I.metadata.data),tree=P(I.metadata.subtree);
 const treeBy=Object.fromEntries(tree.tree.map(x=>[x.path,x]));
 C("identity","actual core/root/sole DATA parent",core.sha===id.core&&core.tree.sha===id.tree&&core.parents.length===1&&core.parents[0].sha===id.data);
 C("identity","actual binding sole source parent",bind.sha===id.binding&&bind.parents.length===1&&bind.parents[0].sha===id.core);
 C("identity","DATA actual parent is current source intake",data.sha===id.data&&data.parents.length===1&&data.parents[0].sha===P(cur["SELECTED_SOURCE_CLOSURE.json"]).intake_origin.commit);
 C("identity","recursive preparation tree complete",tree.sha===id.subtree&&tree.truncated===false);
 let pathRoot=id.tree;for(const [i,p]of bound.preparation_path_chain.entries()){
  const t=P(I.metadata.path_trees[pathRoot]),e=t.tree.find(e=>e.path===p.path);
  C("identity","actual preparation path "+i,t.sha===pathRoot&&e?.sha===p.sha&&e.type==="tree"&&p.tree===pathRoot);pathRoot=p.sha;
 }
 C("identity","preparation path reaches actual subtree",pathRoot===id.subtree);
 E("identity","bound actual metadata",bound.source_actual_metadata,core);
 C("identity","actual source binding identity",bound.source_commit===id.core&&bound.source_tree===id.tree&&bound.preparation_tree===id.subtree&&bound.preparation_prefix===id.prefix);
 E("identity","bound complete manifest",bound.manifest,m);
 E("identity","bound roles",bound.roles,m.roles);E("identity","bound input pins",bound.input_pins,m.input_pins);
 C("identity","bound current contract",contract.reviewed_commit===id.core&&contract.source_identity_binding_pending===false&&contract.actual_source_tree===id.tree&&contract.actual_preparation_tree===id.subtree);
 E("identity","current contract roles",contract.roles,m.roles);
 E("identity","current allowed controls",contract.controls_required,["root","independent"]);
 C("identity","current runtime author excluded",contract.excluded_runtime_author_agent==="/root/native117_retry");
 C("identity","149 whole current files",Object.keys(cur).length===149&&Object.keys(m.files).length===149);
 for(const [path,pin]of Object.entries(m.files)){
  E("file","complete current bytes "+path,hash(cur[path]),pin);
  const e=treeBy[path];C("file","actual current leaf "+path,e?.sha===pin.git_blob&&e.size===pin.bytes&&e.type==="blob"&&e.mode==="100644");
 }
 for(const [role,pin]of Object.entries(m.roles)){
  const rel=pin.path.slice(id.prefix.length+1);C("roles","current role prefix "+role,pin.path.startsWith(id.prefix+"/"));
  E("roles","current role body "+role,hash(cur[rel]),pins(pin));
 }
 C("roles","98 distinct roles",Object.keys(m.roles).length===98);
 const ctrl=cur["prepare_next_history_gate.py"],ip=literal(ctrl,"INPUT_PINS");
 E("pins","all95 controller pins",ip,m.input_pins);
 C("pins","95 pins",Object.keys(ip).length===95);
 for(const [p,pin]of Object.entries(ip))E("pins","whole input "+p,hash(cur[p]),pin);
 const control=literal(ctrl,"CONTROL_FILES"),executable=literal(ctrl,"EXECUTABLE_INPUT_FILES");
 C("copy","134 unique current control paths",control.length===134&&new Set(control).size===134);
 C("copy","125 unique current executable paths",executable.length===125&&new Set(executable).size===125);
 for(const p of control)C("copy","copy path held "+p,Object.prototype.hasOwnProperty.call(cur,p));
 for(const p of executable)C("copy","frozen executable path held "+p,control.includes(p)&&Object.prototype.hasOwnProperty.call(cur,p));
 C("copy","additive bound contract excluded from executable copy",control.includes("CONTROL_REVIEW_CONTRACT.json")&&!executable.includes("CONTROL_REVIEW_CONTRACT.json"));
 const prog=P(cur["PROGRAM_DELTA.json"]);C("program","five actual program pairs",prog.programs.length===5);
 let frameCount=0,occurrences=0;
 for(const p of prog.programs){
  const before=I.baseline.programs[p.path],after=cur[p.path];
  E("program","actual before pin "+p.path,hash(before),p.before);E("program","actual after pin "+p.path,hash(after),p.after);
  let f=before;for(const [i,r]of p.frames.entries()){
   C("program","frame counts "+p.path+" "+i,r.count===r.positions_before.length&&r.count===r.positions_after.length);
   f=replaceAt(f,r.positions_before,r.before,r.after);frameCount++;occurrences+=r.count;
  }
  C("program","complete forward "+p.path,f===after);
  let rev=after;for(const r of [...p.frames].reverse())rev=replaceAt(rev,r.positions_after,r.after,r.before);
  C("program","complete inverse "+p.path,rev===before);
 }
 C("program","104 frames131 occurrences",frameCount===104&&occurrences===131);
 const oldBlocks=blocks(I.baseline.programs["prepare_next_history_gate.py"]),newBlocks=blocks(ctrl);
 E("functions","28 controller block names",Object.keys(newBlocks),Object.keys(oldBlocks));
 C("functions","28 controller blocks",Object.keys(newBlocks).length===28);
 const changed=Object.keys(newBlocks).filter(n=>oldBlocks[n]!==newBlocks[n]);
 E("functions","exact five changed controller blocks",changed,["load_scope","bind_control_review","preflight","prepare","NativeGate"]);
 const om=blocks(oldBlocks.NativeGate,"    "),nm=blocks(newBlocks.NativeGate,"    ");
 E("functions","seven method names",Object.keys(nm),Object.keys(om));
 E("functions","only init and execute change",Object.keys(nm).filter(n=>nm[n]!==om[n]),["__init__","execute"]);
 E("functions","literal strict stage pin",hash(nm.stage),I.stage.pin);
 C("functions","literal whole saved stage",nm.stage===I.stage.text&&hash(nm.stage).bytes===5290);
 const oldR=blocks(I.baseline.programs["restore_received_task33.py"]),newR=blocks(cur["restore_received_task33.py"]);
 E("functions","ten restorer callable names",Object.keys(newR),Object.keys(oldR));
 E("functions","nine restorer bodies literal",Object.keys(newR).filter(n=>newR[n]!==oldR[n]),["restore"]);
 const fb=P(cur["FUNCTION_BINDINGS.json"]);
 for(const row of fb.controller.top_level){E("functions","declared before "+row.name,hash(oldBlocks[row.name]),row.before);E("functions","declared after "+row.name,hash(newBlocks[row.name]),row.after);C("functions","declared literal "+row.name,row.literal===(oldBlocks[row.name]===newBlocks[row.name]));}
 for(const row of fb.controller.methods){E("functions","method after "+row.name,hash(row.name==="execute"?nm[row.name].slice(0,-1):nm[row.name]),row.after);C("functions","method literal "+row.name,row.literal===(om[row.name]===nm[row.name]));}
 for(const row of fb.new_task33_restorer){E("functions","restorer after "+row.name,hash(newR[row.name]),row.after);C("functions","restorer literal "+row.name,row.literal===(oldR[row.name]===newR[row.name]));}
 const md=P(cur["METADATA_DELTA.json"]);C("metadata","seven complete metadata pairs",md.pairs.length===7);
 let opCount=0;
 for(const p of md.pairs){
  const before=I.baseline.metadata[p.before_path],after=cur[p.after_path];
  E("metadata","actual before "+p.before_path,hash(before),p.before);E("metadata","actual after "+p.after_path,hash(after),p.after);
  const f=P(before);for(const o of p.operations){patch(f,o);opCount++;}E("metadata","complete forward "+p.after_path,f,P(after));
  const r=P(after);for(const o of [...p.operations].reverse())patch(r,o,true);E("metadata","complete inverse "+p.before_path,r,P(before));
 }
 C("metadata","1111 exact metadata operations",opCount===1111);
 for(const [p,pin]of Object.entries(bm.files))if(m.files[p]&&eq(pin,m.files[p]))E("baseline","literal inherited complete text "+p,hash(cur[p]),pin);
 for(const [who,o]of Object.entries(I.baseline.controls)){
  const r=P(o.text);C("baseline","prior reviewed source "+who,r.reviewed_commit===id.baseline&&r.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&r.checks_failed===0);
 }
 const scope=P(cur["scope.json"]),inventory=P(cur["FULL_TYPE_INVENTORY.json"]),closure=P(cur["SELECTED_SOURCE_CLOSURE.json"]),union=P(cur["PROVIDER_UNION139.json"]),base=P(cur["PROVIDER_UNION138.json"]),project=P(cur["PROJECT_CLOSURE.json"]);
 E("scope","exact scope counts",[scope.new_module_count,scope.new_endpoint_count,scope.new_native_stages,scope.old_module_count,scope.provider_union_count],[8,19,24,139,139]);
 E("scope","controller module order",literal(ctrl,"EXPECTED_MODULES"),scope.targets.map(t=>t.module));
 E("scope","controller endpoint order",literal(ctrl,"EXPECTED_ENDPOINTS"),scope.targets.flatMap(t=>t.endpoints));
 C("scope","complete descriptor SHA",hash(pyJson(scope.targets)).sha256===literal(ctrl,"TARGET_DESCRIPTOR_SHA")&&contract.target_descriptor_sha256===literal(ctrl,"TARGET_DESCRIPTOR_SHA"));
 E("scope","five permitted activation fields",contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]);
 C("scope","inactive current scope",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 for(const k of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"])C("scope","zero current "+k,scope[k]===0);
 C("scope","no canonical verifier and no source edits",scope.canonical_verifier_invoked===false&&scope.target_sources_unchanged===true);
 for(const k of Object.keys(scope).filter(k=>k.endsWith("_binding_pending")))C("scope","current restoration ready "+k,scope[k]===false);
 E("scope","8 current intake modules",scope.targets.map(t=>t.module),I.intake.candidates.map(t=>t.module));
 E("scope","complete closure target order",closure.targets.map(t=>t.module),scope.targets.map(t=>t.module));

 C("interfaces","eight inventory entries",inventory.modules.length===8&&inventory.new_module_count===8&&inventory.new_endpoint_count===19);
 const schemas=P(cur["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]);
 let endpointCount=0;
 for(const [index,t]of scope.targets.entries()){
  const name=t.module.split(".").at(-1),sourcePath=t.source_path.slice(id.prefix.length+1),auditPath=t.audit_path.slice(id.prefix.length+1);
  const source=cur[sourcePath],audit=cur[auditPath],api=P(cur["source-api/"+name+"/API_BINDINGS.json"]),review=P(cur[t.original_source_review.local_file]),inv=inventory.modules[index],intake=I.intake.candidates[index];
  const raw=rawTypes(source,t.module),expanded=auditTypes(audit,t.endpoints),trim=o=>Object.fromEntries(Object.entries(o).map(([k,v])=>[k,v.trim()]));
  endpointCount+=t.endpoints.length;
  E("interfaces","source body "+name,hash(source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob});
  E("interfaces","audit body "+name,hash(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob});
  E("interfaces","whole genuine "+name,hash(cur[t.original_source_review.local_file]),pins(t.original_source_review));
  C("interfaces","current standard genuine "+name,review.schema===schemas.per_module[t.module]&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&typeof review.explicit_imported_types==="number"&&review.explicit_imported_types===t.endpoints.length);
  C("interfaces","strict string source/audit origins "+name,typeof review.source_origin==="string"&&review.source_origin===review.source_origin_commit&&review.source_origin===t.source_origin_commit&&typeof review.audit_origin==="string"&&review.audit_origin===review.audit_origin_commit&&review.audit_origin===t.audit_origin_commit);
  E("interfaces","current source review snapshot "+name,review.reviewed_commit,t.review_snapshot_commit);
  E("interfaces","current source paths "+name,{source:t.source_origin_path,audit:t.audit_origin_path},{source:intake.source.path,audit:intake.audit.path});
  E("interfaces","source import order "+name,imports(source),t.imports);
  E("interfaces","actual endpoint declarations "+name,Object.keys(raw),t.endpoints);
  E("interfaces","raw source/audit equality "+name,raw,expanded);
  for(const [map,actual]of Object.entries({raw_public_types:raw,raw_expanded_types:expanded,full_public_types:trim(raw),full_expanded_types:trim(expanded)})){
   E("interfaces","inventory "+name+" "+map,inv[map],actual);
   E("interfaces","API "+name+" "+map,api[map],actual);
   E("interfaces","genuine "+name+" "+map,review[map],actual);
   E("interfaces","intake "+name+" "+map,intake[map],actual);
  }
  E("interfaces","API endpoint vector "+name,api.endpoints,t.endpoints);E("interfaces","genuine endpoint vector "+name,review.endpoints,t.endpoints);
  E("interfaces","inventory full caller order "+name,inv.argument_order,t.argument_order);
  E("interfaces","API full caller order "+name,api.argument_order,t.argument_order);
  E("interfaces","genuine full caller order "+name,review.argument_order,t.argument_order);
  for(const ep of t.endpoints){
   const call=audit.split("\n").find(line=>line.trim().startsWith("exact "+ep+" "));
   E("interfaces","literal imported caller "+ep,call?.trim().slice(("exact "+ep+" ").length).split(/\s+/),t.argument_order[ep]);
   C("interfaces","numeric caller count "+ep,t.explicit_argument_counts[ep]===t.argument_order[ep].length&&api.explicit_argument_counts[ep]===t.argument_order[ep].length&&review.explicit_argument_counts[ep]===t.argument_order[ep].length);
  }
  const sourcePrint=[...source.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]),auditPrint=[...audit.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]);
  E("interfaces","literal source print commands "+name,sourcePrint,t.source_axiom_commands);
  E("interfaces","resolved source print endpoints "+name,sourcePrint.map(x=>x.startsWith("P196.")?x:t.module+"."+x),t.endpoints);
  E("interfaces","literal audit print endpoints "+name,auditPrint,t.endpoints);
  E("interfaces","review and source exact pins "+name,{source:pins(review.source),audit:pins(review.audit)},{source:hash(source),audit:hash(audit)});
  C("interfaces","source unedited/native pending "+name,t.source_or_audit_edited===false&&t.native_status==="SOURCE_REVIEWED_NATIVE_PENDING");
 }
 C("interfaces","nineteen complete endpoint interfaces",endpointCount===19);
 E("provider","literal all138 complete provider rows",union.providers.slice(0,138),base.providers);
 E("provider","literal all138 provider order",union.order.slice(0,138),base.order);
 C("provider","complete139 counts",union.provider_count===139&&union.ready_provider_count===139&&union.source_object_files===278&&union.ready_source_object_files===278&&union.providers.length===139&&union.order.length===139);
 E("provider","whole provider order",union.order,union.providers.map(x=>x.module));
 const projection=union.providers.map(n=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,n[k]])));
 E("provider","all139 exact seven-field project rows",project.old_modules,projection);
 E("provider","eight exact new project rows",project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints})));
 E("provider","147 exact project order",project.project_order,[...union.order,...scope.targets.map(t=>t.module)]);
 const orderMap=Object.fromEntries(project.project_order.map((m,i)=>[m,i]));
 C("provider","147 unique project nodes",Object.keys(orderMap).length===147);
 let edges=0;
 for(const row of [...union.providers,...scope.targets]){
  const deps=row.imports.filter(x=>x.startsWith("P196."));E("provider","exact adjacency "+row.module,project.project_edges[row.module],deps);edges+=deps.length;
  for(const dep of deps)C("provider","topological edge "+row.module+" <- "+dep,typeof orderMap[dep]==="number"&&orderMap[dep]<orderMap[row.module]);
 }
 C("provider","287 P196 dependency edges",edges===287);
 const oldSet=new Set(union.order);for(const t of scope.targets)C("provider","new target not accepted import "+t.module,!oldSet.has(t.module));
 C("provider","Task33 only appended provider",union.providers[138].module==="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction");
 for(const m2 of ["P196.Actual196NongrowthAdjacency.TenFourSixteenNineReturnFrontier","P196.Actual196NongrowthAdjacency.TenFourSixteenNineFiveExitSelection"])C("provider","separate NEXT2 not imported "+m2,!Object.prototype.hasOwnProperty.call(orderMap,m2)&&scope.targets.every(t=>!t.imports.includes(m2)));
 const cache=P(cur["GIT_ORIGIN_CACHE_MANIFEST.json"]),oldCache=P(I.baseline.metadata["GIT_ORIGIN_CACHE_MANIFEST.json"]),cb=P(cur["ORIGIN_CACHE_BINDING.json"]);
 C("cache","719 addresses187 original commits61 opaque",cache.entries.length===719&&Object.keys(cache.original_api_commits).length===187&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===61);
 C("cache","actual bound DATA/cache tree",cb.snapshot_commit===id.data&&cb.snapshot_tree===data.tree.sha&&cb.snapshot_cache_tree==="112b8286a14e844d1fc6a638b65036531a50d970");
 C("cache","exact new cache prefix",cache.cache_prefix===id.prefix+"/origin-cache"&&cb.cache_prefix===cache.cache_prefix);
 const cacheMap=new Map(cache.entries.map(e=>[originKey(e.original_commit,e.original_path),e]));
 C("cache","719 unique addresses",cacheMap.size===719);
 for(const old of oldCache.entries){
  const now=cacheMap.get(originKey(old.original_commit,old.original_path)),expected={...old,cache_path:id.prefix+old.cache_path.slice(id.baseline_prefix.length)};
  E("cache","inherited address literal "+originKey(old.original_commit,old.original_path),now,expected);
 }
 C("cache","683 baseline addresses",oldCache.entries.length===683);
 const oldKeys=new Set(oldCache.entries.map(e=>originKey(e.original_commit,e.original_path))),added=cache.entries.filter(e=>!oldKeys.has(originKey(e.original_commit,e.original_path)));
 C("cache","36 exact additions35 ordinary1 unread opaque",added.length===36&&added.filter(e=>e.content_kind==="utf8").length===35&&added.filter(e=>e.content_kind==="opaque_binary").length===1&&Object.keys(I.added_cache_bodies).length===35);
 for(const e of cache.entries){
  const key=originKey(e.original_commit,e.original_path),actual=treeBy[e.cache_path.slice(id.prefix.length+1)];
  C("cache-leaf","actual cache leaf "+key,actual?.sha===e.expected.git_blob_sha1&&actual.size===e.expected.bytes&&actual.type==="blob"&&actual.mode===e.expected.mode);
  const metadata=cache.original_api_commits[e.original_commit];C("cache-origin","actual origin commit/tree "+key,metadata?.sha===e.original_commit&&metadata.tree.sha===e.original_root_tree);
  let root=e.original_root_tree;const segments=e.original_path.split("/");let valid=e.original_path_chain.length===segments.length;
  for(const [n,p]of e.original_path_chain.entries()){valid=valid&&p.parent_tree_sha===root&&p.path===segments[n]&&p.type===(n===segments.length-1?"blob":"tree");root=p.sha;}
  C("cache-origin","complete root-to-leaf path "+key,valid&&root===e.original_leaf.sha&&e.original_leaf.sha===e.expected.git_blob_sha1&&e.original_leaf.size===e.expected.bytes);
  if(!oldKeys.has(key)&&e.content_kind==="utf8")E("cache-body","whole added ordinary body "+key,hash(I.added_cache_bodies[key]),pins(e.expected));
  if(e.content_kind==="opaque_binary")C("cache-boundary","opaque body absent "+key,!Object.prototype.hasOwnProperty.call(I.added_cache_bodies,key));
 }
 const physical=P(cur["ORIGINAL_GIT_BINDINGS.json"]).grafts;
 C("physical","111 legacy physical destinations",physical.length===111);
 for(const e of physical){const leaf=treeBy[e.path];C("physical","actual unchanged physical leaf "+e.path,leaf?.sha===e.git_blob&&leaf.size===e.bytes&&leaf.type==="blob");}

 const plan=P(cur["EXTRA_RECEIVED_TASK33_PLAN.json"]),group=plan.groups[0],caseText=cur[group.case_file],cas=P(caseText),task=cas.providers[0],taskRow=union.providers[138],restorer=cur["restore_received_task33.py"];
 const getOrigin=o=>I.added_cache_bodies[originKey(o.commit,o.path)];
 const descriptorText=getOrigin(group.descriptor_origin),descriptor=P(descriptorText),members=group.carrier.members,contextText=getOrigin(members.dependency_context),context=P(contextText),subset=P(cur["TASK33_CONTEXT_SUBSET.json"]);
 C("task33","fixed single group10 members3 stages",plan.groups.length===1&&cas.providers.length===1&&cas.selected_member_count===10&&Object.keys(members).length===10&&descriptor.original_stage_receipts===3);
 E("task33","plan/base/complete count boundaries",[plan.provider_count_before,plan.provider_count_after,plan.source_object_files_before,plan.source_object_files_added,plan.source_object_files_after],[138,139,276,2,278]);
 E("task33","restorer plan pin",literal(restorer,"PLAN_PIN"),hash(cur["EXTRA_RECEIVED_TASK33_PLAN.json"]));
 E("task33","restorer base pin",literal(restorer,"BASE_UNION_PIN"),hash(cur["PROVIDER_UNION138.json"]));
 E("task33","restorer complete pin",literal(restorer,"COMPLETE_UNION_PIN"),hash(cur["PROVIDER_UNION139.json"]));
 E("task33","restorer validator pin",literal(restorer,"VALIDATOR_PIN"),hash(cur["validate_received_originals.py"]));
 E("task33","restorer CASE pin",literal(restorer,"CASE_PINS")[cas.case_id],hash(caseText));
 E("task33","new plan complete union pin",plan.complete_union_pin,hash(cur["PROVIDER_UNION139.json"]));
 E("task33","new plan base union pin",plan.base_union_pin,hash(cur["PROVIDER_UNION138.json"]));
 E("task33","whole CASE",hash(caseText),group.case_pin);
 E("task33","whole received descriptor",hash(descriptorText),pins(group.descriptor_origin));
 E("task33","descriptor CASE authority",pins(descriptor.case_origin),hash(caseText));
 E("task33","descriptor original tuple",descriptor.original,cas.original);
 E("task33","descriptor partition",descriptor.original_partition,cas.original_partition);
 E("task33","descriptor original source packet",descriptor.original_source_packet_commit,cas.original_source_packet_commit);
 E("task33","descriptor canonical keys",descriptor.canonical_keys,{[task.module]:null});
 E("task33","descriptor complete accepted records",descriptor.accepted_records,cas.providers.map(x=>x.accepted_record));
 E("task33","descriptor complete types",descriptor.full_public_types,{[task.module]:task.full_type});
 E("task33","descriptor carrier",descriptor.carrier,group.carrier);
 E("task33","descriptor receiver",descriptor.receiver,group.receiver_identity);
 C("task33","descriptor verified original receipt boundary",descriptor.schema==="p196-verified-original-modules-receiving-v2"&&descriptor.status==="VERIFIED"&&descriptor.received_original_requests===1&&descriptor.accepted_proof_processes===0&&descriptor.native_processes===0&&descriptor.ref_mutations===0);
 E("task33","139 row/direct imports",taskRow.imports,task.imports);
 E("task33","139 row/source",pair(taskRow.source),pair(task.source));
 E("task33","139 row/object",pair(taskRow.object),pair(task.object));
 E("task33","descriptor/provider exact output",descriptor.providers[task.module],{acceptance_kind:task.acceptance_kind,accepted_key:null,imports:task.imports,object:pair(task.object),source:pair(task.source)});
 C("task33","standalone import-only authority",taskRow.restoration==="received_task33"&&taskRow.accepted_key===null&&taskRow.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
 const baseMap=Object.fromEntries(base.providers.map(x=>[x.module,x]));
 C("task33","original124 context held exactly",context.old_module_count===124&&context.source_object_files===248&&Object.keys(context.dependencies).length===124&&hash(contextText).sha256===cas.dependency_context_sha256&&descriptor.dependency_context_sha256===cas.dependency_context_sha256);
 E("task33","original124 module set",Object.keys(context.dependencies).sort(),Object.keys(cas.expected_old_objects).sort());
 C("task33","subset124 current138 metadata",subset.historical_context_provider_count===124&&subset.selected_base_provider_count===138&&subset.matched_pairs===124&&subset.rows.length===124);
 E("task33","subset current descriptor",subset.descriptor_origin,group.descriptor_origin);
 for(const [module,row]of Object.entries(context.dependencies)){
  C("task33","historical provider present "+module,!!baseMap[module]);
  E("task33","historical/current source pair "+module,pair(row.source),pair(baseMap[module].source));
  E("task33","historical/current object pair "+module,pair(row.object),pair(baseMap[module].object));
  E("task33","historical CASE object "+module,pair(row.object),cas.expected_old_objects[module]);
  const sub=subset.rows.find(r=>r.module===module);E("task33","exact subset record "+module,sub,{module,historical:{source:pair(row.source),object:pair(row.object)},selected138:{source:pair(baseMap[module].source),object:pair(baseMap[module].object)}});
 }
 for(const dep of task.imports)for(const role of ["source","object"])E("task33","direct imported pair "+dep+" "+role,task.direct_dependency_pins[dep][role],pair(baseMap[dep][role]));
 const expectedRoles=[...Object.keys(cas.shared_member_paths),...Object.keys(task.member_paths).map(r=>task.module+"/"+r)];
 E("task33","ten complete member role set",Object.keys(members).sort(),expectedRoles.sort());
 let aggregate=hash(descriptorText).bytes;
 for(const [key,o]of Object.entries(members)){
  const expectedMember=key.includes("/")?task.member_paths[key.slice(task.module.length+1)]:cas.shared_member_paths[key];
  C("task33","exact original portable member path "+key,o.commit===group.carrier.commit&&o.original_member===expectedMember&&o.path===cas.output_prefix+"/members/"+expectedMember);
  const max=key.endsWith("/object")?plan.limits.max_object_bytes:plan.limits.max_metadata_bytes;
  C("task33","individual fixed cap "+key,Number.isSafeInteger(o.bytes)&&o.bytes>0&&o.bytes<=max);aggregate+=o.bytes;
  if(!key.endsWith("/object"))E("task33","complete ordinary member "+key,hash(getOrigin(o)),pins(o));
  else C("task33","object stays metadata-only",getOrigin(o)===undefined&&o.git_blob===taskRow.object.git_blob);
 }
 C("task33","aggregate selected fixed cap",aggregate===plan.measured_selected_and_descriptor_bytes&&aggregate<=plan.limits.max_total_bytes);
 E("task33","exact fixed caps",plan.limits,{max_object_bytes:1840280,max_metadata_bytes:1048576,max_total_bytes:16777216});
 E("task33","accepted record exact ordinary text",P(getOrigin(members[task.module+"/accepted_record"])),task.accepted_record);
 for(const [index,kind]of ["compile","replay","audit"].entries()){
  const text=getOrigin(members[task.module+"/"+kind+"_receipt"]),receipt=P(text),saved=task.saved_stage_records[index];
  E("task33","exact saved "+kind+" receipt",receipt,saved);
  C("task33","historical "+kind+" acceptance is qualified",receipt.kind===kind&&receipt.module===task.module&&receipt.status==="PASS"&&receipt.returncode===0&&receipt.warning_seen===false&&receipt.timed_out===false&&receipt.interrupted===false&&receipt.dependency_context_sha256===cas.dependency_context_sha256);
 }
 E("task33","accepted source matches current source-only intake",hash(cur["accepted-source-inputs/OneSixFourteenEightReturnObstruction.lean.txt"]),pins(members[task.module+"/source"]));
 for(const key of ["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"])C("boundaries","new Task33 preparation zero "+key,plan[key]===0);
 C("boundaries","restoration not executed by preparation",plan.production_intake_performed_by_this_preparation===false&&union.restoration_executed===false);
 const guarded=[
  ["no overwrite",'require(not path.exists() and not path.is_symlink(), "Refuse overwrite")'],
  ["exclusive file creation",'with path.open("xb") as handle:'],
  ["parent symlink exclusion",'require(not any(parent.is_symlink() for parent in path.parents), "Symlink destination")'],
  ["duplicate JSON rejection",'require(key not in result, "Duplicate JSON key")'],
  ["all124 pairs",'require(pair_pin(original[role]) == base[dep][role], "All124 original/current context pairs")'],
  ["metadata caps",'require(total <= MAX_TOTAL_BYTES, "Fixed aggregate restoration cap")'],
  ["installed read-only",'path.chmod(0o444)'],
  ["installed complete readback",'require(pair_pin(pins(path.read_bytes())) == output[module][role], "Installed source/object readback")'],
  ["exact complete set",'require(set(available) == set(complete_by) and len(available) == 139, "Complete139 available set")'],
  ["no trace/ledger",'require(not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json")), "Trace or ledger present")']
 ];
 for(const [name,line]of guarded)C("guards","current new-restorer "+name,restorer.includes(line));
 for(const [name,line]of [
  ["new-restorer result status",'assert t33_result["status"]=="VERIFIED_RECEIVED_TASK33_DATA_ONLY"'],
  ["all old138 preserved after restore",'assert canonical_json({m:old[m] for m in EXPECTED_UNION138_MODULES})==old138_snapshot'],
  ["new complete object count",'assert len(old)==139 and len(old)*2==278 and set(old)==set(EXPECTED_OLD_MODULES)'],
  ["new result source/object count",'assert t33_result["provider_count"]==139 and t33_result["source_object_files"]==2'],
  ["new result exact member count",'assert t33_result["selected_member_count"]==10'],
  ["strict compile warnings",'"-DwarningAsError=true"'],
  ["fixed aggregate wall",'BUDGET=1200'],
  ["fixed8GiB",'CAP=8*1024**3'],
  ["fixed-source freeze",'assert git("show",scope["source_commit"]+":"+SOURCE_PACKET+"/"+name)==path.read_bytes()'],
  ["two distinct reviewers",'assert len(reviewers)==len(set(reviewers))==2']
 ])C("guards","controller "+name,ctrl.includes(line));
 C("guards","literal stage uses remaining aggregate budget",nm.stage.includes("remaining=BUDGET-(time.monotonic()-self.started)")&&nm.stage.includes("process.wait(timeout=remaining)"));
 C("guards","stage fail-closed exit/timeout/interruption/warnings",nm.stage.includes("passed=rc==0 and not timed and not interrupted and failure is None and not warning"));
 E("guards","schema adapter equality",schemas.schema,"p196-next-eight-source-review-schema-allowlist-v1");
 C("guards","adapter/controller schema exact",cur["source_review_contract.py"].includes(schemas.schema)&&ctrl.includes(schemas.schema));
 C("guards","cache reader/current status alignment",cb.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&cur["git_origin_cache.py"].includes('"ACTUAL_DATA_SNAPSHOT_BOUND"'));
 const agents=I.scope_observations.agents,comment=P(I.scope_observations.comment8169365520);
 C("limits","source AGENTS permits8GB20minutes per Lean file",agents.includes("8 GB")&&agents.includes("20 minutes"));
 C("limits","separate30second statement names disabled runner",comment.body.includes("RUN_NATIVE.corrected.disabled.py")&&comment.body.includes("active>30"));
 C("limits","separate comment does not name current packet",!comment.body.includes(id.prefix)&&!comment.body.includes(id.core));
 const ar=P(I.author.report),receipt=P(I.author.receipt),actualFinal=P(I.author.actual_final),authorManifest=P(I.author.manifest);
 C("author","actual final parent metadata",actualFinal.sha===I.author.final&&actualFinal.tree.sha===I.author.tree&&actualFinal.parents.length===1&&actualFinal.parents[0].sha===receipt.author_commit);
 C("author","current author source/binding",ar.source_commit===id.core&&ar.binding_commit===id.binding&&ar.source_tree===id.tree&&receipt.source_commit===id.core&&receipt.binding_commit===id.binding);
 C("author","author count remains separate",ar.current_checks.total===6042&&ar.current_checks.failures===0&&ar.current_checks.independent_control_credit===false);
 C("author","author ordinary/derived input counts",authorManifest.entry_count===111&&authorManifest.part_count===124&&authorManifest.whole_text_reference_count===87);
 C("author","author zero opaque/native/original/parser actions",receipt.opaque_body_reads===0&&receipt.original_requests===0&&receipt.archive_requests===0&&receipt.native_calls===0&&receipt.parser_invocations===0&&receipt.ref_mutations===0);

 const finalTree=P(I.author.actual_tree),finalBy=Object.fromEntries(finalTree.tree.map(x=>[x.path,x]));
 C("author-final","actual author subtree complete",finalTree.sha===I.author.subtree&&finalTree.truncated===false);
 let finalRoot=I.author.tree;for(const [n,p]of I.author.path_chain.entries()){const t=P(I.author.path_trees[finalRoot]),e=t.tree.find(x=>x.path===p.path);C("author-final","actual final preparation path "+n,t.sha===finalRoot&&e?.sha===p.sha&&e.type==="tree");finalRoot=p.sha;}
 C("author-final","actual final preparation subtree",finalRoot===I.author.subtree);
 for(const [path,pin]of Object.entries(m.files)){
  const expected=path==="CONTROL_REVIEW_CONTRACT.json"?hash(I.binding.contract):pin,actual=finalBy[path];
  C("author-final","unchanged operative leaf "+path,actual?.sha===expected.git_blob&&actual.size===expected.bytes);
 }
 E("author-final","manifest preserved through actual author final",{bytes:finalBy["CORE_MANIFEST.json"].size,git_blob:finalBy["CORE_MANIFEST.json"].sha},{bytes:hash(I.manifest).bytes,git_blob:hash(I.manifest).git_blob});
 C("author-final","actual binding leaf through final",finalBy["binding/ACTUAL_SOURCE_BINDING.json"].sha===hash(I.binding.source).git_blob&&finalBy["binding/ACTUAL_SOURCE_BINDING.json"].size===hash(I.binding.source).bytes);
 const cacheNode=finalBy["origin-cache"];C("author-final","unchanged origin-cache subtree",cacheNode.sha===cb.snapshot_cache_tree&&cacheNode.type==="tree");
 return finish();
 function finish(){for(const c of checks){const s=summary[c.group]||(summary[c.group]={passed:0,failed:0});s[c.pass?"passed":"failed"]++;}return {schema:"p196-r134-current-runtime-review-checks-v1",reviewed_commit:id.core,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,groups:summary,checks};}
}
module.exports={check};
