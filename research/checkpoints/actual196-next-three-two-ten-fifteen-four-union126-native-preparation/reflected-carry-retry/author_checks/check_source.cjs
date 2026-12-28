"use strict";
const {canon,J,clone,literal,blocks,methods}=(()=>{
function canon(value){const order=v=>Array.isArray(v)?v.map(order):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,order(v[k])])):v;return JSON.stringify(order(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function J(value){return JSON.stringify(value,null,2)+"\n";}
function clone(value){return JSON.parse(JSON.stringify(value));}
function literal(body,name){const at=body.indexOf(name+"=")>=0?body.indexOf(name+"="):body.indexOf(name+" =");if(at<0)throw Error("Missing literal "+name);const start=body.indexOf("=",at)+1;let p=start;while(/\s/.test(body[p]))p++;const first=body[p];if(first!=="{"&&first!=="[")throw Error("Not JSON "+name);let depth=0,quote=false,esc=false;for(let i=p;i<body.length;i++){const c=body[i];if(quote){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')quote=false;}else if(c==='"')quote=true;else if(c==="{"||c==="[")depth++;else if(c==="}"||c==="]"){depth--;if(depth===0)return {start:p,end:i+1,raw:body.slice(p,i+1),value:JSON.parse(body.slice(p,i+1))};}}throw Error("Unclosed "+name);}
function blocks(body){const m=[...body.matchAll(/^(?:def|class)\s+([A-Za-z_]\w*)[^\n]*\n/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],body.slice(x.index,i+1<m.length?m[i+1].index:body.length)]));}
function methods(body){const c=blocks(body).NativeGate;if(!c)throw Error("NativeGate missing");const m=[...c.matchAll(/^    def\s+([A-Za-z_]\w*)[^\n]*\n/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],c.slice(x.index,i+1<m.length?m[i+1].index:c.length)]));}
function frame(body,before,after,label){if(before===after)throw Error("Empty frame "+label);const count=body.split(before).length-1;if(count!==1)throw Error("Nonunique frame "+label+" "+count);return {body:body.replace(before,after),frame:{label,before,after,count}};}
return {canon,J,clone,literal,blocks,methods,frame};
})();
const {applyJson}=(()=>{
function jsonDelta(before,after,path=[],out=[]){if(canon(before)===canon(after))return out;
if(Array.isArray(before)&&Array.isArray(after)){const key=a=>a&&typeof a==="object"&&!Array.isArray(a)?typeof a.path==="string"?"path":typeof a.name==="string"?"name":typeof a.module==="string"?"module":null:null;
const k=before.length&&after.length&&key(before[0])===key(after[0])?key(before[0]):null;
if(k&&before.every(x=>key(x)===k)&&after.every(x=>key(x)===k)&&new Set(before.map(x=>x[k])).size===before.length&&new Set(after.map(x=>x[k])).size===after.length){const a=clone(before);for(let i=0;i<after.length;i++){if(i<a.length&&a[i][k]===after[i][k]){jsonDelta(a[i],after[i],[...path,i],out);a[i]=clone(after[i]);continue;}const found=a.findIndex((x,j)=>j>=i&&x[k]===after[i][k]);if(found<0){out.push({op:"splice",path,index:i,before:[],after:[after[i]]});a.splice(i,0,clone(after[i]));}else{const removed=a.slice(i,found);out.push({op:"splice",path,index:i,before:removed,after:[]});a.splice(i,found-i);jsonDelta(a[i],after[i],[...path,i],out);a[i]=clone(after[i]);}}if(a.length>after.length)out.push({op:"splice",path,index:after.length,before:a.slice(after.length),after:[]});return out;}
let p=0;while(p<before.length&&p<after.length&&canon(before[p])===canon(after[p]))p++;let s=0;while(s<before.length-p&&s<after.length-p&&canon(before[before.length-1-s])===canon(after[after.length-1-s]))s++;out.push({op:"splice",path,index:p,before:before.slice(p,before.length-s),after:after.slice(p,after.length-s)});return out;}
if(before&&after&&typeof before==="object"&&typeof after==="object"&&!Array.isArray(before)&&!Array.isArray(after)){for(const k of Object.keys(before)){if(!(k in after))out.push({op:"remove",path:[...path,k],before:before[k],index:Object.keys(before).indexOf(k)});else jsonDelta(before[k],after[k],[...path,k],out);}for(const k of Object.keys(after))if(!(k in before))out.push({op:"add",path:[...path,k],after:after[k],index:Object.keys(after).indexOf(k)});return out;}
out.push({op:"replace",path,before,after});return out;}
function applyJson(value,ops,inverse=false){let result=clone(value);for(const initial of inverse?ops.slice().reverse():ops){const o=inverse?{...initial,op:initial.op==="add"?"remove":initial.op==="remove"?"add":initial.op,before:initial.after,after:initial.before}:initial;let p=result;for(const k of o.path.slice(0,-1))p=p[k];const k=o.path.at(-1);if(o.op==="splice"){let a=result;for(const z of o.path)a=a[z];if(canon(a.slice(o.index,o.index+o.before.length))!==canon(o.before))throw Error("Splice mismatch");a.splice(o.index,o.before.length,...clone(o.after));}
else if(o.op==="add"){if(k in p)throw Error("Add exists");const rows=Object.entries(p);rows.splice(o.index===undefined?rows.length:o.index,0,[k,clone(o.after)]);for(const z of Object.keys(p))delete p[z];for(const [z,v] of rows)p[z]=v;}
else if(o.op==="remove"){if(canon(p[k])!==canon(o.before))throw Error("Remove mismatch");delete p[k];}
else if(o.path.length){if(canon(p[k])!==canon(o.before))throw Error("Replace mismatch");p[k]=clone(o.after);}
else{if(canon(result)!==canon(o.before))throw Error("Root mismatch");result=clone(o.after);}}return result;}
function textDelta(before,after){let p=0;while(p<before.length&&p<after.length&&before[p]===after[p])p++;let s=0;while(s<before.length-p&&s<after.length-p&&before[before.length-1-s]===after[after.length-1-s])s++;return{start:p,before:before.slice(p,before.length-s),after:after.slice(p,after.length-s)};}
return {jsonDelta,applyJson,textDelta};
})();
function run(input,hash){
 const C=input.constants,T=input.texts,refs=input.references,checks=[],memo=new Map();
 const H=s=>{if(!memo.has(s))memo.set(s,hash(s));return memo.get(s);};
 const check=(name,pass)=>checks.push({name,pass:Boolean(pass)});
 const eq=(a,b)=>canon(a)===canon(b),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const cur=p=>T["current:"+p],old=p=>T["baseline:"+p],bound=p=>T["bound:"+p],P=k=>JSON.parse(T[k]);
 for(const r of refs)check("complete reference "+r.key,typeof T[r.key]==="string"&&pin(H(T[r.key]),r));
 check("unique complete references",new Set(refs.map(r=>r.key)).size===refs.length&&Object.keys(T).length===refs.length);
 const controller=cur("prepare_next_history_gate.py"),baseline=old("prepare_next_history_gate.py"),scope=P("current:scope.json"),baseScope=P("baseline:scope.json");
 const program=P("current:PROGRAM_DELTA.json"),delta=P("current:CONTROL_DELTA.json"),manifest=P("current:GIT_ORIGIN_CACHE_MANIFEST.json"),oldManifest=P("baseline:GIT_ORIGIN_CACHE_MANIFEST.json");
 const contract=P("bound:CONTROL_REVIEW_CONTRACT.json"),binding=P("bound:binding/ACTUAL_SOURCE_BINDING.json"),evidence=P("bound:binding/ACTUAL_GIT_EVIDENCE.json"),ready=P("bound:READINESS.json");
 const dataBinding=P("current:ORIGIN_CACHE_BINDING.json"),cache=P("current:ACTUAL_CACHE_TREE.json"),schemas=P("current:SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 const coreTree=evidence.actual_preparation_tree,parentTree=evidence.actual_parent_preparation_tree,by=Object.fromEntries(coreTree.tree.map(r=>[r.path,r])),before=Object.fromEntries(parentTree.tree.map(r=>[r.path,r]));
 const relative=p=>p.startsWith(C.prefix+"/")?p.slice(C.prefix.length+1):p;
 const leafPin=(l,p)=>Boolean(l&&l.type==="blob"&&l.mode==="100644"&&l.sha===p.git_blob&&l.size===p.bytes);
 check("fixed source identity",binding.source_commit===C.source_core&&binding.source_tree===C.source_core_tree&&binding.source_subtree===C.source_core_subtree);
 check("actual sole DATA parent",evidence.commit_metadata.sha===C.source_core&&evidence.commit_metadata.tree.sha===C.source_core_tree&&eq(evidence.commit_metadata.parents.map(r=>r.sha),[C.data]));
 check("actual preparation parent",binding.approved_preparation_parent===C.parent&&evidence.actual_parent_metadata.sha===C.parent);
 check("actual DATA identity",dataBinding.snapshot_commit===C.data&&dataBinding.snapshot_tree===C.data_tree&&dataBinding.snapshot_cache_tree===C.cache_tree&&dataBinding.snapshot_actual_metadata.sha===C.data);
 check("bound contract identity",contract.reviewed_commit===C.source_core&&contract.actual_installer_core===C.source_core&&contract.source_identity_binding_pending===false&&contract.status==="CURRENT_SOURCE_BOUND_CONTROLS_PENDING");
 check("current controls pending",ready.activation_ready===false&&ready.root_control_review===null&&ready.independent_control_review===null&&binding.controls_pending===true&&binding.independent_approval===false);
 check("fixed control schema",contract.required_report_schema==="p196-next-three-two-ten-fifteen-four-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 check("literal strict control requirements",eq(contract.required_literals,P("baseline:CONTROL_REVIEW_CONTRACT.json").required_literals)&&eq(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 check("fixed3/7/9/126",scope.new_module_count===3&&scope.new_endpoint_count===7&&scope.new_native_stages===9&&scope.old_module_count===126&&scope.provider_union_count===126);
 check("unarmed prepared scope",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 check("literal module/endpoint order",eq(scope.targets.map(t=>[t.module,t.endpoints]),baseScope.targets.map(t=>[t.module,t.endpoints])));
 check("no provider append",scope.provider_append_required===false&&scope.pending124_dependencies.length===0&&scope.pending126_dependencies.length===0);
 check("Task33/42 excluded",scope.task33_selected_or_imported===false&&scope.task42_selected_or_imported===false);
 check("current first authority",scope.targets[0].source_origin_commit===C.source&&scope.targets[0].original_source_review.commit===C.genuine&&scope.targets[0].source_review_final===C.genuine_final);
 check("later two full records literal",eq(scope.targets.slice(1),baseScope.targets.slice(1)));
 check("current descriptor",H(canon(scope.targets)).sha256===C.descriptor&&contract.target_descriptor_sha256===C.descriptor&&controller.includes('TARGET_DESCRIPTOR_SHA="'+C.descriptor+'"'));
 check("current scope DATA binding",scope.actual_data_snapshot===C.data&&scope.source_intake_final===C.data&&eq(scope.actual_data_binding,dataBinding));
 for(const p of program.programs){
  let forward=old(p.path),reverse=cur(p.path);
  check("program whole pins "+p.path,pin(H(forward),p.before)&&pin(H(reverse),p.after));
  for(const f of p.frames){check("forward occurrence "+p.path+" "+f.label,forward.split(f.before).length-1===f.count);forward=forward.split(f.before).join(f.after);}
  for(const f of p.frames.slice().reverse()){check("reverse occurrence "+p.path+" "+f.label,reverse.split(f.after).length-1===f.count);reverse=reverse.split(f.after).join(f.before);}
  check("whole forward "+p.path,forward===cur(p.path));check("whole inverse "+p.path,reverse===old(p.path));
 }
 check("five plus one constant frames",program.programs.length===2&&program.programs[0].path==="prepare_next_history_gate.py"&&program.programs[0].frames.length===5&&program.programs[1].path==="git_origin_cache.py"&&program.programs[1].frames.length===1);
 const cb=blocks(controller),bb=blocks(baseline),cm=methods(controller),bm=methods(baseline);
 check("28 controller names",Object.keys(cb).length===28&&eq(Object.keys(cb),Object.keys(bb)));
 for(const [n,b]of Object.entries(cb))check("literal callable "+n,b===bb[n]);
 check("seven native methods",Object.keys(cm).length===7&&eq(Object.keys(cm),Object.keys(bm)));
 for(const [n,b]of Object.entries(cm))check("literal native method "+n,b===bm[n]);
 check("strict stage5290",pin(H(cm.stage),C.stage_pin));
 for(const [n,b]of Object.entries(blocks(cur("git_origin_cache.py"))))check("literal cache callable "+n,b===blocks(old("git_origin_cache.py"))[n]);
 check("reader542/134/48",cur("git_origin_cache.py").includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 542, 134, 48"));
 for(const p of delta.pairs){const a=old(p.path),b=cur(p.path);check("delta pins "+p.path,pin(H(a),p.before)&&pin(H(b),p.after));
  if(p.encoding==="json-path-operations"){check("JSON forward "+p.path,J(applyJson(JSON.parse(a),p.operations))===b);check("JSON inverse "+p.path,J(applyJson(JSON.parse(b),p.operations,true))===a);}
  else{const f=p.frame;check("text forward "+p.path,a.slice(f.start,f.start+f.before.length)===f.before&&a.slice(0,f.start)+f.after+a.slice(f.start+f.before.length)===b);check("text inverse "+p.path,b.slice(f.start,f.start+f.after.length)===f.after&&b.slice(0,f.start)+f.before+b.slice(f.start+f.after.length)===a);}
  check("actual parent before "+p.path,leafPin(before[p.path],p.before));check("actual core after "+p.path,leafPin(by[p.path],p.after));
 }
 check("15 complete file pairs",delta.pairs.length===15&&delta.actual_parent===C.parent&&delta.data_commit===C.data);

 const oldPins=literal(baseline,"INPUT_PINS").value,pins=literal(controller,"INPUT_PINS").value,changed=["GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json"];
 check("74 literal input names",Object.keys(pins).length===74&&eq(Object.keys(pins),Object.keys(oldPins)));
 for(const [path,p]of Object.entries(pins)){check("input delta boundary "+path,changed.includes(path)?!eq(p,oldPins[path]):eq(p,oldPins[path]));check("actual executable input "+path,leafPin(by[path],p));if(cur(path)!==undefined)check("whole current input "+path,pin(H(cur(path)),p));}
 check("77 role names retained",Object.keys(contract.roles).length===77&&eq(Object.keys(contract.roles),Object.keys(P("baseline:CONTROL_REVIEW_CONTRACT.json").roles)));
 for(const [role,p]of Object.entries(contract.roles)){const path=relative(p.path);check("actual role "+role,leafPin(by[path],p));check("binding role "+role,["path","bytes","sha256","git_blob"].every(k=>binding.roles[role][k]===p[k]));if(cur(path)!==undefined)check("whole current role "+role,pin(H(cur(path)),p));}
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const files=literal(controller,name).value;check("literal copy list "+name,eq(files,literal(baseline,name).value));check("copy count "+name,files.length===(name==="CONTROL_FILES"?92:83));for(const path of files)check("actual copy "+name+" "+path,by[path]?.type==="blob"&&by[path]?.mode==="100644");}
 const grafts=P("current:ORIGINAL_GIT_BINDINGS.json").grafts;check("111 physical destinations",grafts.length===111);
 for(const row of grafts)check("physical identity "+row.path,leafPin(by[row.path],{bytes:row.bytes,git_blob:row.git_blob||row.git_blob_sha1}));
 check("cache542/134/48",manifest.entries.length===542&&Object.keys(manifest.original_api_commits).length===134&&manifest.scope.addresses===542&&manifest.scope.original_commits===134&&manifest.scope.opaque_binary_entries===48);
 check("540 complete prior entries literal",eq(manifest.entries.slice(0,540),oldManifest.entries));
 for(const [sha,meta]of Object.entries(oldManifest.original_api_commits))check("literal origin metadata "+sha,eq(manifest.original_api_commits[sha],meta));
 check("only two ordinary addresses",eq(manifest.entries.slice(-2).map(e=>[e.original_commit,e.original_path,e.content_kind]),[[C.source,C.source_path,"utf8"],[C.genuine,C.genuine_path,"utf8"]]));
 check("actual cache schema/status",manifest.schema==="p196-git-origin-cache-v1"&&manifest.status==="PREPARED_EXACT_ORIGIN_CACHE"&&dataBinding.schema==="p196-git-origin-cache-binding-v1"&&dataBinding.status==="ACTUAL_DATA_SNAPSHOT_BOUND");
 check("reader actual status assertions",cur("git_origin_cache.py").includes('self.binding["status"] == "ACTUAL_DATA_SNAPSHOT_BOUND"')&&cur("git_origin_cache.py").includes('self.manifest["schema"] == "p196-git-origin-cache-v1"'));
 check("binding counts and manifest",dataBinding.address_count===542&&dataBinding.original_api_commit_count===134&&dataBinding.opaque_member_count===48&&pin(H(cur("GIT_ORIGIN_CACHE_MANIFEST.json")),dataBinding.manifest_origin));
 check("cache prefix and actual tree",manifest.cache_prefix===C.prefix+"/origin-cache"&&dataBinding.cache_prefix===manifest.cache_prefix&&cache.cache_tree===C.cache_tree&&cache.actual_tree.sha===C.cache_tree&&by["origin-cache"].sha===C.cache_tree&&!cache.actual_tree.truncated);
 for(const e of manifest.entries){const path="origin-cache/"+e.original_commit+"/"+e.original_path;check("actual cache leaf "+e.original_commit+":"+e.original_path,leafPin(by[path],{bytes:e.expected.bytes,git_blob:e.expected.git_blob_sha1})&&e.cache_path===C.prefix+"/"+path);}
 const union=P("current:PROVIDER_UNION126.json"),project=P("current:PROJECT_CLOSURE.json"),inventory=P("current:FULL_TYPE_INVENTORY.json"),fields=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 check("126 accepted rows",union.provider_count===126&&union.providers.length===126&&project.old_modules.length===126&&union.accepted_module_rebuilds===0&&union.accepted_module_replays===0);
 for(let i=0;i<126;i++)check("complete provider projection "+i,eq(project.old_modules[i],Object.fromEntries(fields.map(k=>[k,union.providers[i][k]]))));
 const all=[...union.providers,...scope.targets],order=project.project_order,positions=Object.fromEntries(order.map((x,i)=>[x,i]));
 check("129 ordered distinct nodes",order.length===129&&new Set(order).size===129&&eq(order,[...union.order,...scope.targets.map(t=>t.module)]));
 let edgeCount=0;
 for(const row of all){const selected=row.imports.filter(x=>x.startsWith("P196."));edgeCount+=selected.length;check("filtered adjacency "+row.module,eq(project.project_edges[row.module],selected));check("topological imports "+row.module,selected.every(d=>positions[d]<positions[row.module]));}
 check("248 exact internal edges",edgeCount===248&&Object.values(project.project_edges).reduce((n,a)=>n+a.length,0)===248&&Object.keys(project.project_edges).length===129);
 check("literal full project pin",pin(H(cur("PROJECT_CLOSURE.json")),pins["PROJECT_CLOSURE.json"]));
 check("current new project records",eq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));

 const extract=(body,rx)=>[...body.matchAll(rx)].map(m=>body.slice(m.index+m[0].length,body.indexOf(":=",m.index+m[0].length)));
 for(let j=0;j<scope.targets.length;j++){
  const t=scope.targets[j],body=cur(relative(t.source_path)),audit=cur(relative(t.audit_path)),report=JSON.parse(cur(t.original_source_review.local_file)),inv=inventory.modules[j];
  check("source/audit full pins "+t.module,pin(H(body),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&pin(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  check("genuine complete pin "+t.module,pin(H(cur(t.original_source_review.local_file)),t.original_source_review));
  check("current source-review status "+t.module,report.schema==="p196-independent-source-api-review-v1"&&report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.checks_failed===0&&report.native_acceptance===false&&eq(report.blockers,[]));
  check("snapshot and representation "+t.module,schemas.per_module[t.module]===report.schema&&schemas.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit&&report.reviewed_commit===t.review_snapshot_commit&&schemas.representation_per_module[t.module]==="standard-endpoint-maps-trimmed");
  check("complete endpoints "+t.module,report.module===t.module&&eq(report.endpoints,t.endpoints)&&eq(inv.endpoints,t.endpoints));
  check("numeric imported count "+t.module,typeof report.explicit_imported_types==="number"&&Number.isInteger(report.explicit_imported_types)&&report.explicit_imported_types===t.endpoints.length);
  for(const role of ["source","audit"]){
   const entry=report[role],aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
   check("strict origin aliases "+t.module+" "+role,aliases.filter(k=>k in report).every(k=>report[k]===t[role+"_origin_commit"])&&(!("commit"in entry)||entry.commit===t[role+"_origin_commit"]));
   check("complete origin entry "+t.module+" "+role,entry.path===t[role+"_origin_path"]&&entry.bytes===t[role+"_bytes"]&&entry.sha256===t[role+"_sha256"]&&["git_blob","git_blob_sha1"].filter(k=>k in entry).every(k=>entry[k]===t[role+"_git_blob"]));
  }
  const raw=extract(body,/^theorem [A-Za-z0-9_]+/gm),expanded=extract(audit,/^example\b/gm);
  check("exact type counts "+t.module,raw.length===t.endpoints.length&&expanded.length===t.endpoints.length);
  for(let i=0;i<t.endpoints.length;i++){
   const ep=t.endpoints[i];
   for(const [key,value]of [["raw_public_types",raw[i]],["raw_expanded_types",expanded[i]],["full_public_types",raw[i].trim()],["full_expanded_types",expanded[i].trim()]])check("complete "+key+" "+ep,report[key][ep]===value&&inv[key][ep]===value);
   check("full source/audit equality "+ep,raw[i].trim()===expanded[i].trim());
   check("caller arity "+ep,report.explicit_argument_counts[ep]===t.explicit_argument_counts[ep]);
   check("caller order "+ep,eq(typeof report.argument_order[ep]==="string"?report.argument_order[ep].split(/\s+/):report.argument_order[ep],t.argument_order[ep]));
  }
  check("source print inventory "+t.module,eq((body.match(/^#print axioms.*$/gm)||[]).map(line=>line.replace(/^#print axioms\s+/,"")),t.source_axiom_commands));
  check("audit print inventory "+t.module,eq((audit.match(/^#print axioms.*$/gm)||[]).map(line=>line.replace(/^#print axioms\s+/,"")),t.audit_axiom_commands));
  check("direct import closure "+t.module,eq([...body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),t.imports));
 }
 check("helper schema and metadata agree",schemas.schema==="p196-next-three-source-review-schema-allowlist-v1"&&cur("source_review_contract.py").includes('"p196-next-three-source-review-schema-allowlist-v1"')&&controller.includes('"p196-next-three-source-review-schema-allowlist-v1"'));
 const source=cur("sources/TwoTenFifteenFourReturnFrontier.lean.txt"),oldSource=old("sources/TwoTenFifteenFourReturnFrontier.lean.txt");
 check("exact eight-byte private source frame",oldSource.slice(0,14626)+",a,b,c,t"+oldSource.slice(14626)===source&&H(source).bytes-H(oldSource).bytes===8);
 check("actual origin bodies literal",source===T["origin:repaired-source"]&&cur("source-reviews/TwoTenFifteenFourReturnFrontier/COMBINED_REVIEW.json")===T["origin:current-genuine"]);
 const newReport=P("origin:current-genuine"),authorAPI=P("origin:source-author-api"),authorBinding=P("origin:source-author-binding");
 check("current distinct source approval",newReport.independent_review===true&&newReport.source_origin===C.source&&newReport.audit_origin===scope.targets[0].audit_origin_commit&&authorBinding.source_commit===C.source);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check("author current API "+key,eq(newReport[key],authorAPI[key]));
 check("bound contract/readiness pins",pin(H(bound("CONTROL_REVIEW_CONTRACT.json")),binding.bound_contract)&&pin(H(bound("READINESS.json")),binding.bound_readiness));
 check("source-phase contract/scope pins",pin(H(cur("CONTROL_REVIEW_CONTRACT.json")),binding.source_contract)&&pin(H(cur("scope.json")),binding.source_scope));
 check("same full source authority set",eq(binding.current_source_origins,P("current:SOURCE_INTAKE.json").origins)&&eq(contract.current_source_genuine_reports,scope.targets.map(t=>t.original_source_review))&&eq(binding.current_genuine_finals,scope.current_source_genuine_finals));
 const fileDelta=[];
 for(const [path,row]of Object.entries(by))if(row.type==="blob"&&(!before[path]||before[path].sha!==row.sha))fileDelta.push({path,status:before[path]?"MODIFY":"ADD"});
 for(const [path,row]of Object.entries(before))if(row.type==="blob"&&!by[path])fileDelta.push({path,status:"DELETE"});
 check("exact actual25MOD5ADD0DELETE",fileDelta.filter(x=>x.status==="ADD").length===5&&fileDelta.filter(x=>x.status==="MODIFY").length===25&&fileDelta.every(x=>x.status!=="DELETE")&&eq(fileDelta.map(x=>[x.path,x.status]),binding.actual_parent_delta.map(x=>[x.path,x.status])));
 check("all strict callable/resource guards literal",eq(blocks(controller),blocks(baseline))&&eq(methods(controller),methods(baseline)));
 check("preparation action counts zero",["original_requests","archive_requests","opaque_body_reads","native_processes","ref_mutations"].every(k=>binding[k]===0));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-reflected-carry-retry-author-checks-v1",status:failures.length?"FAIL":"SOURCE_ONLY_CURRENT_BINDINGS_PASS_NATIVE_PENDING",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,source_core:C.source_core,binding:C.binding,reference_count:refs.length,reference_bytes:refs.reduce((n,r)=>n+r.bytes,0),scope:C.scope,prior_suites_reexecuted:0,arithmetic_diagnostics_executed:0,original_requests:0,archive_requests:0,opaque_body_reads:0,accepted_proof_processes:0,native_processes:0,ref_mutations:0,independent_approval:false,native_acceptance:false};
}
module.exports={run};
