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

function check(texts,H){
 const checks=[], ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>canon(a)===canon(b), p=k=>JSON.parse(texts[k]), pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const scope=p("after:scope.json"),template=p("template-scope"),beforeScope=p("before:scope.json");
 const contract=p("after:CONTROL_REVIEW_CONTRACT.json"),bound=p("bound:CONTROL_REVIEW_CONTRACT.json"),ready=p("bound:READINESS.json");
 const binding=p("bound:clock-repair-retry/ACTUAL_SOURCE_BINDING.json"),git=p("bound:clock-repair-retry/ACTUAL_GIT_EVIDENCE.json");
 const delta=p("after:CONTROL_DELTA.json"),program=p("after:PROGRAM_DELTA.json"),normal=p("after:clock-repair-retry/ACTUAL_PARENT_NORMALIZATION.json");
 const prefix="research/checkpoints/actual196-next-four-one-four-six-three-union126-native-preparation";
 const core=binding.source_commit;
 ck("actual fixed source core",core==="769b6a2083131473efb4b6eb6ac80fa8253b0ecd"&&binding.reviewed_commit===core);
 ck("actual DATA and sole ancestry",git.source_metadata.sha===core&&git.source_metadata.tree.sha===binding.source_tree&&git.source_metadata.parents.length===1&&git.source_metadata.parents[0].sha===binding.data_commit&&git.data_metadata.parents[0].sha===binding.actual_parent);
 ck("current fixed4/9/12/126 counts",scope.new_module_count===4&&scope.new_endpoint_count===9&&scope.new_native_stages===12&&scope.old_module_count===126&&scope.provider_union_count===126);
 ck("prospective130 is not current acceptance",scope.prospective_selected_provider_count===130&&ready.native_acceptance===false&&binding.activation_ready===false);
 ck("Task33 and Task42 are separate",scope.task33_selected_or_imported===false&&scope.task42_selected_or_imported===false&&scope.task33_acceptance_separate===true&&scope.task42_acceptance_separate===true);
 const freeze=["status","source_commit","activation_base","root_control_review","independent_control_review"];
 ck("exact five actual-parent resets",eq(normal.field_changes.map(x=>x.field),freeze));
 for(const row of normal.field_changes)ck("parent normalization "+row.field,eq(beforeScope[row.field],row.before)&&eq(template[row.field],row.after));
 const normalized=clone(beforeScope);for(const row of normal.field_changes)normalized[row.field]=clone(row.after);
 ck("normalization recovers literal9d prepared template",J(normalized)===texts["template-scope"]);
 for(const key of freeze)ck("current scope remains unarmed "+key,eq(scope[key],template[key]));
 const allowed=new Set([...freeze,"targets","source_intake_final","actual_data_snapshot","actual_data_binding","current_source_genuine_finals"]);
 ck("scope changes have exact allowed field boundary",Object.keys(beforeScope).filter(k=>!eq(beforeScope[k],scope[k])).every(k=>allowed.has(k))&&Object.keys(scope).every(k=>k in beforeScope));
 ck("other three target records literal",eq(scope.targets.slice(1),template.targets.slice(1)));
 const firstKeys=new Set(["source_origin_commit","source_origin_path","source_bytes","source_sha256","source_git_blob","original_source_review","review_snapshot_commit","source_review_final"]);
 ck("first target changes only source/genuine authority",Object.keys(scope.targets[0]).filter(k=>!eq(scope.targets[0][k],template.targets[0][k])).every(k=>firstKeys.has(k)));
 ck("first repaired source be893",scope.targets[0].source_origin_commit==="be89362881b0613466e69c7a8fcd9a1273486fc3");
 ck("original audit7d8 retained",scope.targets[0].audit_origin_commit==="7d8b315610f7596e33f38e2b1ee310898c86faf5");
 ck("literal repaired source copied",texts["after:sources/NineFourteenTenTwelveReturnFrontier.lean.txt"]===texts["source-origin"]);
 ck("literal current genuine copied",texts["after:source-reviews/NineFourteenTenTwelveReturnFrontier/COMBINED_REVIEW.json"]===texts["review-origin"]);
 for(const pair of delta.pairs){
  const a=texts["before:"+pair.path],b=texts["after:"+pair.path];ck("pair complete before pin "+pair.path,pin(H(a),pair.before));ck("pair complete after pin "+pair.path,pin(H(b),pair.after));
  if(pair.encoding==="exact-text-window"){const f=pair.frame;ck("pair forward "+pair.path,a.slice(0,f.start)+f.after+a.slice(f.start+f.before.length)===b);ck("pair inverse "+pair.path,b.slice(0,f.start)+f.before+b.slice(f.start+f.after.length)===a);}
  else{ck("pair forward "+pair.path,J(applyJson(JSON.parse(a),pair.operations))===b);ck("pair inverse "+pair.path,J(applyJson(JSON.parse(b),pair.operations,true))===a);}
 }
 ck("exact18 complete current file pairs",delta.pairs.length===18);
 for(const item of program.programs){let f=texts["before:"+item.path];for(const fr of item.frames){ck("unique program forward "+item.path+" "+fr.label,f.split(fr.before).length-1===fr.count);f=f.replace(fr.before,fr.after);}ck("whole program forward "+item.path,f===texts["after:"+item.path]);let b=texts["after:"+item.path];for(const fr of item.frames.slice().reverse()){ck("unique program inverse "+item.path+" "+fr.label,b.split(fr.after).length-1===fr.count);b=b.replace(fr.after,fr.before);}ck("whole program inverse "+item.path,b===texts["before:"+item.path]);}
 const controller=texts["after:prepare_next_history_gate.py"],oldController=texts["before:prepare_next_history_gate.py"];
 const beforeBlocks=blocks(oldController),afterBlocks=blocks(controller),beforeMethods=methods(oldController),afterMethods=methods(controller);
 ck("all28 callable names",Object.keys(afterBlocks).length===28&&eq(Object.keys(afterBlocks),Object.keys(beforeBlocks)));
 for(const [name,body]of Object.entries(afterBlocks))ck("literal controller body "+name,body===beforeBlocks[name]);
 ck("all7 native methods",Object.keys(afterMethods).length===7);
 for(const [name,body]of Object.entries(afterMethods))ck("literal native method "+name,body===beforeMethods[name]);
 ck("exact strict stage5290",pin(H(afterMethods.stage),{bytes:5290,sha256:"70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc",git_blob:"c42ff67d89c91817eccde743721f1a97c8fcdb7d"}));
 const oldReader=blocks(texts["before:git_origin_cache.py"]),reader=blocks(texts["after:git_origin_cache.py"]);
 for(const[name,body]of Object.entries(reader))ck("literal reader callable "+name,body===oldReader[name]);
 ck("reader exact531/125/48",texts["after:git_origin_cache.py"].includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 531, 125, 48"));
 ck("target descriptor exact canonical bytes",controller.includes('TARGET_DESCRIPTOR_SHA="'+H(canon(scope.targets)).sha256+'"')&&contract.target_descriptor_sha256===H(canon(scope.targets)).sha256&&binding.target_descriptor_sha256===H(canon(scope.targets)).sha256);
 const beforeInputs=literal(oldController,"INPUT_PINS").value,inputs=literal(controller,"INPUT_PINS").value;
 const changedInputs=Object.keys(inputs).filter(k=>!eq(inputs[k],beforeInputs[k]));
 ck("only four exact INPUT_PINS changes",eq(changedInputs,["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]));
 ck("literal74 input names",Object.keys(inputs).length===74&&eq(Object.keys(inputs),Object.keys(beforeInputs)));
 for(const name of changedInputs)ck("current input body pin "+name,pin(H(texts["after:"+name]),inputs[name]));

 const schemas=p("after:SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),inventory=p("after:FULL_TYPE_INVENTORY.json");
 ck("unchanged source-review helper",texts["after:source_review_contract.py"].includes('schemas["schema"] == "p196-next-four-source-review-schema-allowlist-v1"'));
 ck("schema equality across helper/controller/data",schemas.schema==="p196-next-four-source-review-schema-allowlist-v1"&&controller.includes('schemas["schema"]=="'+schemas.schema+'"')&&eq(schemas.allowed,["p196-independent-source-api-review-v1"]));
 let publicTotal=0;
 for(const [index,t]of scope.targets.entries()){
  const source=texts["after:"+t.source_path.slice(prefix.length+1)],audit=texts["after:"+t.audit_path.slice(prefix.length+1)],review=p("after:"+t.original_source_review.local_file);
  for(const [role,body]of [["source",source],["audit",audit]]){const q=H(body),e=review[role];ck(t.module+" "+role+" copied pin",q.bytes===t[role+"_bytes"]&&q.sha256===t[role+"_sha256"]&&q.git_blob===t[role+"_git_blob"]);ck(t.module+" "+role+" genuine identity",e.path===t[role+"_origin_path"]&&e.bytes===q.bytes&&e.sha256===q.sha256&&e.git_blob===q.git_blob);const names=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];const aliases=names.filter(k=>k in review).map(k=>review[k]);if("commit"in e)aliases.push(e.commit);ck(t.module+" "+role+" exact string aliases",aliases.length>0&&aliases.every(x=>x===t[role+"_origin_commit"]));}
  ck(t.module+" genuine exact status/schema/snapshot",review.schema===t.source_review_schema&&review.schema===schemas.per_module[t.module]&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===t.review_snapshot_commit&&review.reviewed_commit===schemas.reviewed_snapshot_commit_per_module[t.module]&&review.native_acceptance===false&&review.checks_failed===0&&eq(review.blockers,[]));
  ck(t.module+" exact endpoint order",review.module===t.module&&eq(review.endpoints,t.endpoints));
  const matches=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...audit.matchAll(/^example\b/gm)];
  const raw=Object.fromEntries(matches.map(m=>[t.module+"."+m[1],source.slice(m.index+m[0].length,source.indexOf(":=",m.index+m[0].length))]));
  const expanded=Object.fromEntries(t.endpoints.map((e,i)=>[e,audit.slice(examples[i].index+examples[i][0].length,audit.indexOf(":=",examples[i].index+examples[i][0].length))]));
  ck(t.module+" exact public/imported counts",matches.length===t.endpoints.length&&examples.length===t.endpoints.length&&eq(Object.keys(raw),t.endpoints));
  ck(t.module+" numeric imported count",Number.isInteger(review.explicit_imported_types)&&review.explicit_imported_types===t.endpoints.length);
  for(const e of t.endpoints){publicTotal++;ck(e+" raw source alias",review.raw_public_types[e]===raw[e]);ck(e+" raw audit alias",review.raw_expanded_types[e]===expanded[e]);ck(e+" full trimmed aliases",raw[e].trim()===expanded[e].trim()&&review.full_public_types[e]===raw[e].trim()&&review.full_expanded_types[e]===expanded[e].trim());ck(e+" retained full inventory",inventory.modules[index].raw_public_types[e]===raw[e]&&inventory.modules[index].raw_expanded_types[e]===expanded[e]);ck(e+" exact callers",review.explicit_argument_counts[e]===t.explicit_argument_counts[e]&&eq(review.argument_order[e],t.argument_order[e]));}
  const prints=body=>[...body.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  ck(t.module+" source print commands",eq(prints(source),t.source_axiom_commands));ck(t.module+" audit print commands",eq(prints(audit),t.audit_axiom_commands));
  ck(t.module+" current review pin",pin(H(texts["after:"+t.original_source_review.local_file]),t.original_source_review));
 }
 ck("nine complete public types",publicTotal===9&&inventory.new_endpoint_count===9&&inventory.new_module_count===4);
 const manifest=p("after:GIT_ORIGIN_CACHE_MANIFEST.json"),oldManifest=p("before:GIT_ORIGIN_CACHE_MANIFEST.json"),cache=p("after:ORIGIN_CACHE_BINDING.json");
 ck("531/125/48 manifest counts",manifest.entries.length===531&&Object.keys(manifest.original_api_commits).length===125&&manifest.scope.addresses===531&&manifest.scope.original_commits===125&&manifest.entries.filter(x=>x.content_kind!=="utf8").length===48);
 ck("only two ordinary cache additions",manifest.entries.slice(529).every(x=>x.content_kind==="utf8")&&manifest.scope.new_addresses===2&&manifest.scope.new_complete_text_hash_checks===2);
 for(let i=0;i<529;i++)ck("literal previous cache mapping "+i,eq(manifest.entries[i],oldManifest.entries[i]));
 for(const [sha,row]of Object.entries(oldManifest.original_api_commits))ck("literal previous origin metadata "+sha,eq(manifest.original_api_commits[sha],row));
 ck("cache schema/status matches literal reader",cache.schema==="p196-git-origin-cache-binding-v1"&&cache.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&manifest.schema==="p196-git-origin-cache-v1");
 ck("cache binding current cardinalities",cache.address_count===531&&cache.original_api_commit_count===125&&cache.opaque_member_count===48);
 ck("actual DATA snapshot authority",cache.snapshot_commit===binding.data_commit&&cache.snapshot_tree===binding.data_tree&&cache.snapshot_cache_tree===binding.data_cache_tree&&cache.snapshot_actual_metadata.sha===cache.snapshot_commit&&cache.snapshot_actual_metadata.tree.sha===cache.snapshot_tree);
 ck("manifest pin exact",pin(H(texts["after:GIT_ORIGIN_CACHE_MANIFEST.json"]),cache.manifest_origin)&&cache.manifest_origin.commit===cache.snapshot_commit);
 let tree=cache.snapshot_tree;for(const [i,row]of cache.snapshot_cache_path_chain.entries()){ck("connected cache path "+i,row.tree===tree&&row.type==="tree"&&row.mode==="040000"&&row.path===cache.cache_prefix.split("/")[i]);tree=row.sha;}ck("final cache tree exact",tree===cache.snapshot_cache_tree);
 const actualBy=Object.fromEntries(git.source_subtree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 for(const e of manifest.entries){const leaf=actualBy[e.cache_path.slice(prefix.length+1)];ck("actual cache leaf "+e.original_commit+":"+e.original_path,leaf&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&leaf.mode===e.expected.mode&&leaf.type===e.expected.type);}
 for(const e of manifest.entries.slice(529)){let root=manifest.original_api_commits[e.original_commit].tree.sha;ck("new origin root "+e.original_commit,root===e.original_root_tree);for(const row of e.original_path_chain){ck("connected new original path "+e.original_commit+":"+row.path,row.parent_tree_sha===root);root=row.sha;}ck("new origin exact leaf "+e.original_commit,root===e.expected.git_blob_sha1&&e.original_leaf.sha===root&&e.original_leaf.size===e.expected.bytes);}
 ck("new addresses only current source/report",eq(manifest.entries.slice(529).map(e=>e.original_commit),[scope.targets[0].source_origin_commit,scope.targets[0].original_source_review.commit]));

 const project=p("after:PROJECT_CLOSURE.json"),union=p("after:PROVIDER_UNION126.json");
 ck("literal126 union input pin",pin(H(texts["after:PROVIDER_UNION126.json"]),beforeInputs["PROVIDER_UNION126.json"]));
 ck("literal full closure input pin",pin(H(texts["after:PROJECT_CLOSURE.json"]),beforeInputs["PROJECT_CLOSURE.json"]));
 ck("literal full type inventory input pin",pin(H(texts["after:FULL_TYPE_INVENTORY.json"]),beforeInputs["FULL_TYPE_INVENTORY.json"]));
 const fields=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 ck("126 complete selected providers",union.providers.length===126&&union.provider_count===126&&union.source_object_files===252&&project.old_modules.length===126);
 for(const [i,row]of union.providers.entries())ck("complete project provider projection "+i,eq(project.old_modules[i],Object.fromEntries(fields.map(k=>[k,row[k]]))));
 ck("exact current four project new-module rows",eq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 const order=union.order.concat(scope.targets.map(t=>t.module));ck("exact130-node current order",order.length===130&&new Set(order).size===130&&eq(project.project_order,order));
 const seen=new Set();let edges=0;for(const row of project.old_modules.concat(project.new_modules)){const deps=row.imports.filter(x=>x.startsWith("P196."));edges+=deps.length;ck("filtered exact dependency row "+row.module,eq(project.project_edges[row.module],deps)&&deps.every(x=>seen.has(x)));seen.add(row.module);}
 ck("exact247 P196-only edges",edges===247&&Object.keys(project.project_edges).length===130);
 const beforeBy=Object.fromEntries(git.parent_subtree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const graft=p("after:ORIGINAL_GIT_BINDINGS.json");ck("111 original physical bindings",graft.grafts.length===111&&graft.original_payload_downloads===0&&pin(H(texts["after:ORIGINAL_GIT_BINDINGS.json"]),beforeInputs["ORIGINAL_GIT_BINDINGS.json"]));
 for(const row of graft.grafts){const a=actualBy[row.path],b=beforeBy[row.path];ck("literal actual physical graft "+row.path,a&&b&&a.mode==="100644"&&a.type==="blob"&&a.size===row.bytes&&a.sha===row.git_blob&&eq(a,b));}
 for(const [role,expected]of Object.entries(contract.roles)){const name=expected.path.slice(prefix.length+1),a=actualBy[name];ck("actual role "+role,a&&a.mode==="100644"&&a.type==="blob"&&a.size===expected.bytes&&a.sha===expected.git_blob&&eq(expected,bound.roles[role])&&eq(expected,binding.roles[role]));}
 ck("exact77 roles",Object.keys(contract.roles).length===77&&Object.keys(binding.roles).length===77&&git.actual_roles.length===77);
 for(const [name,expected]of Object.entries(inputs)){const a=actualBy[name];ck("actual input leaf "+name,a&&a.mode==="100644"&&a.size===expected.bytes&&a.sha===expected.git_blob&&eq(binding.exact_input_pins[name],expected));}
 const restorationPrograms=Object.keys(inputs).filter(x=>/^restore.*\.py$/.test(x)).concat(["original_provider.py","validate_received_originals.py"]);ck("literal17 restoration support programs",restorationPrograms.length===17&&new Set(restorationPrograms).size===17&&restorationPrograms.every(x=>eq(actualBy[x],beforeBy[x])));
 const expectedModify=new Set(delta.pairs.map(x=>x.path).concat(["CONTROL_DELTA.json","CORE_MANIFEST.json"]));
 ck("exact20 modifications",git.exact_parent_file_delta.modify.length===20&&git.exact_parent_file_delta.modify.every(x=>expectedModify.has(x.path))&&expectedModify.size===20);
 const expectedAdd=new Set(delta.new_files.map(x=>x.path).concat(delta.cache_additions.map(x=>x.path.slice(prefix.length+1))));
 ck("exact5 additions",git.exact_parent_file_delta.add.length===5&&git.exact_parent_file_delta.add.every(x=>expectedAdd.has(x.path))&&expectedAdd.size===5);
 ck("zero deletion",git.exact_parent_file_delta.delete.length===0);
 let unchanged=0;for(const [path,row]of Object.entries(beforeBy)){if(expectedModify.has(path))continue;ck("preserved prior actual blob "+path,eq(actualBy[path],row));unchanged++;}
 ck("all762 unmodified prior blobs literal",unchanged===762);
 const coreManifest=p("after:CORE_MANIFEST.json");
 for(const [path,expected]of Object.entries(coreManifest.files)){const a=actualBy[path];ck("complete core manifest leaf "+path,a&&a.size===expected.bytes&&a.sha===expected.git_blob&&a.mode==="100644");}
 ck("current77-role manifest",eq(coreManifest.roles,contract.roles)&&coreManifest.role_count===77&&coreManifest.input_count===74);
 ck("actual bound contract/current source identity",bound.reviewed_commit===core&&bound.actual_installer_core===core&&bound.source_identity_binding_pending===false&&bound.status==="ACTUAL_CURRENT_SOURCE_BOUND_CONTROLS_PENDING");
 ck("bound readiness exact source/data",ready.source_commit===core&&ready.data_commit===binding.data_commit&&ready.source_identity_binding_pending===false&&ready.activation_ready===false&&ready.root_control_review===null&&ready.independent_control_review===null);
 ck("current control requirements not weakened",eq(contract.required_literals,p("before:CONTROL_REVIEW_CONTRACT.json").required_literals)&&eq(contract.required_literals,bound.required_literals)&&contract.controls_required.length===2&&contract.distinct_reviewer_strings_required===true&&contract.current_approval===false&&bound.current_approval===false);
 ck("exact five freeze fields retained",eq(contract.freeze_fields,freeze)&&eq(bound.freeze_fields,freeze));
 ck("current cache source roles",contract.roles.origin_cache_binding.git_blob===H(texts["after:ORIGIN_CACHE_BINDING.json"]).git_blob&&contract.roles.origin_cache_manifest.git_blob===H(texts["after:GIT_ORIGIN_CACHE_MANIFEST.json"]).git_blob);
 ck("current source authority coherent",eq(p("after:CURRENT_SOURCE_AUTHORITY.json").targets,scope.targets)&&eq(p("after:CURRENT_SOURCE_AUTHORITY.json").genuine_finals,scope.current_source_genuine_finals));
 ck("historical suites separately qualified",p("after:clock-repair-retry/HISTORICAL_RECORDS.json").old_checks_reexecuted===0&&p("after:clock-repair-retry/HISTORICAL_RECORDS.json").old_check_credit===0);
 ck("zero execution/intake/ref boundary",["original_requests","parser_invocations","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations","old_suites_reexecuted"].every(k=>binding[k]===0));
 return {schema:"p196-next-four-clock-retry-focused-author-checks-v1",source_commit:core,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,
 qualification:"Fresh current-delta, actual-source/data, admission and physical-destination checks only. No old arithmetic/author/control suite, original parser, compiler, native provider proof, archive or opaque payload was executed or acquired.",
 original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,old_suites_reexecuted:0,ref_mutations:0};
}
module.exports={check};
