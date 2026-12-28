"use strict";
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function clone(x){return JSON.parse(JSON.stringify(x));}
function parentAt(o,path){return path.slice(0,-1).reduce((x,k)=>x[k],o);}
function applyJSONFrames(text,frames,orders,reverse){
 let o=JSON.parse(text);
 for(const f of reverse?[...frames].reverse():frames){
  const p=parentAt(o,f.path),key=f.path[f.path.length-1],from=reverse?"after":"before",to=reverse?"before":"after";
  const exists=Object.prototype.hasOwnProperty.call(p,key);
  if(exists!==f[from+"_exists"]||(exists&&!equal(p[key],f[from])))throw Error("JSON frame precondition "+f.path.join("."));
  if(f[to+"_exists"])p[key]=clone(f[to]);else delete p[key];
 }
 for(const f of orders||[]){
  let x=f.path.length?f.path.reduce((v,k)=>v[k],o):o;const order=f[reverse?"before":"after"];
  if(!equal([...Object.keys(x)].sort(),[...order].sort()))throw Error("JSON key order domain "+f.path.join("."));
  const y=Object.fromEntries(order.map(k=>[k,x[k]]));if(f.path.length)parentAt(o,f.path)[f.path[f.path.length-1]]=y;else o=y;
 }
 return JSON.stringify(o,null,2)+"\n";
}
function applyTextFrame(text,f,reverse){
 const from=reverse?f.after:f.before,to=reverse?f.before:f.after;
 if(text.slice(f.offset,f.offset+from.length)!==from)throw Error("Text frame offset");
 return text.slice(0,f.offset)+to+text.slice(f.offset+from.length);
}
function applyProgramFrames(text,frames,reverse){
 for(const f of reverse?[...frames].reverse():frames){
  const from=reverse?f.after:f.before,to=reverse?f.before:f.after;
  if(text.split(from).length-1!==f.count)throw Error("Program frame count "+f.id);
  text=text.split(from).join(to);
 }return text;
}
function sortedObject(v){if(Array.isArray(v))return v.map(sortedObject);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sortedObject(v[k])]));return v;}
function pythonCanonical(v){return JSON.stringify(sortedObject(v)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function pinEquals(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function parseInputPins(s){return JSON.parse(s.match(/^INPUT_PINS\s*=\s*(\{[\s\S]*?^\})/m)[1]);}
function topBlocks(s){const x=[...s.matchAll(/^(?:def|class) (\w+)/gm)],out={};for(let i=0;i<x.length;i++)out[x[i][1]]=s.slice(x[i].index,i+1<x.length?x[i+1].index:s.length);return out;}
function nativeMethods(s){const x=[...s.matchAll(/^    def (\w+)/gm)],out={};const clsEnd=s.indexOf("\ndef execute():",s.indexOf("class NativeGate:"));for(let i=0;i<x.length;i++)out[x[i][1]]=s.slice(x[i].index,i+1<x.length?x[i+1].index:clsEnd+1);return out;}

"use strict";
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

function declarationBody(s,n){
 const ds=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];const i=ds.findIndex(d=>d[1]===n);if(i<0)throw Error(n);
 let end=i+1<ds.length?ds[i+1].index:s.length;let b=s.slice(ds[i].index,end);
 b=b.split(/^#print axioms/m)[0].split(/^end /m)[0];
 b=b.replace(/\n\/--[\s\S]*?-\/\s*$/,"");return b.trimEnd();
}

function run(I,H){
 const checks=[];let group="delta";
 const ck=(name,ok)=>checks.push({group,name,ok:!!ok});
 const read=n=>{const r=I.references[n];if(!r)throw Error("Missing reference "+n);return {...r,content:I.bodies[r.body].content};};
 const sel=I.selection,before=p=>read(sel.before[p]),after=p=>read(sel.after[p]),role=p=>read(sel.roles[p]);
 const delta=JSON.parse(read(sel.core["CONTROL_DELTA.json"]).content),program=JSON.parse(read(sel.core["carry-split-retry/PROGRAM_DELTA.json"]).content);
 const contract=JSON.parse(read(sel.binding["CONTROL_REVIEW_CONTRACT.json"]).content),draft=JSON.parse(read(sel.core["CONTROL_REVIEW_CONTRACT.json"]).content);
 const binding=JSON.parse(read(sel.binding["binding/ACTUAL_SOURCE_BINDING.json"]).content),scope=JSON.parse(after("scope.json").content),prior=JSON.parse(read(sel.prior_control).content);
 const inputFailures=[];
 for(const [git,b]of Object.entries(I.bodies))if(!pinEquals(H(b.content),b.hash)||b.hash.git_blob!==git)inputFailures.push(git);
 for(const [n,r]of Object.entries(I.references))if(!r.complete||!I.bodies[r.body]||!pinEquals(r.hash,I.bodies[r.body].hash)||!/^[a-f0-9]{40}$/.test(r.ref))inputFailures.push(n);
 ck("all complete ordinary input bodies and aliases authenticated",inputFailures.length===0);
 ck("actual current source identity",I.actual.core.sha==="d228a14fbc07cd71a9f4c1fc372935c48759ceb6"&&I.actual.core.tree.sha==="330fd9e554103f4d7efece3c1e06a428154058d3");
 ck("actual source is sole child of DATA",I.actual.core.parents.length===1&&I.actual.core.parents[0].sha===I.actual.data.sha&&I.actual.data.sha==="0e8becb57114bb9ae35586b51df36cd9790e4b16");
 ck("actual DATA is sole child of retired inactive parent",I.actual.data.parents.length===1&&I.actual.data.parents[0].sha===I.actual.parent.sha&&I.actual.parent.sha===delta.actual_parent);
 ck("declared baseline current control",delta.baseline_runtime==="56a172c37f1c928fb11deefd0ac57b25ae086bcb"&&prior.reviewed_commit===delta.baseline_runtime&&prior.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("twenty-two exact actual-parent pairs",delta.pairs.length===22);
 const prefix=loadPrefix(contract),diff=I.actual.core_diff;
 for(const p of delta.pairs){
  const b=before(p.path).content,a=after(p.path).content;
  ck("pair complete pins "+p.path,pinEquals(H(b),p.before)&&pinEquals(H(a),p.after));
  const f=p.kind==="json"?applyJSONFrames(b,p.frames,p.key_order_frames,false):applyTextFrame(b,p.frame,false);
  const r=p.kind==="json"?applyJSONFrames(a,p.frames,p.key_order_frames,true):applyTextFrame(a,p.frame,true);
  ck("exact forward "+p.path,f===a);ck("exact inverse "+p.path,r===b);
  const d=diff.find(d=>d.path===prefix+"/"+p.path);
  ck("actual parent leaves "+p.path,d?.status==="MODIFY"&&d.before.sha===p.before.git_blob&&d.after.sha===p.after.git_blob);
 }
 const expectedChanged=[...delta.pairs.map(p=>p.path),delta.cache_append.path,...delta.self_referential_metadata_excluded].sort();
 ck("actual twenty-five modifications only",equal(diff.filter(d=>d.status==="MODIFY").map(d=>d.path.slice(prefix.length+1)).sort(),expectedChanged));
 const expectedAdded=[...delta.added_ordinary_files.map(x=>x.path),...delta.cache_append.appended_entries.map(e=>e.cache_path.slice(prefix.length+1))].sort();
 ck("actual eleven additions only",equal(diff.filter(d=>d.status==="ADD").map(d=>d.path.slice(prefix.length+1)).sort(),expectedAdded)&&diff.length===36);
 ck("no change outside selected ordinary prefix",diff.every(d=>d.path.startsWith(prefix+"/")&&d.after?.type==="blob"&&d.after.mode==="100644"));
 const norm=JSON.parse(read(sel.added["carry-split-retry/ACTUAL_PARENT_NORMALIZATION.json"]).content);
 ck("exact five frozen-field normalization",equal(norm.frames.map(f=>f.path.join(".")),["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ck("normalization authentic actual scope",pinEquals(H(before("scope.json").content),norm.actual_scope_pin));
 ck("normalization returns prepared baseline bytes",pinEquals(H(applyJSONFrames(before("scope.json").content,norm.frames,[],false)),norm.prepared_baseline_scope_pin));
 const oldCode=before("prepare_next_history_gate.py").content,code=after("prepare_next_history_gate.py").content;
 ck("only two controller constant frames",program.programs.controller.length===2&&equal(program.programs.controller.map(f=>f.id),["four_input_pins","current_target_descriptor"]));
 ck("whole controller inverse",applyProgramFrames(code,program.programs.controller,true)===oldCode);
 ck("whole controller forward",applyProgramFrames(oldCode,program.programs.controller,false)===code);
 ck("only reader count frame",program.programs.reader.length===1&&program.programs.reader[0].before==="ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 490, 109, 46"&&program.programs.reader[0].after==="ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 496, 111, 46");
 ck("whole reader inverse",applyProgramFrames(after("git_origin_cache.py").content,program.programs.reader,true)===before("git_origin_cache.py").content);
 ck("all code after the constants literal",code.slice(code.indexOf("\ndef sha("))===oldCode.slice(oldCode.indexOf("\ndef sha(")));
 const oldTop=topBlocks(oldCode),nowTop=topBlocks(code),oldMethods=nativeMethods(oldCode),nowMethods=nativeMethods(code);
 ck("twenty-eight top callables retained",Object.keys(nowTop).length===28&&equal(Object.keys(oldTop),Object.keys(nowTop)));
 for(const n of Object.keys(nowTop))ck("literal controller callable "+n,nowTop[n]===oldTop[n]);
 ck("seven native methods retained",Object.keys(nowMethods).length===7&&equal(Object.keys(oldMethods),Object.keys(nowMethods)));
 for(const n of Object.keys(nowMethods))ck("literal native method "+n,nowMethods[n]===oldMethods[n]);
 ck("strict stage exact5290 bytes",H(nowMethods.stage).bytes===5290&&H(nowMethods.stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 const oldPins=parseInputPins(oldCode),pins=parseInputPins(code),changed=Object.keys(pins).filter(k=>!equal(pins[k],oldPins[k]));
 ck("sixty-nine input pins remain",Object.keys(pins).length===69&&equal(Object.keys(pins),Object.keys(oldPins)));
 ck("only four pin entries changed",equal(changed,["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]));
 for(const p of changed)ck("current changed input pin "+p,pinEquals(pins[p],H(after(p).content)));
 ck("current descriptor canonical bytes",H(pythonCanonical(scope.targets)).sha256===contract.target_descriptor_sha256&&code.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'));

 group="current-cache-and-interfaces";
 const cacheOld=JSON.parse(before(delta.cache_append.path).content),cacheNow=JSON.parse(after(delta.cache_append.path).content);
 const cacheForward=JSON.parse(applyJSONFrames(before(delta.cache_append.path).content,delta.cache_append.metadata_frames,[],false));
 cacheForward.entries.push(...delta.cache_append.appended_entries);Object.assign(cacheForward.original_api_commits,delta.cache_append.appended_origin_records);
 ck("whole cache exact forward append",JSON.stringify(cacheForward,null,2)+"\n"===after(delta.cache_append.path).content);
 const cacheUndo=clone(cacheNow);cacheUndo.entries.splice(490);for(const k of Object.keys(delta.cache_append.appended_origin_records))delete cacheUndo.original_api_commits[k];
 ck("whole cache exact inverse",applyJSONFrames(JSON.stringify(cacheUndo,null,2)+"\n",delta.cache_append.metadata_frames,[],true)===before(delta.cache_append.path).content);
 ck("all490 inherited cache records literal",cacheOld.entries.length===490&&equal(cacheOld.entries,cacheNow.entries.slice(0,490)));
 ck("all109 inherited origin records literal",Object.keys(cacheOld.original_api_commits).length===109&&Object.keys(cacheOld.original_api_commits).every(k=>equal(cacheOld.original_api_commits[k],cacheNow.original_api_commits[k])));
 ck("exact current496/111/46 cache",cacheNow.entries.length===496&&Object.keys(cacheNow.original_api_commits).length===111&&cacheNow.entries.filter(e=>e.content_kind==="opaque_binary").length===46);
 ck("exact six new ordinary entries",delta.cache_append.appended_entries.length===6&&equal(cacheNow.entries.slice(490),delta.cache_append.appended_entries)&&delta.cache_append.appended_entries.every(e=>e.content_kind==="utf8"));
 const cb=JSON.parse(after("ORIGIN_CACHE_BINDING.json").content);
 ck("actual DATA/cache snapshot coupled",cb.snapshot_commit===I.actual.data.sha&&cb.snapshot_tree===I.actual.data.tree.sha&&cb.snapshot_cache_tree===I.actual.cache_path.leaf.sha&&cb.snapshot_cache_tree==="7bd432c2d0873fe8c9c0ee9ab81387c7e8c80b0e");
 ck("manifest pin coupled",pinEquals(cb.manifest_origin,H(after(delta.cache_append.path).content)));
 for(const p of I.actual.new_cache_proofs){
  const e=p.entry,leaf=p.origin.leaf,local=p.cache.leaf;
  ck("new actual source/review origin "+e.original_path,p.origin.commit.sha===e.original_commit&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&leaf.type==="blob"&&leaf.mode==="100644");
  ck("new actual cache leaf "+e.original_path,local.sha===leaf.sha&&local.size===leaf.size&&p.cache.commit.sha===I.actual.core.sha);
  ck("new origin API record exact "+e.original_path,equal(cacheNow.original_api_commits[e.original_commit],p.origin.commit));
  ck("new read role and cap "+e.original_path,e.read_roles.length===1&&["target_source","target_genuine"].includes(e.read_roles[0].role)&&e.read_roles[0].maximum_bytes===1048576&&e.expected.bytes<1048576);
 }
 const targets=JSON.parse(after("TARGET_AUTHORITY_BINDINGS.json").content),full=JSON.parse(role("full_type_inventory").content),proj=JSON.parse(role("project_closure").content),union=JSON.parse(role("complete_provider_union").content);
 const expectedModules=["NongrowingReturnObstructions","FiveTwoNineReturnFrontier","OneFiveThirteenNineReturnFrontier"].map(n=>"P196.Actual196NongrowthAdjacency."+n);
 ck("fixed three repaired modules",equal(scope.targets.map(t=>t.module),expectedModules)&&equal(scope.targets,targets.targets));
 ck("fixed3/14/9/124 scope",scope.new_module_count===3&&scope.new_endpoint_count===14&&scope.new_native_stages===9&&scope.old_module_count===124);
 ck("accepted modules remain import-only",scope.old_builds===0&&scope.old_replays===0&&scope.task33_selected_or_imported===false);
 ck("full type inventory byte literal",pinEquals(H(role("full_type_inventory").content),prior.full_type_inventory));
 ck("project closure byte literal",pinEquals(H(role("project_closure").content),prior.project_closure)&&proj.project_order.length===127&&Object.values(proj.project_edges).reduce((n,x)=>n+x.length,0)===244);
 ck("whole selected124 union byte literal",pinEquals(H(role("complete_provider_union").content),prior.complete_provider_union)&&union.provider_count===124&&union.providers.length===124);
 const seven=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 ck("current124 complete provider projection",equal(proj.old_modules,union.providers.map(r=>Object.fromEntries(seven.map(k=>[k,r[k]])))));
 ck("no Task33 selected or imported",!proj.project_order.includes("P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction")&&targets.new_targets_exclude_task33===true);
 const allow=JSON.parse(after("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json").content);
 for(let i=0;i<scope.targets.length;i++){
  const t=scope.targets[i],sr=read(sel.original_source[i]),ar=read(sel.original_audit[i]),gr=read(sel.genuine[i]),g=JSON.parse(gr.content),f=full.modules[i],module=t.module;
  ck("actual repaired source origin "+module,sr.ref==="a4f09476a9f76f606b7750b5ff665245da360efa"&&sr.ref===t.source_origin_commit&&sr.path===t.source_origin_path&&sr.hash.git_blob===t.source_git_blob&&sr.hash.sha256===t.source_sha256&&sr.hash.bytes===t.source_bytes);
  ck("local source equals current exact authority "+module,after(t.source_path.slice(prefix.length+1)).content===sr.content);
  ck("original audit authority retained "+module,ar.ref===t.audit_origin_commit&&ar.path===t.audit_origin_path&&ar.hash.git_blob===t.audit_git_blob&&ar.hash.sha256===t.audit_sha256&&ar.hash.bytes===t.audit_bytes);
  const ap=I.actual.audit_proofs[i];ck("original and local audit actual leaves "+module,ap.origin.leaf.sha===t.audit_git_blob&&ap.local.leaf.sha===t.audit_git_blob&&ap.local.commit.sha===I.actual.core.sha);
  ck("actual current genuine source authority "+module,g.reviewed_commit===sr.ref&&g.source_origin===sr.ref&&g.audit_origin===ar.ref&&g.source.path===sr.path&&g.audit.path===ar.path);
  ck("genuine schema/status/native boundary "+module,g.schema==="p196-independent-source-api-review-v1"&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&g.checks_failed===0&&g.checks_passed>0);
  ck("current genuine whole origin "+module,gr.ref==="2f06833592152daba555b64aef546c2b7177cf0f"&&gr.ref===t.original_source_review.commit&&gr.path===t.original_source_review.path&&pinEquals(gr.hash,t.original_source_review));
  ck("current schema representation and snapshot "+module,allow.per_module[module]===g.schema&&allow.representation_per_module[module]===t.source_review_representation&&allow.reviewed_snapshot_commit_per_module[module]===sr.ref&&t.review_snapshot_commit===sr.ref&&t.source_review_final==="54a04a471ec82fda2c18b860c601d1c7900bb677");
  const extracted=extractNative119(sr.content,ar.content,module);
  ck("all complete current endpoints "+module,equal(extracted.public_names,t.endpoints)&&equal(f.endpoints,t.endpoints)&&g.explicit_imported_types===[5,1,8][i]&&t.explicit_imported_types===[5,1,8][i]);
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("exact current full interface "+module+"/"+k,equal(extracted[k],g[k])&&equal(extracted[k],f[k]));
  ck("all exact current imported callers "+module,t.endpoints.every(n=>extracted.calls[n].endpoint===n&&equal(extracted.calls[n].args,t.argument_order[n])&&t.explicit_argument_counts[n]===extracted.explicit_argument_counts[n]));
  const imports=[...sr.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  ck("actual current dependency edges "+module,equal(imports,t.imports)&&equal(imports.filter(n=>n.startsWith("P196.")),proj.project_edges[module]));
  const currentSF=program.source_frames[i],oldSource=before(currentSF.local_file).content;
  ck("only reviewed87-byte proof frame "+module,applyTextFrame(oldSource,currentSF,false)===sr.content&&applyTextFrame(sr.content,currentSF,true)===oldSource&&H(sr.content).bytes-H(oldSource).bytes===87);
 }

 group="current-actual-binding";
 ck("actual binding sole child of current core",I.actual.binding.sha==="fa53ef6e9eb3772250163db9de5b11c541de6548"&&I.actual.binding.parents.length===1&&I.actual.binding.parents[0].sha===I.actual.core.sha);
 ck("binding exact source tree and subtree",binding.source_commit===I.actual.core.sha&&binding.source_tree===I.actual.core.tree.sha&&binding.source_subtree===I.actual.core_path.leaf.sha);
 ck("binding fixed counts",binding.new_module_count===3&&binding.new_endpoint_count===14&&binding.new_native_stages===9&&binding.selected_retained_provider_count===124&&binding.prospective_selected_module_count===127);
 ck("current contract schema and status",contract.schema==="p196-next-three-nongrowing-return-chain-review-contract-v1"&&contract.required_report_schema==="p196-next-three-nongrowing-return-chain-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("current contract binds actual executable identity",contract.reviewed_commit===I.actual.core.sha&&contract.actual_installer_core===I.actual.core.sha&&contract.source_identity_binding_pending===false);
 ck("strict required literals preserved",equal(contract.required_literals,draft.required_literals)&&equal(contract.required_literals,Object.fromEntries(Object.keys(contract.required_literals).map(k=>[k,prior[k]]))));
 ck("strict five freeze fields",equal(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ck("current72 role set exact",Object.keys(contract.roles).length===72&&equal(Object.keys(contract.roles),Object.keys(binding.roles))&&I.actual.role_proofs.length===72);
 const changedRoles=Object.keys(contract.roles).filter(k=>!pinEquals(contract.roles[k],prior[k])||contract.roles[k].path!==prior[k].path);
 ck("only five operative role pins changed",equal(changedRoles,["controller","origin_cache_adapter","origin_cache_binding","origin_cache_manifest","source_review_schema_allowlist"]));
 for(const [k,pin]of Object.entries(contract.roles)){
  const r=role(k),proof=I.actual.role_proofs.find(p=>p.role===k),b=binding.roles[k];
  ck("whole current role "+k,pinEquals(H(r.content),pin)&&pin.path.startsWith(prefix+"/"));
  ck("actual current role leaf "+k,proof.proof.commit.sha===I.actual.core.sha&&proof.proof.leaf.type==="blob"&&proof.proof.leaf.mode==="100644"&&proof.proof.leaf.sha===pin.git_blob&&proof.proof.leaf.size===pin.bytes);
  ck("actual bound role "+k,b.commit===I.actual.core.sha&&b.path===pin.path&&pinEquals(b,pin));
 }
 ck("binding all69 inputs",equal(Object.keys(binding.inputs),Object.keys(pins))&&Object.keys(binding.inputs).length===69);
 for(const [p,pin]of Object.entries(pins)){
  const b=binding.inputs[p],cr=Object.values(contract.roles).find(r=>r.path===prefix+"/"+p);
  ck("current input-role-binding "+p,b.commit===I.actual.core.sha&&b.path===prefix+"/"+p&&pinEquals(b,pin)&&cr&&pinEquals(cr,pin));
 }
 ck("current scope binding exact",binding.scope.commit===I.actual.core.sha&&binding.scope.path===prefix+"/scope.json"&&pinEquals(binding.scope,H(after("scope.json").content)));
 ck("current descriptor binding exact",binding.current_target_descriptor_sha256===contract.target_descriptor_sha256);
 ck("current cache binding exact",binding.cache.snapshot===I.actual.data.sha&&binding.cache.tree===I.actual.cache_path.leaf.sha&&binding.cache.addresses===496&&binding.cache.original_commits===111&&binding.cache.opaque_members===46&&binding.cache.new_ordinary_addresses===6);
 ck("selected source versions correctly qualified",binding.selected_source_versions_changed_from_baseline===true&&binding.original_audits_literal===true&&binding.all124_provider_rows_literal===true&&binding.task33_excluded===true);

 const expectedBindingPaths=["CONTROL_REVIEW_CONTRACT.json","READINESS.json","binding/ACTUAL_GIT_METADATA.json","binding/ACTUAL_SOURCE_BINDING.json","binding/BINDING_CHECKS.json"].sort();
 ck("binding changes only five metadata files",I.actual.binding_diff.length===5&&I.actual.binding_diff.every(d=>d.status==="MODIFY")&&equal(I.actual.binding_diff.map(d=>d.path.slice(prefix.length+1)).sort(),expectedBindingPaths));
 ck("future activation remains unapproved",binding.activation_ready===false&&contract.current_approval===false);
 const readiness=JSON.parse(read(sel.binding["READINESS.json"]).content);
 ck("readiness current source identity",readiness.source_commit===I.actual.core.sha&&readiness.source_identity_binding_pending===false);
 ck("retained historical provenance explicitly qualified",binding.retained_scope_provenance.current_source===I.actual.core.sha&&binding.retained_scope_provenance.current_authority.actual_cache_snapshot===I.actual.data.sha);
 for(const key of ["actual_data_snapshot","actual_data_binding","source_intake_final","current_source_genuine_finals"]){
  ck("historical scope field accurately retained "+key,equal(binding.retained_scope_provenance.historical_fields[key],scope[key]));
  ck("historical scope field is not executable selector "+key,!code.includes(key));
 }
 const metadata=read(sel.binding["binding/ACTUAL_GIT_METADATA.json"]);
 ck("full actual metadata file pin",pinEquals(H(metadata.content),binding.metadata_pin));
 const bad=checks.filter(c=>!c.ok),groups={};
 for(const c of checks){groups[c.group]??={passed:0,failed:0};groups[c.group][c.ok?"passed":"failed"]++;}
 return {schema:"p196-focused-current-control-checks-v1",status:bad.length?"FAIL":"PASS",passed:checks.length-bad.length,failed:bad.length,groups,checks,input_integrity:{unique_complete_bodies:Object.keys(I.bodies).length,immutable_references:Object.keys(I.references).length,failures:inputFailures},current_source:I.actual.core.sha,current_binding:I.actual.binding.sha,prior_full_control_replayed:false,prior_synthetic_suite_replayed:false,source_math_suite_replayed:false,native_executions:0,original_invocations:0};
}
function loadPrefix(contract){const p=contract.roles.controller.path;return p.slice(0,-"/prepare_next_history_gate.py".length);}
module.exports={run};
