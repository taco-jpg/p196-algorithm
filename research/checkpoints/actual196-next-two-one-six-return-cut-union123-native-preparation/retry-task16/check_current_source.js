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

function checkSourceSelection(files){
 const targets=JSON.parse(files["RUNTIME_TARGETS.json"]).targets,schemas=JSON.parse(files["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]),inventory=JSON.parse(files["FULL_TYPE_INVENTORY.json"]),checks=[];
 const eq=(a,b)=>canonical(a)===canonical(b),test=(id,passed)=>checks.push({id,passed:!!passed});
 for(let i=0;i<targets.length;i++){
  const t=targets[i],short=t.module.split(".").at(-1),s=files["sources/"+short+".lean.txt"],a=files["sources/ImportedAudit"+(i+1)+".lean.txt"],r=JSON.parse(files[t.original_source_review.local_file]),api=extractNative119(s,a,t.module),row=Array.isArray(inventory.modules)?inventory.modules.find(x=>x.module===t.module):inventory.modules[t.module];
  test("Source whole identity "+short,eq(H(s),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
  test("Audit whole identity "+short,eq(H(a),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  test("Genuine whole identity "+short,eq(H(files[t.original_source_review.local_file]),{bytes:t.original_source_review.bytes,sha256:t.original_source_review.sha256,git_blob:t.original_source_review.git_blob}));
  test("Exact standard source status "+short,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false);
  test("Exact reviewed snapshot "+short,r.reviewed_commit===t.review_snapshot_commit&&schemas.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit);
  for(const role of ["source","audit"])test("Exact "+role+" origin aliases "+short,r[role].commit===t[role+"_origin_commit"]&&r[role+"_origin_commit"]===t[role+"_origin_commit"]&&r[role].path===t[role+"_origin_path"]);
  for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])test("Complete "+field+" "+short,eq(api[field],r[field])&&eq(api[field],row[field]));
  test("Exact endpoint/example set "+short,eq(api.public_names,t.endpoints)&&api.example_count===t.endpoints.length);
  test("Numeric imported count "+short,typeof r.explicit_imported_types==="number"&&r.explicit_imported_types===t.endpoints.length);
  test("Source axiom-print endpoint set "+short,eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
  test("Audit axiom-print endpoint set "+short,eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
  for(const ep of t.endpoints)test("Full explicit caller "+ep,api.calls[ep].endpoint===ep&&eq(api.calls[ep].args,t.argument_order[ep]));
 }
 return {schema:"p196-next-three-union122-source-selection-checks-v1",source_math_review_replayed:false,native_processes:0,original_requests:0,opaque_body_reads:0,ref_mutations:0,checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks};
}

function checkRetry16(input){
 const b=input.baseline,c=input.current,m=input.metadata,checks=[],eq=(x,y)=>canonical(x)===canonical(y),test=(id,p)=>checks.push({id,passed:!!p}),parse=(f,n)=>JSON.parse(f[n]);
 const selection=checkSourceSelection(c);checks.push(...selection.checks);
 const delta=parse(c,"CONTROL_DELTA.json"),scope=parse(c,"scope.json"),targets=parse(c,"RUNTIME_TARGETS.json").targets,oldTargets=parse(b,"RUNTIME_TARGETS.json").targets,contract=parse(c,"CONTROL_REVIEW_CONTRACT.json"),reader=c["git_origin_cache.py"],controller=c["prepare_next_history_gate.py"];
 const cb=receiverBlocks(b["prepare_next_history_gate.py"]),ca=receiverBlocks(controller),mb=methods(b["prepare_next_history_gate.py"]),ma=methods(controller);
 test("Fixed3/7/9/122/125 scope",scope.new_module_count===3&&scope.new_endpoint_count===7&&scope.new_native_stages===9&&scope.old_module_count===122&&parse(c,"PROJECT_CLOSURE.json").project_order.length===125);
 test("Unarmed source and current contract",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&contract.reviewed_commit===null&&contract.source_identity_binding_pending===true);
 test("Target descriptor covers exact current scope",eq(scope.targets,targets)&&H(canonical(targets)).sha256===contract.target_descriptor_sha256&&controller.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'));
 test("Task16 source and corrected genuine only",targets[0].source_origin_commit==="31142d47cb053264f0baf435107dcfe16ec932f3"&&targets[0].audit_origin_commit==="c5de7bedfc04f42525c383222aef38fa60c7c1ad"&&targets[0].original_source_review.commit==="2c3e9b5241fd875de0f0cbeb634ddc25ef1b3866");
 test("Other two target descriptors literal",eq(targets.slice(1),oldTargets.slice(1)));
 for(const path of ["FULL_TYPE_INVENTORY.json","PROJECT_CLOSURE.json","PROVIDER_UNION122.json","source_review_contract.py","research-serotine95-next-history.yml.txt"])test("Literal inherited contract "+path,c[path]===b[path]);
 for(let i=0;i<targets.length;i++){const short=targets[i].module.split(".").at(-1);test("Original audit literal "+short,c["sources/ImportedAudit"+(i+1)+".lean.txt"]===b["sources/ImportedAudit"+(i+1)+".lean.txt"]);if(i){test("Other source literal "+short,c["sources/"+short+".lean.txt"]===b["sources/"+short+".lean.txt"]);test("Other genuine literal "+short,c[targets[i].original_source_review.local_file]===b[targets[i].original_source_review.local_file]);}}
 test("Exact28 controller blocks",Object.keys(cb).length===28&&eq(Object.keys(cb),Object.keys(ca)));for(const name of Object.keys(cb))test("Literal controller callable "+name,cb[name]===ca[name]);
 test("Exact seven NativeGate methods",Object.keys(mb).length===7&&eq(Object.keys(mb),Object.keys(ma)));for(const name of Object.keys(mb))test("Literal native method "+name,mb[name]===ma[name]);
 test("Exact5290 native stage",H(ma.stage).bytes===5290&&H(ma.stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 const rb=receiverBlocks(b["git_origin_cache.py"]),ra=receiverBlocks(reader);for(const name of Object.keys(rb))test("Literal cache-reader callable "+name,rb[name]===ra[name]);
 test("Only reader cardinality changes",reader===b["git_origin_cache.py"].replace("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 450, 89, 44","ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 452, 91, 44"));
 const inputPins=s=>JSON.parse(s.slice(s.indexOf("INPUT_PINS=")+11,s.indexOf("\nCONTROL_PATHS="))),beforePins=inputPins(b["prepare_next_history_gate.py"]),afterPins=inputPins(controller),changedPins=Object.keys(afterPins).filter(k=>!eq(beforePins[k],afterPins[k]));
 test("Exact61 current pins and four changes",Object.keys(afterPins).length===61&&eq(Object.keys(beforePins),Object.keys(afterPins))&&eq(changedPins,["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]));
 for(const name of Object.keys(afterPins)){if(c[name])test("Current whole input pin "+name,eq(H(c[name]),afterPins[name]));else test("Literal inherited input pin "+name,eq(afterPins[name],beforePins[name]));}
 test("Exact64 current role shape",Object.keys(contract.roles).length===64&&eq(Object.keys(contract.roles),Object.keys(parse(b,"CONTROL_REVIEW_CONTRACT.json").roles)));
 const prefix=delta.current_prefix;for(const[role,row]of Object.entries(contract.roles)){const path=row.path.slice(prefix.length+1),p={bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob};if(c[path])test("Current role whole pin "+role,eq(H(c[path]),p));else test("Literal inherited role pin "+role,eq(row,parse(b,"CONTROL_REVIEW_CONTRACT.json").roles[role]));}
 for(const pair of delta.file_pairs){const before=b[pair.path],after=c[pair.path];test("Complete delta before pin "+pair.path,eq(H(before),{bytes:pair.before.bytes,sha256:pair.before.sha256,git_blob:pair.before.git_blob}));test("Complete delta after pin "+pair.path,eq(H(after),pair.after_pin));let f,r;if(pair.kind==="json"){f=JSON.stringify(restoreOrders(applyFrames(JSON.parse(before),pair.frames),pair.key_orders),null,2)+"\n";r=JSON.stringify(restoreOrders(applyFrames(JSON.parse(after),pair.frames,true),pair.key_orders,true),null,2)+"\n";}else{f=before;r=after;for(const x of pair.frames){test("Unique forward text frame "+pair.path+"/"+x.id,f.split(x.before).length-1===x.count);f=f.split(x.before).join(x.after);}for(const x of [...pair.frames].reverse()){test("Unique inverse text frame "+pair.path+"/"+x.id,r.split(x.after).length-1===x.count);r=r.split(x.after).join(x.before);}}test("Whole delta forward "+pair.path,f===after);test("Whole delta inverse "+pair.path,r===before);}
 const oldCache=parse(b,"GIT_ORIGIN_CACHE_MANIFEST.json"),cache=parse(c,"GIT_ORIGIN_CACHE_MANIFEST.json"),cacheDelta=delta.cache_manifest_delta;
 test("Exact452/91/44 cache",cache.entries.length===452&&Object.keys(cache.original_api_commits).length===91&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===44);
 for(let i=0;i<450;i++)test("Literal old cache mapping "+i,eq(cache.entries[i],oldCache.entries[i]));
 for(const[k,v]of Object.entries(oldCache.original_api_commits))test("Literal old original metadata "+k,eq(cache.original_api_commits[k],v));
 test("Exactly two ordinary current origins",eq(cache.entries.slice(450).map(e=>e.original_commit),["31142d47cb053264f0baf435107dcfe16ec932f3","2c3e9b5241fd875de0f0cbeb634ddc25ef1b3866"])&&cache.entries.slice(450).every(e=>e.content_kind==="utf8"));
 for(let i=450;i<452;i++){const e=cache.entries[i],body=i===450?c["sources/OneSixHighThirdIncomingBound.lean.txt"]:c[targets[0].original_source_review.local_file],p=H(body);test("Added ordinary complete body "+i,e.expected.bytes===p.bytes&&e.expected.sha256===p.sha256&&e.expected.git_blob_sha1===p.git_blob);test("Added ordinary actual leaf "+i,e.original_leaf.sha===p.git_blob&&e.original_leaf.size===p.bytes&&e.original_path_chain.at(-1).sha===p.git_blob&&e.original_root_tree===cache.original_api_commits[e.original_commit].tree.sha);}
 const strip=x=>Object.fromEntries(Object.entries(x).filter(([k])=>!["entries","original_api_commits"].includes(k))),restored=restoreOrders(applyFrames(strip(oldCache),cacheDelta.metadata_frames),cacheDelta.metadata_key_orders);const rebuilt={...restored};const positions=Object.keys(cache);rebuilt.entries=oldCache.entries.concat(cacheDelta.appended_entries);rebuilt.original_api_commits={...oldCache.original_api_commits,...cacheDelta.appended_original_api_records};const ordered=Object.fromEntries(positions.map(k=>[k,rebuilt[k]]));test("Complete current cache reconstruction",JSON.stringify(ordered,null,2)+"\n"===c["GIT_ORIGIN_CACHE_MANIFEST.json"]);
 const reverse=restoreOrders(applyFrames(strip(cache),cacheDelta.metadata_frames,true),cacheDelta.metadata_key_orders,true);reverse.entries=cache.entries.slice(0,450);reverse.original_api_commits=Object.fromEntries(Object.keys(oldCache.original_api_commits).map(k=>[k,cache.original_api_commits[k]]));test("Complete old cache inverse",JSON.stringify(Object.fromEntries(Object.keys(oldCache).map(k=>[k,reverse[k]])),null,2)+"\n"===b["GIT_ORIGIN_CACHE_MANIFEST.json"]);
 const cacheBinding=parse(c,"ORIGIN_CACHE_BINDING.json");test("Actual DATA/cache binding",cacheBinding.snapshot_commit==="2388eb80c7b24e49d7ac070480df084971ec6a48"&&cacheBinding.snapshot_tree==="8848d67d89e299f8931d0c6ae5b6ef2224d8c6db"&&cacheBinding.snapshot_cache_tree==="a8e7fa592d3ff887299000f59672b57e5aec1012"&&cacheBinding.address_count===452&&cacheBinding.original_api_commit_count===91&&cacheBinding.opaque_member_count===44);
 test("Actual complete cache manifest pin",eq(H(c["GIT_ORIGIN_CACHE_MANIFEST.json"]),{bytes:cacheBinding.manifest_origin.bytes,sha256:cacheBinding.manifest_origin.sha256,git_blob:cacheBinding.manifest_origin.git_blob}));
 const norm=parse(c,"retry-task16/PARENT_NORMALIZATION.json"),parentScope=JSON.parse(m.parent_scope);test("Exact actual parent scope pin",eq(H(m.parent_scope),{bytes:norm.actual_scope.bytes,sha256:norm.actual_scope.sha256,git_blob:norm.actual_scope.git_blob}));test("Exactly five normalization fields",eq(norm.fields.map(f=>f.key),["status","source_commit","activation_base","root_control_review","independent_control_review"]));for(const f of norm.fields){test("Actual normalization before "+f.key,eq(parentScope[f.key],f.before));parentScope[f.key]=f.after;}test("Exact prepared scope after normalization",JSON.stringify(parentScope,null,2)+"\n"===b["scope.json"]);
 for(const line of ['FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]',"CAP=8*1024**3","BUDGET=1200",'FREEZE_FIELDS={"status","source_commit","activation_base","root_control_review","independent_control_review"}'])test("Strict unchanged control "+line,controller.includes(line)&&b["prepare_next_history_gate.py"].includes(line));
 test("No receiving or accepted proof request",scope.receiver_original_requests_in_this_gate===0&&scope.old_builds===0&&scope.old_replays===0&&parse(c,"SOURCE_INTAKE_STATE.json").receiving_required===false);
 const fail=checks.filter(x=>!x.passed);return{schema:"p196-next-three-task16-binary-retry-author-checks-v1",status:fail.length?"FAIL":"SOURCE_PREPARED_CURRENT_CONTROLS_PENDING",checks_passed:checks.length-fail.length,checks_failed:fail.length,checks,failures:fail,source_math_review_replayed:false,original_endpoint_requests:0,original_parser_invocations:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0,original196_status:"UNDECIDED"};
}

module.exports={checkRetry16};
