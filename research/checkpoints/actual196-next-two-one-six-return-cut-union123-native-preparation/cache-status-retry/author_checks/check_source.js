const {H}=require('./hash_runtime.js');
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

const PLAN_MAP={"restore_original_members.py":{"file":"ADDITIONAL_ORIGINAL_IMPORTS.json","variable":"descriptor"},"restore_union91.py":{"file":"PROVIDER_UNION.json","variable":"union"},"restore_received_git3.py":{"file":"EXTRA_PROVIDER_RESTORATION_PLAN.json","variable":"plan"},"restore_existing_git4.py":{"file":"EXTRA_EXISTING_GIT4_PLAN.json","variable":"plan"},"restore_received_git6.py":{"file":"EXTRA_RECEIVED_GIT6_PLAN.json","variable":"plan"},"restore_received_history6.py":{"file":"EXTRA_RECEIVED_HISTORY6_PLAN.json","variable":"plan"},"restore_received_git1.py":{"file":"EXTRA_RECEIVED_GIT1_PLAN.json","variable":"plan"},"restore_existing_history3.py":{"file":"EXTRA_EXISTING_HISTORY3_PLAN.json","variable":"plan"},"restore_received_native8_three.py":{"file":"EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json","variable":"plan"},"restore_received_width_eleven.py":{"file":"EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json","variable":"plan"},"restore_received_small_fourth.py":{"file":"EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json","variable":"plan"},"restore_received_native119_three.py":{"file":"EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json","variable":"plan"},"restore_received_task16.py":{"file":"EXTRA_RECEIVED_TASK16_PLAN.json","variable":"plan"}};
const CONTROLLER_PLANS={"extra_plan":"EXTRA_PROVIDER_RESTORATION_PLAN.json","existing_plan":"EXTRA_EXISTING_GIT4_PLAN.json","received_plan":"EXTRA_RECEIVED_GIT6_PLAN.json","history6_plan":"EXTRA_RECEIVED_HISTORY6_PLAN.json","received174_plan":"EXTRA_RECEIVED_GIT1_PLAN.json","existing3_plan":"EXTRA_EXISTING_HISTORY3_PLAN.json","native8_plan":"EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json","w11_plan":"EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json","sf_plan":"EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json","n119_plan":"EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json","t16_plan":"EXTRA_RECEIVED_TASK16_PLAN.json"};
const CORE='72a5bd1a804d6eedb71deb38bef8d5dbe212c75e';
const BASE='research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/';
const J=x=>JSON.stringify(x,null,2)+'\n';
const eq=(a,b)=>canonical(a)===canonical(b);
function values(s,v,k){return [...s.matchAll(new RegExp(v.split(".").join("\\.")+'\\["'+k+'"\\]\\s*==\\s*"([^"]+)"',"g"))].map(m=>m[1]);}
function uniqueReplace(s,a,b){if(s.split(a).length!==2)throw Error("Nonunique text frame");return s.replace(a,b);}
function statusRows(v,p=[],out=[]){if(!v||typeof v!=="object")return out;for(const[k,x]of Object.entries(v)){if(k==="status"&&typeof x==="string")out.push({path:p.concat(k),actual:x});else if(x&&typeof x==="object")statusRows(x,p.concat(k),out);}return out;}
function buildLedger(f){
 const get=p=>f["current/"+p],json=p=>JSON.parse(get(p)),local=[],descriptors=[],flows=[],members=[],inventory=[];
 function localRow(adapter,v,k,p,boundary=false){const expected=values(get(adapter),v,k);if(!expected.length)return;const actual=json(p)[k];local.push({adapter,variable:v,field:k,metadata:p,expected_values:[...new Set(expected)],actual,boundary:boundary?"FUTURE_ROOT_FREEZE":"ACTUAL_BOUND_METADATA",matches_now:expected.every(x=>x===actual),prepared_boundary:boundary&&actual==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"});}
 for(const [a,p]of Object.entries(PLAN_MAP))for(const k of ["schema","status"])localRow(a,p.variable,k,p.file);
 for(const [v,p]of Object.entries(CONTROLLER_PLANS))for(const k of ["schema","status"])localRow("prepare_next_history_gate.py",v,k,p);
 for(const [a,v,p] of [["git_origin_cache.py","self.binding","ORIGIN_CACHE_BINDING.json"],["git_origin_cache.py","self.manifest","GIT_ORIGIN_CACHE_MANIFEST.json"],["restore_union91.py","binding","RECEIVING_BINDING.json"],["restore_union91.py","descriptor","RECEIVED_1912.json"],["prepare_next_history_gate.py","scope","scope.json"],["prepare_next_history_gate.py","project","PROJECT_CLOSURE.json"],["prepare_next_history_gate.py","bindings","ORIGINAL_GIT_BINDINGS.json"],["prepare_next_history_gate.py","schemas","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"],["source_review_contract.py","schemas","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]])for(const k of ["schema","status"])localRow(a,v,k,p,v==="scope"&&k==="status");
 const dOrigins=[];
 for(const[a,p]of Object.entries(PLAN_MAP)){const plan=json(p.file);if(plan.descriptor_origin)dOrigins.push({a,o:plan.descriptor_origin});for(const g of plan.groups||[])dOrigins.push({a,o:g.descriptor_origin});}
 if(!dOrigins.some(x=>x.a==="restore_union91.py")){const key=Object.keys(f).find(k=>k.startsWith("descriptors/ab9d6a"));if(key){const parts=key.split("/");dOrigins.push({a:"restore_union91.py",o:{commit:parts[1],path:parts.slice(2).join("/")}});}}
 for(const {a,o}of dOrigins){const key="descriptors/"+o.commit+"/"+o.path,raw=f[key],d=JSON.parse(raw);for(const k of ["schema","status"]){const expected=values(get(a),"descriptor",k);descriptors.push({adapter:a,reference:key,field:k,expected_values:[...new Set(expected)],actual:d[k],matches_now:expected.length>0&&expected.every(x=>x===d[k]),pin:H(raw)});}}
 const controller=get("prepare_next_history_gate.py");
 for(const[a,p]of Object.entries(PLAN_MAP)){const code=get(a),plan=json(p.file),produced=[...code.matchAll(/"status"\s*:\s*"(VERIFIED_[^"]+_DATA_ONLY)"/g)].map(m=>m[1]);if(!produced.length)continue;const base=Number(/base_result\["provider_count"\]\s*==\s*(\d+)/.exec(code)?.[1]);flows.push({adapter:a,produced:produced[0],controller_consumes:controller.includes('["status"]=="'+produced[0]+'"'),base_status:values(code,"base_result","status"),base_count:base,plan_base_count:plan.provider_count_before,base_count_matches:base===plan.provider_count_before});}
 for(const [key,raw] of Object.entries(f)){if(!key.startsWith("current/")||!key.endsWith(".json"))continue;const p=key.slice(8);if(!(p.endsWith("/CASE.json")||p==="RECEIVED174_ORIGINAL_CASE.json"||p==="EXTRA_PROVIDER_RESTORATION_PLAN.json"||p==="EXTRA_EXISTING_GIT4_PLAN.json"||p==="EXTRA_EXISTING_HISTORY3_PLAN.json"||p==="NATIVE_1912_EXPECTED.json"||p==="CARRIER85_NATIVE_ACCEPTANCES.json"))continue;const obj=JSON.parse(raw);if(p.endsWith("/CASE.json")||p==="RECEIVED174_ORIGINAL_CASE.json")members.push({metadata:p,path:["schema"],actual:obj.schema,expected:"p196-original-group-receiving-case-v1",matches_now:obj.schema==="p196-original-group-receiving-case-v1"});
  for(const r of statusRows(obj)){let expected=null;const path=r.path.join("/");
   if(/(?:accepted_record|original_accepted_records\/\d+)\/status$/.test(path))expected="STANDALONE_ACCEPTED_MODULE";
   else if(/(?:stage_receipts|saved_stage_records)\/\d+\/status$/.test(path))expected="PASS";
   else if(/(?:^|\/)dependency_context\/status$/.test(path))expected="RESTORED_ORIGINAL_ACCEPTED_CONTEXT";
   else if(/^records\/\d+\/record\/status$/.test(path)||path==="prefix/canonical_report/saved_projection/status")expected="passed";
   else if(["physical/summary/status","physical/original_intake/acceptance/status","physical/original_run/status"].includes(path))expected="PASSED_TARGET_ONLY";
   else if(/^physical\/(?:summary|original_intake\/acceptance)\/targets\/\d+\/status$/.test(path))expected="PASSED";
   if(expected)members.push({metadata:p,...r,expected,matches_now:r.actual===expected});
  }
 }
 const py=Object.keys(f).filter(k=>k.startsWith("current/")&&k.endsWith(".py")).sort();
 for(const key of py){const adapter=key.slice(8);get(adapter).split("\n").forEach((text,i)=>{if(!/\["(?:schema|status)"\]|\.get\("(?:schema|status)"/.test(text))return;let boundary="PRESERVED_ORIGINAL_MEMBER_OR_RUNTIME_OUTPUT";
  if(adapter==="original_provider.py")boundary="UNINVOKED_ORIGINAL_PROVIDER_NATIVE_ENTRY";
  else if(adapter==="git_origin_cache.py")boundary="ACTUAL_BOUND_CACHE_METADATA";
  else if(adapter==="source_review_contract.py")boundary="ACTUAL_SELECTED_GENUINE_OR_UNSELECTED_CUSTOM_BRANCH";
  else if(/scope\["status"\]/.test(text))boundary="FUTURE_ROOT_FREEZE";
  else if(/review\["(?:schema|status)"\]/.test(text))boundary="FUTURE_DISTINCT_CURRENT_CONTROLS";
  else if(/(?:base_result|restoration|_result|self\.bound|retained94)\["status"\]/.test(text))boundary="RESTORATION_PRODUCER_CONSUMER";
  else if(/(?:plan|scope|project|bindings|schemas|union)\["(?:schema|status)"\]/.test(text))boundary="ACTUAL_LOCAL_METADATA";
  else if(/descriptor\["(?:schema|status)"\]/.test(text))boundary="ACTUAL_FULL_DESCRIPTOR_OR_LOCAL_DESCRIPTOR";
  inventory.push({adapter,line:i+1,text,boundary});
 });}
 return {schema:"p196-native123-complete-schema-status-guard-ledger-v1",source_commit:CORE,python_files:py.length,local,descriptors,flows,members,inventory,
 qualification:"All current ordinary plan, cache and receiving-descriptor schema/status values are checked against the exact source assertions. Prepared scope and absent current controls are explicit future Root activation gates. Full CASE and saved plan acceptance/stage metadata are checked without invoking restoration. Archive-contained and opaque member checks remain inherited, pinned, unchanged runtime obligations; no payload, original, parser, Python or native process is run. Unselected custom source-review branches and the uninvolved original-provider native entry are not promoted to current evidence."};
}
function checkCacheRetry(f){
 const checks=[];function ok(id,value,detail){checks.push({id,pass:!!value,...(detail?{detail}:{})});}
 const get=p=>f["current/"+p],j=p=>JSON.parse(get(p)),delta=j("cache-status-retry/REPAIR_DELTA.json"),bound=JSON.parse(f["bound/cache-status-retry/binding/ACTUAL_SOURCE_BINDING.json"]),contract=JSON.parse(f["bound/CONTROL_REVIEW_CONTRACT.json"]),ready=JSON.parse(f["bound/READINESS.json"]);
 ok("actual reviewed source",bound.source_commit===CORE&&contract.reviewed_commit===CORE&&ready.source_core===CORE);
 ok("sole approved inactive parent",bound.source_metadata.parents.length===1&&bound.source_metadata.parents[0].sha==="a77aff52022dfb4ca1e32522c97b303bcedcea60");
 ok("unarmed controls pending",bound.activation_allowed===false&&bound.controls_pending===true&&ready.activation_allowed===false&&contract.source_identity_binding_pending===false);
 ok("exact eight modification pairs",delta.pairs.length===8);
 for(const p of delta.pairs){const a=get(p.file),b=f["parent/"+p.file];ok("before pin "+p.file,eq(H(b),p.before_pin));ok("after pin "+p.file,eq(H(a),p.after_pin));let forward=b,inverse=a;
  if(p.kind==="unique-text-frames"){for(const fr of p.frames)forward=uniqueReplace(forward,fr.before,fr.after);for(const fr of [...p.frames].reverse())inverse=uniqueReplace(inverse,fr.after,fr.before);}
  else{forward=J(applyFrames(JSON.parse(b),p.frames));inverse=J(applyFrames(JSON.parse(a),p.frames,true));}
  ok("whole forward "+p.file,forward===a);ok("whole inverse "+p.file,inverse===b);
 }
 const controller=get("prepare_next_history_gate.py"),old=f["parent/prepare_next_history_gate.py"],reader=get("git_origin_cache.py"),oldreader=f["parent/git_origin_cache.py"];
 const cb=receiverBlocks(controller),ob=receiverBlocks(old),cm=methods(controller),om=methods(old);
 ok("all twenty-eight block names",eq(Object.keys(cb),Object.keys(ob))&&Object.keys(cb).length===28);
 for(const k of Object.keys(cb))ok("literal controller block "+k,cb[k]===ob[k]);
 ok("all seven native methods",Object.keys(cm).length===7&&eq(Object.keys(cm),Object.keys(om)));
 for(const k of Object.keys(cm))ok("literal NativeGate method "+k,cm[k]===om[k]);
 ok("strict 5290-byte native stage",eq(H(cm.stage),delta.native_stage)&&H(cm.stage).bytes===5290);
 ok("unique reader literal fix",reader===uniqueReplace(oldreader,'"ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING"','"ACTUAL_DATA_SNAPSHOT_BOUND"'));
 const cachebinding=j("ORIGIN_CACHE_BINDING.json"),oldExpected=values(oldreader,"self.binding","status"),newExpected=values(reader,"self.binding","status");
 ok("measured previous mismatch reproduced without old log",oldExpected.length===1&&oldExpected[0]!==cachebinding.status);
 ok("current exact status matches actual body",newExpected.length===1&&newExpected[0]===cachebinding.status);
 ok("status allowlist not broadened",newExpected[0]==="ACTUAL_DATA_SNAPSHOT_BOUND"&&!reader.includes("ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING"));
 const pins=pyJSON(pyAssignment(controller,"INPUT_PINS").raw),oldpins=pyJSON(pyAssignment(old,"INPUT_PINS").raw);
 ok("exact sixty-five input names",Object.keys(pins).length===65&&eq(Object.keys(pins).sort(),Object.keys(oldpins).sort()));
 for(const[k,p]of Object.entries(pins)){ok("current input pin "+k,eq(H(get(k)),p));if(k!=="git_origin_cache.py")ok("literal old input pin "+k,eq(p,oldpins[k]));}
 ok("only reader pin changes",Object.keys(pins).filter(k=>!eq(pins[k],oldpins[k])).join()==="git_origin_cache.py");
 ok("current sixty-eight roles",Object.keys(contract.roles).length===68&&eq(contract.roles,bound.roles));
 const leaves=JSON.parse(f["bound/cache-status-retry/binding/ACTUAL_GIT_LEAVES.json"]).roles;
 for(const[k,p]of Object.entries(contract.roles)){const rel=p.path.slice(BASE.length);ok("actual role body "+k,p.path.startsWith(BASE)&&eq(H(get(rel)),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));const proof=Array.isArray(leaves)?leaves.find(x=>x.o.key===k):leaves[k];ok("actual role leaf "+k,proof&&proof.leaf.type==="blob"&&proof.leaf.mode==="100644"&&proof.leaf.sha===p.git_blob&&proof.leaf.size===p.bytes&&proof.chain[0].parent_tree_sha===bound.source_tree);}
 const scope=j("scope.json"),scopepair=delta.pairs.find(x=>x.file==="scope.json");
 ok("only five scope fields unfrozen",eq(scopepair.frames.map(x=>x.path.join(".")).sort(),["status","source_commit","activation_base","root_control_review","independent_control_review"].sort()));
 ok("scope inactive",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ok("original frozen parent disclosed",JSON.parse(f["parent/scope.json"]).status==="FROZEN");
 const manifest=j("GIT_ORIGIN_CACHE_MANIFEST.json"),union=j("PROVIDER_UNION123.json");
 ok("cache fixed 467/97/45",manifest.entries.length===467&&Object.keys(manifest.original_api_commits).length===97&&manifest.entries.filter(x=>x.content_kind!=="utf8").length===45);
 ok("unchanged actual cache subtree",bound.actual_origin_cache_tree.entry.sha==="fbad48e071e32969ebf59323f44c1a129c825a81");
 ok("retained 123 source/object pairs",union.provider_count===123&&union.providers.length===123&&union.source_object_files===246&&eq(union.order,union.providers.map(x=>x.module)));
 const targets=j("RUNTIME_TARGETS.json"),inventory=j("FULL_TYPE_INVENTORY.json"),allow=j("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 ok("fixed two targets five endpoints",targets.length===2&&targets.reduce((n,t)=>n+t.endpoints.length,0)===5&&inventory.new_endpoint_count===5);
 ok("six stages with existing strict pipeline",delta.fixed_counts.stages===6&&delta.fixed_counts.retained===123&&delta.fixed_counts.prospective===125);
 ok("accepted Task16 import only",union.providers.some(x=>x.module.endsWith(".OneSixHighThirdIncomingBound"))&&targets.every(t=>!t.module.endsWith(".OneSixHighThirdIncomingBound")));
 ok("exact standard schema allowlist",eq(allow.allowed,["p196-independent-source-api-review-v1"]));
 for(const t of targets){const short=t.module.split(".").at(-1),source=get(t.source_path.slice(BASE.length)),audit=get(t.audit_path.slice(BASE.length)),api=extractNative119(source,audit,t.module),r=j("source-reviews/"+short+"/COMBINED_REVIEW.json"),i=inventory.modules.find(x=>x.module===t.module);
  ok("complete source pin "+short,eq(H(source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
  ok("complete audit pin "+short,eq(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  ok("current source review status "+short,r.schema===allow.per_module[t.module]&&r.schema===t.source_review_schema&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0);
  ok("reviewed source authority "+short,r.reviewed_commit===t.review_snapshot_commit&&r.source_origin_commit===t.source_origin_commit&&r.audit_origin_commit===t.audit_origin_commit);
  ok("numeric imported count "+short,typeof r.explicit_imported_types==="number"&&r.explicit_imported_types===t.endpoints.length);
  ok("selected complete endpoints "+short,eq(api.public_names,t.endpoints));
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ok("complete API "+short+" "+k,eq(api[k],i[k])&&eq(api[k],r[k]));
  for(const ep of api.public_names)ok("explicit imported caller "+ep,api.calls[ep].endpoint===ep&&eq(api.calls[ep].args,api.argument_order[ep]));
 }
 const ledger=buildLedger(f);
 ok("all eighteen Python inputs inventoried",ledger.python_files===18);
 ok("full local schema/status coverage",ledger.local.length===59);
 for(const r of ledger.local)ok("local guard "+r.adapter+" "+r.variable+"."+r.field,r.matches_now||r.prepared_boundary);
 ok("all thirteen full descriptors",ledger.descriptors.length===26&&new Set(ledger.descriptors.map(r=>r.reference)).size===13);
 for(const r of ledger.descriptors)ok("descriptor guard "+r.adapter+" "+r.reference+" "+r.field,r.matches_now);
 ok("all eleven append status transitions",ledger.flows.length===11);
 for(const r of ledger.flows)ok("restoration status "+r.adapter,r.controller_consumes&&r.base_count_matches&&eq(r.base_status,["VERIFIED"]));
 for(const r of ledger.members)ok("ordinary original-metadata status "+r.metadata+" "+r.path.join("/"),r.matches_now);
 ok("complete lexical status/schema inventory",ledger.inventory.length===163);
 ok("future freeze boundary explicit",ledger.inventory.some(x=>x.boundary==="FUTURE_ROOT_FREEZE")&&ledger.local.some(x=>x.prepared_boundary));
 ok("future controls boundary explicit",ledger.inventory.filter(x=>x.boundary==="FUTURE_DISTINCT_CURRENT_CONTROLS").length===2);
 ok("historical original-provider native entry uninvoked",ledger.inventory.some(x=>x.boundary==="UNINVOKED_ORIGINAL_PROVIDER_NATIVE_ENTRY")&&!cb.prepare.includes("original_provider.run"));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-native123-cache-status-author-checks-v1",source_commit:CORE,status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,guard_ledger_pin:H(J(ledger)),qualification:"Source/control author checks only. No original transcript, native process, Python execution, proof replay, opaque body or ref action."};
}
module.exports={checkCacheRetry,buildLedger};
