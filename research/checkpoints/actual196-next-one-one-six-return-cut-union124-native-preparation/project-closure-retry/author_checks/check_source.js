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
const CORE='100db472c581e41edc1a23532cfb64fbcde7970c';
const BASE='research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/';
const J=x=>JSON.stringify(x,null,2)+'\n';
const eq=(a,b)=>a===undefined||b===undefined?a===b:canonical(a)===canonical(b);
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

function readConstant(source,name,memo={}){
 if(Object.hasOwn(memo,name))return memo[name];
 let raw=pyAssignment(source,name).raw;
 if(/^[A-Z][A-Z0-9_]*(?:\s*\+\s*[A-Z][A-Z0-9_]*)*$/.test(raw)){
  const parts=raw.split(/\s*\+\s*/).map(n=>readConstant(source,n,memo));
  return memo[name]=parts.length===1?parts[0]:parts.reduce((a,b)=>a.concat(b),[]);
 }
 if(raw[0]==="("&&raw.at(-1)===")")raw="["+raw.slice(1,-1)+"]";
 raw=raw.replace(/,\s*]/g,"]");
 return memo[name]=pyJSON(raw);
}
function pair(v){return {bytes:v.bytes,sha256:v.sha256};}
function completePin(v){return {bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob};}
function pythonPretty(v){return JSON.stringify(stable(v),null,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";}
function checkProjectRetry(f){
 const checks=[],interfaces=[],sections=[],hashes={},jc={};
 function ok(id,v,detail){checks.push({id,pass:!!v,...(detail===undefined?{}:{detail})});}
 const get=n=>{if(typeof f["current/"+n]!=="string")throw Error("Missing current input "+n);return f["current/"+n];};
 const json=n=>jc[n]??=(JSON.parse(get(n)));
 const pin=n=>hashes[n]??=(H(get(n)));
 function section(name,fn){const begin=checks.length;fn();sections.push({name,first_check:begin,count:checks.length-begin});}
 function edge(id,left,right,relation){ok(id,eq(left,right));interfaces.push({id,relation,pass:eq(left,right)});}
 const controller=get("prepare_next_history_gate.py"),old=f["parent/prepare_next_history_gate.py"],K={};
 const con=n=>readConstant(controller,n,K),scope=json("scope.json"),project=json("PROJECT_CLOSURE.json"),union=json("PROVIDER_UNION123.json"),unionBy=Object.fromEntries(union.providers.map(x=>[x.module,x]));
 const delta=json("project-closure-retry/REPAIR_DELTA.json"),binding=JSON.parse(f["bound/project-closure-retry/binding/ACTUAL_SOURCE_BINDING.json"]),contract=JSON.parse(f["bound/CONTROL_REVIEW_CONTRACT.json"]),ready=JSON.parse(f["bound/READINESS.json"]);
 section("actual_source_and_exact_reversible_delta",()=>{
  ok("actual current source identity",binding.source_commit===CORE&&contract.reviewed_commit===CORE&&ready.source_core===CORE);
  ok("sole retired parent",binding.source_parent==="9c98dde751f3904d263b633eb41632f4b0bb80cc"&&binding.source_metadata.parents.length===1&&binding.source_metadata.parents[0].sha===binding.source_parent);
  ok("source remains inactive",binding.activation_allowed===false&&binding.controls_pending===true&&ready.activation_allowed===false&&contract.current_approval===false);
  ok("identity binding complete",contract.source_identity_binding_pending===false&&ready.current_source_identity_bound===true);
  ok("eight exact parent pairs",delta.pairs.length===8);
  for(const p of delta.pairs){
   const a=get(p.file),b=f["parent/"+p.file];
   ok("parent pin "+p.file,eq(H(b),p.before_pin));ok("current pin "+p.file,eq(pin(p.file),p.after_pin));
   let forward=b,inverse=a;
   if(p.kind==="unique-text-frames"){for(const x of p.frames)forward=uniqueReplace(forward,x.before,x.after);for(const x of [...p.frames].reverse())inverse=uniqueReplace(inverse,x.after,x.before);}
   else{forward=J(applyFrames(JSON.parse(b),p.frames));inverse=J(applyFrames(JSON.parse(a),p.frames,true));}
   ok("whole forward "+p.file,forward===a);ok("whole inverse "+p.file,inverse===b);
  }
  const cb=receiverBlocks(controller),ob=receiverBlocks(old),cm=methods(controller),om=methods(old);
  ok("28 callable names",eq(Object.keys(cb),Object.keys(ob))&&Object.keys(cb).length===28);
  for(const n of Object.keys(cb))ok("literal callable "+n,cb[n]===ob[n]);
  ok("seven native methods",Object.keys(cm).length===7&&eq(Object.keys(cm),Object.keys(om)));
  for(const n of Object.keys(cm))ok("literal method "+n,cm[n]===om[n]);
  ok("strict native stage5290",H(cm.stage).bytes===5290&&eq(H(cm.stage),binding.native_stage));
  const before=readConstant(old,"INPUT_PINS"),after=con("INPUT_PINS");
  ok("65 current pins",Object.keys(after).length===65);
  ok("only project pin changes",eq(Object.keys(after).filter(n=>!eq(after[n],before[n])),["PROJECT_CLOSURE.json"]));
  for(const[n,p]of Object.entries(after))ok("current input "+n,eq(pin(n),p));
  ok("68 current roles",Object.keys(contract.roles).length===68&&eq(contract.roles,binding.roles));
  const leaves=JSON.parse(f["bound/project-closure-retry/binding/ACTUAL_GIT_LEAVES.json"]);
  const actual=Object.fromEntries(leaves.leaves.map(x=>[x.path,x]));
  for(const[role,p]of Object.entries(contract.roles)){
   const n=p.path.slice(BASE.length),v=actual[p.path];
   ok("whole role "+role,eq(pin(n),completePin(p)));
   ok("actual role leaf "+role,v&&v.mode==="100644"&&v.type==="blob"&&v.bytes===p.bytes&&v.git_blob===p.git_blob);
  }
  for(const v of leaves.leaves){
   ok("complete actual path "+v.path,v.hops.map(x=>x.entry.path).join("/")===v.path&&v.hops[0].tree===binding.source_tree&&v.hops.at(-1).entry.sha===v.git_blob&&v.hops.at(-1).entry.size===v.bytes&&v.hops.every((x,i)=>i===0||v.hops[i-1].entry.sha===x.tree));
  }
  ok("literal cache subtree",leaves.origin_cache_tree.git_blob==="fbad48e071e32969ebf59323f44c1a129c825a81");
  const pp=JSON.parse(f["parent/PROJECT_CLOSURE.json"]);
  const projection=union.providers.map(x=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,x[k]])));
  ok("old measured mismatch only Task16",eq(pp.old_modules.map((x,i)=>eq(x,projection[i])?null:i).filter(x=>x!==null),[122]));
  ok("project seven exact scalar frames",delta.pairs.find(x=>x.file==="PROJECT_CLOSURE.json").frames.length===7);
  ok("project original122 literal",eq(pp.old_modules.slice(0,122),project.old_modules.slice(0,122)));
  ok("unchanged provider source/object authority",get("PROVIDER_UNION123.json")===f["parent/PROVIDER_UNION123.json"]);
  const frozen=JSON.parse(f["parent/scope.json"]),fields=["status","source_commit","activation_base","root_control_review","independent_control_review"];
  ok("only five scope reset fields",eq(diffJson(frozen,scope).map(x=>x.path.join(".")),fields));
  ok("current scope unarmed",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&fields.slice(1).every(k=>scope[k]===null));
 });
 section("load_scope_complete_data_contract",()=>{
  ok("scope schema",scope.schema==="p196-next-two-union123-fixed-scope-v1");
  edge("scope selected modules",scope.targets.map(x=>x.module),con("EXPECTED_MODULES"),"scope.targets -> controller.EXPECTED_MODULES");
  edge("scope selected endpoints",scope.targets.flatMap(x=>x.endpoints),con("EXPECTED_ENDPOINTS"),"scope.targets -> controller.EXPECTED_ENDPOINTS");
  ok("complete target descriptor hash",H(canonical(scope.targets)).sha256===con("TARGET_DESCRIPTOR_SHA"));
  for(const[k,v]of Object.entries({new_module_count:2,new_endpoint_count:5,old_module_count:123,provider_union_count:123,new_native_stages:6,legacy_module_count:6,legacy_graft_count:111,receiver_original_requests_in_this_gate:0,portable_provider_ready_count:123}))ok("scope count "+k,scope[k]===v);
  for(const k of ["extra3_restoration_binding_pending","existing4_restoration_binding_pending","received6_restoration_binding_pending","received_history6_restoration_binding_pending","received174_restoration_binding_pending","existing_history3_restoration_binding_pending","received_native8_three_restoration_binding_pending","received_width_eleven_restoration_binding_pending","received_small_fourth_restoration_binding_pending","received_native119_three_restoration_binding_pending","received_task16_restoration_binding_pending","origin_cache_snapshot_binding_pending","canonical_verifier_invoked"])ok("scope false "+k,scope[k]===false);
  for(const k of ["receiving_binding_required","target_sources_unchanged","authentic_original_receipt_binding"])ok("scope true "+k,scope[k]===true);
  for(const k of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"])ok("scope no action "+k,scope[k]===0);
  ok("scope no unresolved deps",eq(scope.pending123_dependencies,[]));
  ok("scope exact branch",scope.activation_branch===con("BRANCH"));
  ok("scope exact strict mode",scope.mode==="standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit");
  ok("source recovery inputs ready",con("RECOVERY_INPUTS_READY")===true);
  ok("source APIs reviewed",scope.source_api_review==="SOURCE_API_PASS_NATIVE_PENDING");
 });
 section("complete_provider_unions_and_project_dag",()=>{
  const configs=[[91,"PROVIDER_UNION.json","EXPECTED_BASE_MODULES"],[94,"PROVIDER_UNION94.json","EXPECTED_PREVIOUS_MODULES"],[98,"PROVIDER_UNION98.json","EXPECTED_INTERMEDIATE_MODULES"],[104,"PROVIDER_UNION104.json","EXPECTED_BASE104_MODULES"],[110,"PROVIDER_UNION110.json","EXPECTED_UNION110_MODULES"],[111,"PROVIDER_UNION111.json","EXPECTED_UNION111_MODULES"],[114,"PROVIDER_UNION114.json","EXPECTED_UNION114_MODULES"],[117,"PROVIDER_UNION117.json","EXPECTED_UNION117_MODULES"],[118,"PROVIDER_UNION118.json","EXPECTED_UNION118_MODULES"],[119,"PROVIDER_UNION119.json","EXPECTED_UNION119_MODULES"],[122,"PROVIDER_UNION122.json","EXPECTED_UNION122_MODULES"],[123,"PROVIDER_UNION123.json","EXPECTED_OLD_MODULES"]];
  for(let i=0;i<configs.length;i++){
   const[n,file,k]=configs[i],u=json(file);
   ok("union count "+n,u.provider_count===n&&u.providers.length===n&&new Set(u.order).size===n);
   edge("union order "+n,u.order,con(k),file+" -> "+k);
   edge("union row order "+n,u.providers.map(x=>x.module),u.order,file+".providers -> order");
   if(n>=98)ok("union source/object count "+n,u.source_object_files===2*n);
   if(i){const prior=json(configs[i-1][1]),by=Object.fromEntries(u.providers.map(x=>[x.module,x]));ok("literal inherited union "+configs[i-1][0]+" -> "+n,prior.providers.every(p=>eq(by[p.module],p)));}
   for(const p of u.providers)ok("pair pins "+n+" "+p.module,["source","object"].every(r=>Number.isSafeInteger(p[r].bytes)&&p[r].bytes>0&&/^[0-9a-f]{64}$/.test(p[r].sha256)));
  }
  const oldModules=con("EXPECTED_OLD_MODULES"),newModules=con("EXPECTED_MODULES");
  ok("old and new disjoint",newModules.every(m=>!oldModules.includes(m)));
  for(const[k,v]of Object.entries({old_module_count:123,new_module_count:2,new_endpoint_count:5,new_native_stages:6,legacy_module_count:6,legacy_graft_count:111,native_reexecution_of_old:0}))ok("project count "+k,project[k]===v);
  ok("project schema",project.schema==="p196-next-two-union123-project-closure-v1");
  edge("project legacy modules",project.legacy_modules,con("EXPECTED_LEGACY_MODULES"),"project.legacy_modules -> controller");
  const keys=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
  edge("project complete seven-field projection",project.old_modules,union.providers.map(x=>Object.fromEntries(keys.map(k=>[k,x[k]]))),"PROVIDER_UNION123.providers -> PROJECT_CLOSURE.old_modules");
  edge("project new projection",project.new_modules,scope.targets.map(x=>Object.fromEntries(["module","imports","endpoints"].map(k=>[k,x[k]]))),"scope.targets -> PROJECT_CLOSURE.new_modules");
  edge("project complete order",project.project_order,oldModules.concat(newModules),"retained123 + selected2 -> project_order");
  ok("project no unselected dependency",eq(project.unselected_dependencies,[]));
  const seen=new Set();
  for(const p of project.old_modules.concat(project.new_modules)){
   const deps=p.imports.filter(n=>n.startsWith("P196."));
   edge("project edge "+p.module,project.project_edges[p.module],deps,p.module+".imports -> project_edges");
   ok("project earlier dependency "+p.module,deps.every(n=>seen.has(n))&&!seen.has(p.module));seen.add(p.module);
  }
  ok("complete125 DAG membership",eq([...seen],project.project_order)&&seen.size===125);
  const t=union.providers.at(-1);
  ok("Task16 exact received authority",t.module==="P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound"&&t.restoration==="received_task16"&&t.accepted_key===null&&t.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
  ok("Task16 carrier exact source/object",t.source.received_commit==="7ddecea8297cd58332a5198425ffdcc306495e4d"&&t.object.commit===t.source.received_commit&&t.object.git_blob==="424a63784a664245a10300233996d64f68796b42"&&t.object.bytes===930080&&t.object.sha256==="ca323f857060ca2c6bdf558eb12b9854e36acc3cdeb5194aba9ad5a10a751e34");
 });

 section("restoration_plan_interfaces",()=>{
  const configs=[
   ["restore_received_git3.py","EXTRA_PROVIDER_RESTORATION_PLAN.json",91,94,"EXPECTED_EXTRA_MODULES"],
   ["restore_existing_git4.py","EXTRA_EXISTING_GIT4_PLAN.json",94,98,"EXPECTED_EXISTING_FOUR_MODULES"],
   ["restore_received_git6.py","EXTRA_RECEIVED_GIT6_PLAN.json",98,104,"EXPECTED_RECEIVED_SIX_MODULES"],
   ["restore_received_history6.py","EXTRA_RECEIVED_HISTORY6_PLAN.json",104,110,"EXPECTED_HISTORY6_MODULES"],
   ["restore_received_git1.py","EXTRA_RECEIVED_GIT1_PLAN.json",94,95,"EXPECTED_RECEIVED174_MODULES"],
   ["restore_existing_history3.py","EXTRA_EXISTING_HISTORY3_PLAN.json",111,114,"EXPECTED_HISTORY3_MODULES"],
   ["restore_received_native8_three.py","EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json",114,117,"EXPECTED_NATIVE8_THREE_MODULES"],
   ["restore_received_width_eleven.py","EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json",117,118,"EXPECTED_WIDTH_ELEVEN_MODULES"],
   ["restore_received_small_fourth.py","EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json",118,119,"EXPECTED_SMALL_FOURTH_MODULES"],
   ["restore_received_native119_three.py","EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json",119,122,"EXPECTED_NATIVE119_THREE_MODULES"],
   ["restore_received_task16.py","EXTRA_RECEIVED_TASK16_PLAN.json",122,123,"EXPECTED_TASK16_MODULES"]];
  const ufile=n=>n===91?"PROVIDER_UNION.json":"PROVIDER_UNION"+n+".json";
  for(const[a,file,before,after,modConst]of configs){
   const p=json(file),s=get(a),mods=p.module_order||p.providers.map(x=>x.module),A=n=>readConstant(s,n);
   edge("plan modules "+file,mods,con(modConst),"plan module order -> controller");
   edge("restorer modules "+a,A("MODULES"),mods,"restorer literal module vector -> plan");
   ok("plan counts "+file,p.provider_count_before===before&&p.provider_count_after===after&&p.source_object_files_before===2*before&&p.source_object_files_added===2*(after-before)&&p.source_object_files_after===2*after);
   edge("plan base union "+file,p.base_union_pin,pin(ufile(before)),"plan complete base pin -> actual union body");
   if(p.complete_union_pin)edge("plan appended union "+file,p.complete_union_pin,pin(ufile(after)),"plan complete result pin -> actual union body");
   edge("restorer PLAN_PIN "+a,A("PLAN_PIN"),pin(file),"restorer PLAN_PIN -> actual plan body");
   for(const[name,key]of [["BASE_UNION_PIN","base_union_pin"],["COMPLETE_UNION_PIN","complete_union_pin"],["VALIDATOR_PIN","validator_pin"],["CASE_PIN","case_pin"]])if(new RegExp("^"+name+"\\s*=","m").test(s))edge("restorer constant "+a+" "+name,A(name),p[key],"restorer literal -> actual plan field");
   if(p.validator_pin)edge("literal member validator "+file,p.validator_pin,pin("validate_received_originals.py"),"plan -> actual original member validator");
   const totalKey=a==="restore_received_git3.py"?"max_selected_total_bytes":a==="restore_existing_history3.py"?"max_total_selected_bytes":"max_total_bytes";
   for(const[k,n]of [["max_object_bytes","MAX_OBJECT_BYTES"],["max_metadata_bytes","MAX_METADATA_BYTES"],[totalKey,"MAX_TOTAL_BYTES"]])edge("plan cap "+file+" "+k,p.limits[k],A(n),"plan cap -> actual restorer bound");
   if(a==="restore_existing_history3.py")for(const k of ["max_prefix_archive_bytes","max_prefix_expanded_bytes","max_prefix_entry_bytes","max_prefix_members","max_physical_archive_bytes","max_physical_expanded_bytes"])edge("special exact transport cap "+k,p.limits[k],A(k.toUpperCase()),"existing history3 plan -> unchanged special cap");
   for(const k of ["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created"])ok("plan zero action "+file+" "+k,p[k]===0);
   for(const k of ["ref_mutations","trace_files_created","context_trace_files_created"])if(Object.hasOwn(p,k))ok("plan zero action "+file+" "+k,p[k]===0);
   if(Object.hasOwn(p,"production_intake_performed_by_this_preparation"))ok("plan no intake "+file,p.production_intake_performed_by_this_preparation===false);
   for(const g of p.groups||[]){
    const c=json(g.case_file),dkey="descriptors/"+g.descriptor_origin.commit+"/"+g.descriptor_origin.path,d=JSON.parse(f[dkey]);
    edge("case complete pin "+g.case_id,g.case_pin,pin(g.case_file),"group -> whole current CASE");
    edge("descriptor complete pin "+g.case_id,completePin(g.descriptor_origin),H(f[dkey]),"group -> whole immutable descriptor");
    edge("case module order "+g.case_id,g.module_order,c.providers.map(x=>x.module),"group -> original selected CASE");
    edge("descriptor order "+g.case_id,d.module_order,g.module_order,"verified descriptor -> group");
    for(const k of ["case_id","purpose","original","original_partition","original_source_packet_commit","dependency_context_sha256","expected_old_objects"])edge("descriptor authority "+g.case_id+" "+k,d[k],c[k],"verified descriptor -> complete original CASE");
    for(const[k,v]of [["carrier",g.carrier],["case_origin",g.case_origin],["receiver",g.receiver_identity]])edge("current transport "+g.case_id+" "+k,d[k],v,"verified descriptor -> current ready plan");
    edge("complete accepted records "+g.case_id,d.accepted_records,c.providers.map(x=>x.accepted_record),"verified descriptor -> selected original accepted vector");
    edge("complete full types "+g.case_id,d.full_public_types,Object.fromEntries(c.providers.map(x=>[x.module,x.full_type])),"verified descriptor -> original full type maps");
    ok("complete member and receipt counts "+g.case_id,d.selected_member_count===c.selected_member_count&&d.selected_member_count===3+7*c.providers.length&&d.original_stage_receipts===3*c.providers.length&&d.historical_context_provider_count===c.original_old_module_count);
    for(const p of c.providers)for(const role of ["source","object"])edge("selected pair "+p.module+" "+role,pair(p[role]),pair(unionBy[p.module][role]),"original selected CASE -> current complete union");
   }
  }
  for(const[k,n]of [["received_width_eleven_descriptor","EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json"],["received_small_fourth_descriptor","EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json"],["received_native119_three_descriptor","EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json"],["received_task16_descriptor","EXTRA_RECEIVED_TASK16_PLAN.json"]])edge("scope actual receiving "+k,scope[k],json(n).groups[0].descriptor_origin,"scope -> ready plan actual descriptor");
  const b=json("RECEIVING_BINDING.json"),d=json("RECEIVED_1912.json"),e=json("RECEIVER_EXPECTED_PLAN.json"),n=json("NATIVE_1912_EXPECTED.json");
  edge("1912 descriptor complete pin",completePin(b.descriptor_origin),pin("RECEIVED_1912.json"),"binding -> local descriptor");
  edge("1912 native accepted record",n.accepted_record,e.accepted_record,"original native expected -> receiver expected");
  edge("1912 actual accepted record",d.accepted_record,e.accepted_record,"descriptor -> exact original expected");
  edge("1912 original authority",d.original,e.original,"descriptor -> original expected identity");
  edge("1912 original terminal identity",d.original_terminal,e.terminal,"descriptor -> saved terminal metadata");
  edge("1912 stage receipts",d.stage_receipts,e.accepted_record.stage_receipts,"descriptor -> exact original receipts");
  for(const role of ["source","audit"])edge("1912 selected "+role,d[role],e[role],"descriptor -> expected full file pin");
  edge("1912 object pair",pair(d.object),e.object,"descriptor -> expected opaque object pin");
  for(const role of ["source","object"])edge("1912 actual origin "+role,b[role+"_origin"],d.carrier.members[role],"binding -> actual received carrier role");
 });

 section("selected_source_audit_review_and_cache_interfaces",()=>{
  const schemas=json("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),inv=json("FULL_TYPE_INVENTORY.json"),cache=json("GIT_ORIGIN_CACHE_MANIFEST.json"),cb=json("ORIGIN_CACHE_BINDING.json");
  const by=new Map(cache.entries.map(x=>[x.original_commit+"/"+x.original_path,x]));
  ok("cache exact467 addresses",cache.entries.length===467&&by.size===467);
  ok("cache origin97 and opaque45",new Set(cache.entries.map(x=>x.original_commit)).size===97&&cache.entries.filter(x=>x.content_kind!=="utf8").length===45);
  edge("cache manifest complete pin",completePin(cb.manifest_origin),pin("GIT_ORIGIN_CACHE_MANIFEST.json"),"bound cache metadata -> complete current manifest");
  ok("cache binding current status",cb.schema==="p196-git-origin-cache-binding-v1"&&cb.status==="ACTUAL_DATA_SNAPSHOT_BOUND");
  ok("cache actual subtree",cb.snapshot_cache_tree===binding.actual_origin_cache_tree.git_blob&&cb.snapshot_cache_tree==="fbad48e071e32969ebf59323f44c1a129c825a81");
  for(const x of cache.entries){
   ok("cache exact path "+x.original_commit+"/"+x.original_path,x.cache_path===cache.cache_prefix+"/"+x.original_commit+"/"+x.original_path);
   ok("cache pinned leaf "+x.original_commit+"/"+x.original_path,x.original_leaf.sha===x.expected.git_blob_sha1&&x.original_leaf.size===x.expected.bytes&&x.original_leaf.mode===x.expected.mode&&x.original_leaf.type===x.expected.type);
   ok("cache original chain "+x.original_commit+"/"+x.original_path,x.original_path_chain.map(z=>z.path).join("/")===x.original_path&&x.original_path_chain[0].parent_tree_sha===x.original_root_tree&&x.original_path_chain.at(-1).sha===x.original_leaf.sha&&x.original_path_chain.every((z,i)=>!i||x.original_path_chain[i-1].sha===z.parent_tree_sha));
  }
  function cached(o,label){const x=by.get(o.commit+"/"+o.path);ok("complete cached origin "+label,x&&x.expected.bytes===o.bytes&&x.expected.sha256===o.sha256&&x.expected.git_blob_sha1===o.git_blob);}
  for(const[key,raw]of Object.entries(f))if(key.startsWith("descriptors/")){const p=key.split("/");cached({commit:p[1],path:p.slice(2).join("/"),...H(raw)},key);}
  ok("exact selected standard schema allowlist",schemas.schema==="p196-next-two-source-review-schema-allowlist-v1"&&eq(schemas.allowed,["p196-independent-source-api-review-v1"]));
  edge("allowlist complete selected modules",Object.keys(schemas.per_module).sort(),con("EXPECTED_MODULES").slice().sort(),"allowlist -> current selected two");
  ok("inventory fixed2/5",inv.new_module_count===2&&inv.new_endpoint_count===5);
  edge("inventory module order",inv.modules.map(x=>x.module),con("EXPECTED_MODULES"),"full inventory -> current controller");
  for(let i=0;i<scope.targets.length;i++){
   const t=scope.targets[i],source=get(t.source_path.slice(BASE.length)),audit=get(t.audit_path.slice(BASE.length)),short=t.module.split(".").at(-1),r=json("source-reviews/"+short+"/COMBINED_REVIEW.json"),types=extractNative119(source,audit,t.module);
   edge("target source complete pin "+t.module,H(source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},"current source body -> full target pin");
   edge("target audit complete pin "+t.module,H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},"current audit body -> full target pin");
   for(const role of ["source","audit"]){
    const o={commit:t[role+"_origin_commit"],path:t[role+"_origin_path"],bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};cached(o,t.module+" "+role);
    const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],vals=aliases.filter(k=>Object.hasOwn(r,k)).map(k=>r[k]);if(Object.hasOwn(r[role],"commit"))vals.push(r[role].commit);
    ok("review origin aliases "+t.module+" "+role,vals.length>0&&vals.every(v=>v===o.commit));
    ok("review full path and bytes "+t.module+" "+role,r[role].path===o.path&&r[role].bytes===o.bytes&&r[role].sha256===o.sha256);
    const blobs=["git_blob","git_blob_sha1"].filter(k=>Object.hasOwn(r[role],k)).map(k=>r[role][k]);ok("review Git aliases "+t.module+" "+role,blobs.length>0&&blobs.every(v=>v===o.git_blob));
   }
   cached(t.original_source_review,t.module+" genuine");
   edge("genuine complete pin "+t.module,pin("source-reviews/"+short+"/COMBINED_REVIEW.json"),completePin(t.original_source_review),"current complete genuine report -> pinned original authority");
   edge("target source imports "+t.module,source.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7)),t.imports,"complete source imports -> selected dependency list");
   edge("target audit sole import "+t.module,audit.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7)),[t.module],"complete imported audit -> same selected module");
   edge("source print commands "+t.module,[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.source_axiom_commands,"complete source -> required compile axiom commands");
   edge("audit print commands "+t.module,[...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints,"complete audit -> all admitted endpoint commands");
   edge("source resolved print endpoints "+t.module,t.source_axiom_commands.map(x=>x.includes(".")?x:t.module+"."+x),t.endpoints,"compile commands -> exact full endpoint set");
   ok("exact selected genuine status "+t.module,r.schema===t.source_review_schema&&r.schema===schemas.per_module[t.module]&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false&&eq(r.blockers,[]));
   ok("exact source snapshot "+t.module,r.reviewed_commit===t.review_snapshot_commit&&schemas.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit&&t.review_snapshot_commit===t.source_origin_commit&&eq(t.review_snapshot_files,{}));
   ok("exact selected representations "+t.module,schemas.representation_per_module[t.module]===t.source_review_representation&&t.source_review_representation==="standard-endpoint-maps-trimmed"&&schemas.explicit_imported_types_representation_per_module[t.module]==="exact-count");
   edge("genuine endpoints "+t.module,r.endpoints,t.endpoints,"current genuine -> target full endpoint vector");
   edge("actual public endpoint set "+t.module,types.public_names,t.endpoints,"complete current source -> selected endpoint vector");
   for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
    edge("current inventory map "+t.module+" "+k,types[k],inv.modules[i][k],"whole current source/audit -> full inventory map");
    edge("current genuine map "+t.module+" "+k,types[k],r[k],"whole current source/audit -> genuine map");
   }
   edge("source/imported full type equality "+t.module,types.full_public_types,types.full_expanded_types,"complete declared source types -> complete imported audit types");
   edge("complete caller count "+t.module,types.explicit_argument_counts,t.explicit_argument_counts,"complete current binders -> target caller count");
   edge("complete caller order "+t.module,types.argument_order,t.argument_order,"complete current binders -> target caller order");
   ok("numeric full audit count "+t.module,Number.isInteger(r.explicit_imported_types)&&r.explicit_imported_types===t.endpoints.length&&types.example_count===t.explicit_imported_types&&t.explicit_imported_types===t.endpoints.length);
   for(const n of t.endpoints)ok("exact imported application "+n,types.calls[n].endpoint===n&&eq(types.calls[n].args,types.argument_order[n]));
   ok("full imported audit flag "+t.module,r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  }
 });

 section("minimal_runtime_closure_and_foundation_sidecars",()=>{
  const c=json("minimal-dependency-closure.json"),intake=json("INTAKE.json"),sums=json("original92_SHA256SUMS.json"),receipt=json("original-foundation-acceptance.json");
  ok("minimal closure original full pin",pin("minimal-dependency-closure.json").bytes===4268&&pin("minimal-dependency-closure.json").sha256===con("CLOSURE_SHA"));
  ok("minimal closure original modules",c.project_module_count===2&&eq(c.project_order,[con("FOUNDATION"),con("PREFIX")])&&eq(c.modules.map(x=>x.module),c.project_order));
  ok("runtime archive only",eq(Object.keys(c.providers),["runtime"])&&c.runtime.archive==="runtime");
  ok("canonical runtime toolchain pins",c.toolchain.lean.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&c.toolchain.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
  ok("runtime standard imports",eq(c.standard_imports.map(x=>x.module),["Init","Std"]));
  ok("foundation manifest exact66",Object.keys(sums).length===66&&intake.archive.original_pinned_members===66);
  edge("foundation manifest complete pin",pin(intake.archive.manifest_file),{bytes:intake.archive.manifest_bytes,sha256:intake.archive.manifest_sha256,git_blob:intake.archive.manifest_git_blob},"INTAKE archive sidecar -> complete ordinary manifest");
  edge("foundation receipt complete pin",pin(intake.foundation_acceptance.file),completePin(intake.foundation_acceptance),"INTAKE -> complete ordinary accepted receipt");
  edge("original provider full pin",pin("original_provider.py"),intake.original_provider,"INTAKE -> unchanged original provider program");
  for(const m of c.modules)for(const role of ["source","object"]){
   edge("historical minimal pair "+m.module+" "+role,{bytes:m[role+"_bytes"],sha256:m[role+"_sha256"]},pair(unionBy[m.module][role]),"minimal original closure -> same retained current union");
   edge("original66 member pin "+m.module+" "+role,sums[m[role+"_member"]],{bytes:m[role+"_bytes"],sha256:m[role+"_sha256"]},"original member manifest -> minimal closure");
  }
  const first=c.modules[0],entry=intake.foundation_acceptance.expected_entry;
  ok("foundation exact accepted key",entry.module===first.module&&entry.accepted_kernel_key===first.original_accepted_key&&first.original_accepted_key===unionBy[first.module].accepted_key);
  for(const role of ["source","object","trace"]){const p=entry.files.find(x=>x.path==="lean/"+first.module.replace(/\./g,"/")+({source:".lean",object:".olean",trace:".trace"})[role]);edge("foundation original accepted "+role,pair(p),{bytes:first[role+"_bytes"],sha256:first[role+"_sha256"]},"original accepted entry -> historical complete pair/trace pin");}
  function contains(x,wanted){return eq(x,wanted)||(x&&typeof x==="object"&&Object.values(x).some(v=>v&&typeof v==="object"&&contains(v,wanted)));}
  ok("original accepted receipt contains exact entry",contains(receipt,entry));
  ok("original accepted receipt no new proof",receipt.status==="EXACT_ACCEPTED_DEPENDENCY_RESTORATION_ONLY"&&receipt.toolchain==="leanprover/lean4:v4.19.0"&&receipt.new_compilation_performed===false&&receipt.new_kernel_replay_performed===false);
  const v=JSON.parse(f["independent/v1/COMBINED_REVIEW.json"]);
  ok("separate v1 current source binding",v.reviewed_commit===CORE&&v.source.git_blob===pin("prepare_next_history_gate.py").git_blob&&v.project.git_blob===pin("PROJECT_CLOSURE.json").git_blob);
  ok("separate v1 bounded evidence",v.status==="DATA_RELATIONSHIPS_PASS_CONTROL_AND_NATIVE_PENDING"&&v.checks_passed===1000&&v.checks_failed===0&&v.reviewer==="/root/v1_minimal_review"&&v.operations.opaque_body_reads===0);
 });
 section("current_schema_status_safeguards_and_regressions",()=>{
  const l=buildLedger(f);
  for(const x of l.local)ok("schema/status "+x.adapter+" "+x.variable+"."+x.field,x.boundary==="FUTURE_ROOT_FREEZE"?x.prepared_boundary:x.matches_now);
  for(const x of l.descriptors)ok("descriptor schema/status "+x.adapter+" "+x.reference+" "+x.field,x.matches_now);
  for(const x of l.flows)ok("producer/consumer status "+x.adapter,x.controller_consumes&&x.base_count_matches&&x.base_status.every(s=>s==="VERIFIED"));
  for(const x of l.members)ok("original admission status "+x.metadata+" "+x.path.join("."),x.matches_now);
  const exact=p=>eq(p.old_modules,union.providers.map(x=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,x[k]]))));
  ok("valid projection accepted by pure equality",exact(project));
  ok("closed-run stale projection rejected",!exact(JSON.parse(f["parent/PROJECT_CLOSURE.json"])));
  for(const fr of delta.pairs.find(x=>x.file==="PROJECT_CLOSURE.json").frames){const mutated=JSON.parse(JSON.stringify(project));let a=mutated;for(const k of fr.path.slice(0,-1))a=a[k];a[fr.path.at(-1)]=fr.before;ok("each stale transport field rejected "+fr.path.join("."),!exact(mutated));}
 });
 const statusLedger=buildLedger(f);
 const ledger={schema:"p196-native123-complete-data-interface-ledger-v1",source_commit:CORE,binding_commit:"9335aa0ef96ff3ca7827be4a3fb85365ebb03f6e",sections,interfaces,
  preflight_pin:H(receiverBlocks(controller).preflight),load_scope_pin:H(receiverBlocks(controller).load_scope),prepare_pin:H(receiverBlocks(controller).prepare),
  historical_gap:"The prior cache-status guard suite checked statuses and pin declarations but omitted the complete seven-field PROJECT_CLOSURE projection. Its published pass count remains historical; the closed run exposed the missing relationship. This suite reconstructs that equality for all123 rows and every125 DAG edge without executing the original.",
  external_boundaries:["Actual future Root freeze and two distinct current control reports","GitHub run/head/branch identity and token presence","Original opaque archive/member byte validation and runtime extraction under preserved caps","Native compilation, official same-object checker and full imported audit"],
  qualification:"This is author source/data validation on complete ordinary pinned texts and actual Git leaf metadata. It does not execute preflight, restoration, the old parser, original logs, opaque payloads, Python, Lean, a workflow or a proof. The separate v1 structural inspection is attributed independently and is not included in these author counts."};
 return {schema:"p196-native123-project-closure-author-checks-v1",source_commit:CORE,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,data_ledger:ledger,status_ledger:statusLedger};
}
module.exports={checkProjectRetry,buildLedger,H};
