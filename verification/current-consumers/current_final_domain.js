return function(H) {
"use strict";
const MAX_FILES=131072, MAX_BYTES=134217728, MAX_TESTS=100000;
const object=v=>v!==null&&typeof v==="object"&&!Array.isArray(v);
const need=(v,c)=>{if(!v)throw Error(c);};
const copy=v=>JSON.parse(JSON.stringify(v));
function canonical(v){
 if(Array.isArray(v))return "["+v.map(canonical).join(",")+"]";
 if(object(v))return "{"+Object.keys(v).sort().map(k=>canonical(k)+":"+canonical(v[k])).join(",")+"}";
 need(v===null||typeof v==="boolean"||typeof v==="string"||(typeof v==="number"&&Number.isSafeInteger(v)),"JSON_VALUE");
 return JSON.stringify(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
}
const same=(a,b)=>canonical(a)===canonical(b);
function fields(v,names,c){need(object(v)&&same(Object.keys(v).sort(),names.slice().sort()),c);}
const hash40=v=>typeof v==="string"&&/^[a-f0-9]{40}$/.test(v)&&v!=="0".repeat(40);
function pin(v){fields(v,["bytes","sha256","git_blob"],"COMPLETE_PIN_FIELDS");need(Number.isSafeInteger(v.bytes)&&v.bytes>0&&v.bytes<=MAX_BYTES&&/^[a-f0-9]{64}$/.test(v.sha256)&&hash40(v.git_blob),"COMPLETE_PIN");return v;}
function bound(raw,expected,cap){need(typeof raw==="string"&&H.utf8(raw).length>0&&H.utf8(raw).length<=cap,"INPUT_SIZE");pin(expected);need(same(H.pin(raw),expected),"WHOLE_INPUT_IDENTITY");return raw;}
function parseCanonical(raw,expected,cap){bound(raw,expected,cap);const v=JSON.parse(raw);need(canonical(v)+"\n"===raw,"COMPLETE_CANONICAL_JSON");return v;}
function path(v){need(typeof v==="string"&&v.length>0&&v.length<=4096&&!/[\0\r\n\\]/.test(v)&&v.split("/").every(p=>p!==""&&p!=="."&&p!==".."),"SAFE_SOURCE_PATH");return v;}
function candidate(v,count){fields(v,count?["commit","tree","tracked_count"]:["commit","tree"],"CANDIDATE_FIELDS");need(hash40(v.commit)&&hash40(v.tree),"CANDIDATE_IDENTITY");if(count)need(Number.isSafeInteger(v.tracked_count)&&v.tracked_count>0&&v.tracked_count<=MAX_FILES,"TRACKED_COUNT");}
function tuple(v){
 fields(v,["path","mode","kind","bytes","sha256","git_blob","index_git_blob","matches_index"],"INVENTORY_ROW_FIELDS");path(v.path);
 need(["100644","100755","120000"].includes(v.mode)&&v.kind===(v.mode==="120000"?"symlink-target-bytes":"regular"),"INVENTORY_MODE_KIND");
 need(Number.isSafeInteger(v.bytes)&&v.bytes>=0&&v.bytes<=MAX_BYTES&&/^[a-f0-9]{64}$/.test(v.sha256)&&hash40(v.git_blob)&&v.index_git_blob===v.git_blob&&v.matches_index===true,"INVENTORY_TUPLE");
 return {path:v.path,mode:v.mode,bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob};
}
function concatenate(parts){const raw=new Uint8Array(parts.reduce((s,p)=>s+p.length,0));let at=0;for(const p of parts){raw.set(p,at);at+=p.length;}return raw;}
function compareBytes(a,b){for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;}
function treeHash(entries){
 const list=entries.map(e=>({...e,key:H.utf8(e.name+(e.mode==="40000"?"/":""))}));list.sort((a,b)=>compareBytes(a.key,b.key));const pieces=[];
 for(const e of list){pieces.push(H.utf8(e.mode+" "+e.name+"\0"));pieces.push(Uint8Array.from(e.sha.match(/../g),x=>parseInt(x,16)));}
 const body=concatenate(pieces);return H.sha1(concatenate([H.utf8("tree "+body.length+"\0"),body]));
}
function inventory(raw,expected,selected){
 bound(raw,expected,MAX_BYTES);need(raw.endsWith("\n"),"INVENTORY_FINAL_LF");const lines=raw.slice(0,-1).split("\n");need(lines.length>0&&lines.length<=MAX_FILES,"INVENTORY_BOUND");
 const entries=new Map(),directories=new Map([["",new Map()]]);
 for(const line of lines){
  need(line.length>0,"INVENTORY_EMPTY_LINE");const value=JSON.parse(line);need(canonical(value)===line,"CANONICAL_INVENTORY_LINE");const row=tuple(value);
  need(!entries.has(row.path),"INVENTORY_DUPLICATE");entries.set(row.path,row);const names=row.path.split("/");let directory="";
  for(let i=0;i<names.length-1;i++){
   const next=directory?directory+"/"+names[i]:names[i],parent=directories.get(directory),old=parent.get(names[i]);
   need(old===undefined||old.mode==="40000","FILE_DIRECTORY_COLLISION");
   if(!directories.has(next)){need(directories.size<MAX_FILES,"DIRECTORY_BOUND");directories.set(next,new Map());parent.set(names[i],{name:names[i],mode:"40000",directory:next});}
   directory=next;
  }
  const leaf=names[names.length-1];need(!directories.get(directory).has(leaf),"SOURCE_NAME_COLLISION");directories.get(directory).set(leaf,{name:leaf,mode:row.mode,sha:row.git_blob});
 }
 const hashes=new Map(),ordered=[...directories.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length);
 for(const directory of ordered){
  const children=[...directories.get(directory).values()].map(e=>e.mode==="40000"?{...e,sha:hashes.get(e.directory)}:e);
  need(children.every(e=>hash40(e.sha)),"TREE_CHILD_COMPLETE");hashes.set(directory,treeHash(children));
 }
 need(hashes.get("")===selected.tree,"COMPLETE_INVENTORY_TREE_JOIN");if("tracked_count" in selected)need(entries.size===selected.tracked_count,"EXACT_TRACKED_COUNT");
 const tools=[...entries.values()].filter(e=>e.path.startsWith("tools/")&&e.path.endsWith(".py")).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 need(tools.length>0&&tools.every(e=>e.mode!=="120000")&&hash40(hashes.get("tools")),"COMPLETE_REGULAR_TOOL_DOMAIN");
 return {entries,tools,tools_tree:hashes.get("tools"),root:hashes.get(""),files:entries.size,directories:directories.size};
}
function collect(raw,expected,resultRaw,resultPin){
 const c=parseCanonical(raw,expected,33554432),r=parseCanonical(resultRaw,resultPin,33554432);
 need(c.schema==="p196.hosted-generation.v1.collection"&&c.complete===true&&Array.isArray(c.loader_errors)&&c.loader_errors.length===0&&Array.isArray(c.tests)&&c.tests.length>0&&c.tests.length<=MAX_TESTS,"COMPLETE_GENERATION_COLLECTION");
 const ordered=c.tests.map((t,i)=>{fields(t,["index","id","class"],"COLLECTION_ROW");need(t.index===i&&typeof t.id==="string"&&t.id.length>0&&t.id.length<=4096&&/^[\x20-\x7e]+$/.test(t.id)&&typeof t.class==="string"&&t.class.length>0,"COLLECTION_ID");return t.id;});
 need(new Set(ordered).size===ordered.length,"DUPLICATE_TEST_ID");const ids=ordered.slice().sort();
 need(r.schema==="p196.hosted-generation.v1.test-result"&&r.collection_count===ordered.length&&r.tests_run===ordered.length&&r.runner_returned===true&&r.complete===true&&r.was_successful===true&&r.all_tests_passed_without_skips===true&&r.native_verification===null&&["failures","errors","skipped","expected_failures","unexpected_successes"].every(k=>r[k]===0)&&Array.isArray(r.unattempted_indices)&&r.unattempted_indices.length===0&&Array.isArray(r.fixture_observations)&&r.fixture_observations.length===0&&same(r.started_indices,ordered.map((_,i)=>i)),"COMPLETE_TRUE_GENERATION_RESULT");
 need(Array.isArray(r.observations)&&r.observations.length>=ordered.length,"COMPLETE_TEST_OBSERVATIONS");const success=new Set();
 for(const row of r.observations){
  fields(row,["index","id","outcome","detail"],"OBSERVATION_FIELDS");need(Number.isSafeInteger(row.index)&&row.index>=0&&row.index<ordered.length&&row.id===ordered[row.index]&&["success","subtest_success"].includes(row.outcome),"OBSERVATION_IDENTITY");
  if(row.outcome==="success"){need(row.detail===null&&!success.has(row.index),"DUPLICATE_TERMINAL_TEST");success.add(row.index);}else need(object(row.detail)&&row.detail.traceback===null,"SUBTEST_FAILURE");
 }
 need(success.size===ordered.length,"EACH_TEST_TRUE_SUCCESS");return {ids,fingerprint:H.pin(canonical(ids)+"\n").sha256,count:ids.length};
}
function prepare(planRaw,input,mode="bind"){
 need(mode==="bind"||mode==="subject","BINDING_MODE");
 need(object(input),"INPUT_REQUIRED");const plan=JSON.parse(planRaw);
 need(plan.current_final_scope===null&&plan.actual_request===null&&plan.actual_approval===null&&plan.actual_activation===null&&plan.actual_candidate===null&&plan.actual_result===null,"INERT_PLAN_REQUIRED");
 candidate(input.candidate,true);candidate(input.generation_candidate,false);
 const current=inventory(input.inventory_raw,input.inventory_pin,input.candidate),generation=inventory(input.generation_inventory_raw,input.generation_inventory_pin,input.generation_candidate);
 need(same(current.tools,generation.tools)&&current.tools_tree===generation.tools_tree,"GENERATION_CURRENT_COMPLETE_TOOLS_EQUAL");
 const tests=collect(input.collection_raw,input.collection_pin,input.result_raw,input.result_pin),gates={};
 for(const path of Object.keys(plan.canonical_gate_sources)){need(current.entries.has(path),"CURRENT_GATE_PRESENT");gates[path]=copy(current.entries.get(path));}
 for(const [path,expected]of Object.entries(plan.current_binding_contract.fixed_identity_support)){
  const row=current.entries.get(path);need(row&&row.git_blob===expected.git_blob&&row.sha256===expected.sha256&&row.bytes===expected.bytes&&row.mode===expected.mode,"FIXED_NATIVE_IDENTITY_SUPPORT");
 }
 const checkpointPaths=plan.current_binding_contract.checkpoint_source_paths;
 need(Array.isArray(checkpointPaths)&&checkpointPaths.length>0&&checkpointPaths.length<=16&&same(checkpointPaths,Array.from(new Set(checkpointPaths)).sort()),"CHECKPOINT_SOURCE_PATH_DOMAIN");
 const checkpointSources={};
 for(const name of checkpointPaths){path(name);const row=current.entries.get(name);need(name.startsWith("tools/")&&name.endsWith(".py")&&row&&row.mode!=="120000","CURRENT_CHECKPOINT_SOURCE_PRESENT");checkpointSources[name]={bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob};}
 const reproduction=plan.maintenance.reproduction,wrapper=current.entries.get(reproduction.wrapper.path),target=current.entries.get(reproduction.target.path);
 need(wrapper&&target&&wrapper.mode!=="120000"&&target.mode!=="120000"&&target.git_blob===reproduction.target.git_blob,"EXACT_REPRODUCTION_BOUNDARY");
 const subject={plan:H.pin(planRaw),candidate:copy(input.candidate),generation_candidate:copy(input.generation_candidate),
  tracked_inventory:pin(input.inventory_pin),generation_inventory:pin(input.generation_inventory_pin),generation_collection:pin(input.collection_pin),generation_result:pin(input.result_pin),
  tools_tree:current.tools_tree,tool_count:current.tools.length,tool_files_identity:H.pin(canonical(current.tools)+"\n"),test_count:tests.count,test_ids_sha256:tests.fingerprint,
  canonical_gate_sources:gates,checkpoint_sources:checkpointSources,reproduction:{wrapper:copy(wrapper),target:copy(target)}};
 if(mode==="subject")return {schema:"p196.final11.current-domain.subject.v1",binding:subject,actual_authority:null,actual_final11:null};
 bound(input.root_review_raw,input.root_review_pin,33554432);const review=JSON.parse(input.root_review_raw);
 need(review.schema==="p196.final11.current-domain-adoption.v1"&&review.status==="PASS_COMPLETE_CURRENT_TOOLS_AND_TEST_DOMAIN"&&review.purpose==="BIND_CURRENT_FINAL11_SOURCE_DOMAIN"&&review.reviewer_task==="/root"&&review.actual_complete_originals===true&&review.inherited_test_execution_credit===false&&review.actual_final11_execution_accepted===false&&same(review.binding,subject),"GENUINE_ROOT_SCOPE_REVIEW");
 const after=copy(plan);
 after.current_final_scope={schema:"p196.final11.current-tools-and-test-domain.v1",candidate:copy(input.candidate),generation_candidate:copy(input.generation_candidate),
  tools_tree:current.tools_tree,tool_count:current.tools.length,test_count:tests.count,test_ids:tests.ids,test_ids_sha256:tests.fingerprint,
  tracked_inventory:copy(input.inventory_pin),generation_collection:copy(input.collection_pin),generation_result:copy(input.result_pin),root_scope_review:copy(input.root_review_pin)};
 after.python_tool_universe={...after.python_tool_universe,count:current.tools.length,tree:current.tools_tree,observed_source:{commit:input.candidate.commit,tree:input.candidate.tree},files:current.tools};
 after.current_checkpoint_sources=copy(checkpointSources);
 after.maintenance.test_count=tests.count;after.maintenance.test_ids=tests.ids;after.canonical_gate_sources=gates;
 after.maintenance.reproduction.wrapper=copy(wrapper);after.maintenance.reproduction.target=copy(target);
 const afterRaw=JSON.stringify(after,null,2)+"\n";
 return {schema:"p196.final11.current-domain.binding.v1",status:"BOUND_SOURCE_DOMAIN_REQUIRES_SEPARATE_CURRENT_SOURCE_REVIEW",
  before:{identity:H.pin(planRaw),raw:planRaw},after:{identity:H.pin(afterRaw),raw:afterRaw},authenticated_inputs:subject,root_review:pin(input.root_review_pin),
  qualification:{complete_final_tree:true,complete_generation_tree:true,exact_current_tools:true,current_discovery_and_execution_still_required:true,historical_test_execution_credit:0},
  actual_full_binding:null,actual_native_originals:null,actual_authority:null,actual_final11:null};
}
return {prepare,canonical,inventory,collect,treeHash};
};