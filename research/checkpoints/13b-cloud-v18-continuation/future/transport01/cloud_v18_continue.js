function makeCloudV18Continuation(host) {
"use strict";
const hostLoad=host.load,hostStore=host.store,T=host.tools;
if(typeof hostLoad!=="function"||typeof hostStore!=="function"||!T)throw Error("Exact Functions host required");
const REPO="taco-jpg/p196-algorithm",CLOUD="p196_cloud_v18_continuation_";
const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k),assert=(v,m)=>{if(!v)throw Error(m);};
const plain=x=>x!==null&&typeof x==="object"&&!Array.isArray(x)&&(Object.getPrototypeOf(x)===Object.prototype||Object.getPrototypeOf(x)===null);
const canonical=x=>JSON.stringify(x)+"\n",isHash=x=>typeof x==="string"&&/^[a-f0-9]{64}$/.test(x);
const FACTORY_KEY="p196_make_original_compatible17413_v18_parent_source";
const FACTORY_SHA="3d697e2c7bf957cc02cd3fec68c6dbee78f65c18671bc7792aaca5a50e228e95";
const RUNNER_SHA="b3f5a37e07d59d4f03e3665b10457a51eb27b20862e51b9b20856f623646873d";
const PUBLISHER_SHA="521fe17b3fad4801d9e4968aaa7400b49c00175ff80c4d2dcf88280ddacf7125";
const DRIVER_SHA="2f0a0ccf6e7987d0d6144ca62b046e31f749a2026f0d88fde77f4dacf8b41d7d";
const WIRE_SHA="e328199c2c13dddd6861f6f32ae292f505bea3b962b278895134a473e9731c73";
const BOOTSTRAP_SHA="70f51283c76363c6fefc07f8106d5e88494e7b63ff72613604ab671b738a8163";
const GOAL="original-compatible-neutral-pair-nonempty-right";
const ENGINE="v14_remaining_odd_root_opening_boundary_certified_fourstep_word_inletcrt_additionalboxes_predecessor_target18prefix_targetsome_guard02_paircycle_opening_core03_original_compatible17413_goal_typed_v18";
const DRIVER_SCHEMA="neutral-global-q-mass-tail-remaining-odd-opening-boundary-certified-fourstep-word-inlet-crt-additional-boxes-predecessor-target18-prefix-target-some-guard02-pair-cycle-opening-core03-original-compatible17413-goal-search-v18";
const PREFIX="p196_original_compatible17413_v18_";
const CHECKPOINT_KEY="p196_neutral_fixed_carry_checkpoint";
function sha256(s) {
 const bytes = Array.from(unescape(encodeURIComponent(s)), c => c.charCodeAt(0));
 const bitlen = bytes.length * 8;
 bytes.push(128); while(bytes.length % 64 !== 56) bytes.push(0);
 const hi = Math.floor(bitlen / 4294967296), lo = bitlen >>> 0;
 for(let i=3;i>=0;i--)bytes.push((hi >>> (i*8)) & 255);
 for(let i=3;i>=0;i--)bytes.push((lo >>> (i*8)) & 255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const ro=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let p=0;p<bytes.length;p+=64){
  const W=new Array(64);
  for(let i=0;i<16;i++){const j=p+i*4;W[i]=(bytes[j]<<24)|(bytes[j+1]<<16)|(bytes[j+2]<<8)|bytes[j+3];}
  for(let i=16;i<64;i++){const a=W[i-15],b=W[i-2];W[i]=(W[i-16]+(ro(a,7)^ro(a,18)^(a>>>3))+W[i-7]+(ro(b,17)^ro(b,19)^(b>>>10)))|0;}
  let [a,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^(~e&g))+K[i]+W[i])|0;const t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}
  [a,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
const sha=sha256;
function encode(x, seen = new Set()) {
  if (x === null || typeof x === 'string' || typeof x === 'boolean') return x;
  if (x === undefined) return ['undefined'];
  if (typeof x === 'number') {
    if (Object.is(x, -0)) return ['number', '-0'];
    if (!Number.isFinite(x)) return ['number', String(x)];
    return x;
  }
  assert(typeof x === 'object' && !seen.has(x), 'unsupported or cyclic stored value');
  assert(Object.getOwnPropertySymbols(x).length === 0, 'symbol property');
  seen.add(x);
  let out;
  if (Array.isArray(x)) {
    assert(Object.getPrototypeOf(x) === Array.prototype, 'custom array');
    for (const k of Object.getOwnPropertyNames(x)) {
      if (k === 'length') continue;
      const d = Object.getOwnPropertyDescriptor(x, k);
      assert(/^(0|[1-9][0-9]*)$/.test(k) && Number(k) < x.length && String(Number(k)) === k &&
        own(d, 'value') && d.enumerable, 'nonstandard array property');
    }
    const cells = [];
    for (let i = 0; i < x.length; i++) cells.push(own(x, i) ? encode(x[i], seen) : ['hole']);
    out = ['array', cells];
  } else {
    assert(plain(x), 'custom object');
    out = ['object', Object.getPrototypeOf(x) === null ? 0 : 1, Object.getOwnPropertyNames(x).map(k => {
      const d = Object.getOwnPropertyDescriptor(x, k);
      assert(own(d, 'value') && d.enumerable, 'accessor or hidden property');
      return [k, encode(d.value, seen)];
    })];
  }
  seen.delete(x); return out;
}
function decode(x) {
  if (x === null || typeof x === 'string' || typeof x === 'boolean') return x;
  if (typeof x === 'number') { assert(Number.isFinite(x), 'invalid JSON number'); return x; }
  assert(Array.isArray(x), 'invalid tagged value');
  if (x[0] === 'undefined' && x.length === 1) return undefined;
  if (x[0] === 'number' && x.length === 2) {
    const n = { '-0': -0, NaN: NaN, Infinity: Infinity, '-Infinity': -Infinity };
    assert(typeof x[1] === 'string' && own(n, x[1]), 'invalid number tag'); return n[x[1]];
  }
  if (x[0] === 'array' && x.length === 2 && Array.isArray(x[1])) {
    const a = new Array(x[1].length);
    x[1].forEach((v, i) => { if (!(Array.isArray(v) && v.length === 1 && v[0] === 'hole')) a[i] = decode(v); });
    return a;
  }
  assert(x[0] === 'object' && x.length === 3 && [0, 1].includes(x[1]) && Array.isArray(x[2]), 'invalid object tag');
  const o = x[1] === 0 ? Object.create(null) : {};
  for (const e of x[2]) {
    assert(Array.isArray(e) && e.length === 2 && typeof e[0] === 'string' && !own(o, e[0]), 'invalid property');
    Object.defineProperty(o, e[0], { value: decode(e[1]), enumerable: true, writable: true, configurable: true });
  }
  return o;
}

const clone=x=>decode(encode(x));
const valueHash=x=>sha(canonical(encode(x))),equal=(a,b)=>canonical(encode(a))===canonical(encode(b));

function keys(offset,ordinal){
 assert([0,2].includes(offset)&&Number.isSafeInteger(ordinal)&&ordinal>=1,"Exact offset and positive ordinal");
 return {state:PREFIX+"state"+offset,cursor:PREFIX+"compact"+offset,result:PREFIX+"result"+offset,candidate:PREFIX+"candidate"+offset,
 intent:CLOUD+"private_intent",attempt:CLOUD+"private_attempt",receipt:CLOUD+"private_receipt"};
}
function binding(s,key){return s.has(key)?{present:true,json_sha256:sha(canonical(s.load(key))),lossless_sha256:valueHash(s.load(key))}:{present:false};}
function reference(r){
 assert(plain(r)&&r.repository===REPO&&/^[a-f0-9]{40}$/.test(r.commit||"")&&typeof r.path==="string"&&r.path.startsWith("research/checkpoints/")&&!r.path.split("/").includes("..")&&isHash(r.sha256),"Exact immutable external reference");
 return r;
}
async function externalJson(r,compact=false){
 reference(r);
 const out=await T.mcp__codex_apps__github_fetch_file({repository_full_name:REPO,ref:r.commit,path:r.path});
 assert(!out.isError&&typeof out.structuredContent?.content==="string","External record read failed");
 const text=out.structuredContent.content;assert(sha(text)===r.sha256,"External record byte pin");
 const value=JSON.parse(text);if(compact)assert(canonical(value)===text,"Exact canonical external record");
 return {text,value,sha256:r.sha256};
}
function putNew(key,value){
 assert(key.startsWith(CLOUD)&&hostLoad(key)===undefined,"Create-only isolated cloud record");
 const text=canonical(value);hostStore(key,text);assert(hostLoad(key)===text,"Cloud record exact readback");
 return {key,sha256:sha(text),text};
}
function readLocal(key){
 assert(key.startsWith(CLOUD),"Isolated cloud namespace");const text=hostLoad(key);
 assert(typeof text==="string","Missing isolated cloud record");return {text,value:JSON.parse(text),sha256:sha(text)};
}
function pack(values,controlFileTexts,preservation){
 assert(plain(values)&&plain(controlFileTexts)&&plain(preservation),"Explicit complete data-only input package");
 const record_texts={},record_pins={},control_file_pins={};
 for(const key of Object.keys(values).sort()){
  assert(key.startsWith("p196_")&&!key.startsWith(CLOUD),"Runtime baseline key");
  const value=values[key],payload=encode(value),record={schema:"p196-cloud-v18-input-record-v1",key,payload_sha256:sha(canonical(payload)),payload};
  const text=canonical(record);record_texts[key]=text;
  record_pins[key]={record_sha256:sha(text),payload_sha256:record.payload_sha256,json_sha256:sha(canonical(value))};
  if(typeof value==="string")record_pins[key].string_sha256=sha(value);
 }
 for(const key of Object.keys(controlFileTexts).sort()){
  assert(/^v18_[a-z0-9_]+\.(claim|outcome)\.json$/.test(key),"Exact original control file name");
  const text=controlFileTexts[key];assert(typeof text==="string"&&canonical(JSON.parse(text))===text,"Original canonical control bytes");
  control_file_pins[key]={sha256:sha(text)};
 }
 const manifest={schema:"p196-cloud-v18-input-manifest-v1",record_count:Object.keys(record_pins).length,record_pins,control_file_pins,preservation};
 const manifestText=canonical(manifest),packageKey=CLOUD+"input_"+sha(manifestText);
 return {package_key:packageKey,input_manifest_text:manifestText,input_manifest_sha256:sha(manifestText),
 package:{schema:"p196-cloud-v18-input-package-v1",record_texts,control_file_texts:clone(controlFileTexts)}};
}
function virtualStore(pkg,manifest){
 assert(pkg?.schema==="p196-cloud-v18-input-package-v1"&&manifest?.schema==="p196-cloud-v18-input-manifest-v1","Exact isolated package schemas");
 assert(equal(Object.keys(pkg.record_texts).sort(),Object.keys(manifest.record_pins).sort())&&manifest.record_count===Object.keys(pkg.record_texts).length,"Complete frozen runtime inventory");
 assert(equal(Object.keys(pkg.control_file_texts).sort(),Object.keys(manifest.control_file_pins).sort()),"Complete original control-file inventory");
 const originals={},overlay={};
 for(const key of Object.keys(pkg.record_texts)){
  assert(key.startsWith("p196_")&&!key.startsWith(CLOUD),"Baseline key separation");
  const text=pkg.record_texts[key],pin=manifest.record_pins[key];assert(typeof text==="string"&&sha(text)===pin.record_sha256,"Original input record hash");
  const r=JSON.parse(text);assert(canonical(r)===text&&r.schema==="p196-cloud-v18-input-record-v1"&&r.key===key&&r.payload_sha256===sha(canonical(r.payload))&&r.payload_sha256===pin.payload_sha256,"Original input record identity");
  const value=decode(r.payload);assert(sha(canonical(value))===pin.json_sha256,"Original input JSON binding");
  if(own(pin,"string_sha256"))assert(typeof value==="string"&&sha(value)===pin.string_sha256,"Original string source binding");
  originals[key]=text;
 }
 const record=key=>JSON.parse(own(overlay,key)?overlay[key]:originals[key]);
 const s={has:key=>own(overlay,key)||own(originals,key),
 load:key=>own(overlay,key)||own(originals,key)?decode(record(key).payload):undefined,
 keys:()=>[...new Set([...Object.keys(originals),...Object.keys(overlay)])],
 store:(key,value)=>{const payload=encode(value);overlay[key]=canonical({schema:"p196-cloud-v18-input-record-v1",key,payload_sha256:sha(canonical(payload)),payload});}};
 function controlFile(name){
  const text=pkg.control_file_texts[name],pin=manifest.control_file_pins[name];
  assert(pin&&typeof text==="string"&&sha(text)===pin.sha256,"Exact immutable original control file");
  const value=JSON.parse(text);assert(canonical(value)===text,"Canonical original control file");
  return {text,value,sha256:pin.sha256};
 }
 return {s,controlFile,originals,overlay};
}
const CONTROL_DEFS={
 migration0:{result:PREFIX+"migration_control_0",attempt:"p196_native_v18_migration_attempt_0",file:"v18_migration_0",offset:0,kind:"migration",legacy:true,controller:"28b25ef6ad2ed994187a10a4191333c8431f0884aaa2126eb63a2cfbcf4aea97",worker:"ef7f861317394e0230fc8937978de3df610542c1f1c1f709c7fe2c6daa2769b0"},
 restore0:{result:PREFIX+"restore_sequence01_control_0",attempt:"p196_native_v18_restore_sequence01_aggregate_attempt_0",file:"v18_restore_sequence01_aggregate_0",offset:0,stage:"aggregate",family:"restore",profile:"sequential-one-model-v1",controller:"b6e5bd2644531e78040491a2af77891498abac228041af7dacebc7d0a4e84613",worker:"b0bc35cd81e9b4a1ed624d37cd40165b810dfdf6593ae6bf3689384ac778a51e"},
 migration2:{result:PREFIX+"migration_control_2",attempt:"p196_native_v18_migration_sequence01_migrate_attempt_2",file:"v18_migration_sequence01_migrate_2",offset:2,stage:"migrate",family:"migration",profile:"sequential-one-model-migration-v1",controller:"85c5c3c95abd8f26883b8fd3d1d7380bd9c1542c088a71c3b104afd7d925a423",worker:"2320f805f544ed26cb5c0ac0bed131100f68e223b1bb79d2044caac3e2583210"},
 restore2:{result:PREFIX+"restore_sequence01_control_2",attempt:"p196_native_v18_restore_sequence01_aggregate_attempt_2",file:"v18_restore_sequence01_aggregate_2",offset:2,stage:"aggregate",family:"restore",profile:"sequential-one-model-v1",controller:"b6e5bd2644531e78040491a2af77891498abac228041af7dacebc7d0a4e84613",worker:"b0bc35cd81e9b4a1ed624d37cd40165b810dfdf6593ae6bf3689384ac778a51e"}
};
function verifyControls(s,controlFile){
 const out={};
 for(const [name,d] of Object.entries(CONTROL_DEFS)){
  assert(s.has(d.result)&&s.has(d.attempt),"Missing actual control "+name);
  const c=controlFile(d.file+".claim.json"),o=controlFile(d.file+".outcome.json");
  const claim=c.value,outcome=o.value,attempt=s.load(d.attempt),r=s.load(d.result),resultSha=sha(canonical(r));
  assert(claim.status==="CLAIMED_NEVER_AUTO_RETRY"&&claim.offset===d.offset&&claim.controller_sha256===d.controller&&claim.factory_sha256===FACTORY_SHA&&claim.bootstrap_sha256===BOOTSTRAP_SHA,"Exact control claim "+name);
  assert(outcome.status==="COMPLETED_NOT_ACTIVATED"&&outcome.offset===d.offset&&outcome.result_sha256===resultSha&&attempt.status==="COMPLETED"&&attempt.result_sha256===resultSha,"Actual completed control "+name);
  for(const key of Object.keys(claim))if(key!=="status")assert(equal(attempt[key],claim[key]),"Attempt retains its exact original claim "+name+"."+key);
  if(d.legacy){
   assert(claim.schema==="p196-native-v18-control-claim-v1"&&claim.kind===d.kind&&claim.executor_sha256===d.worker,"Legacy migration0 claim");
   assert(outcome.schema==="p196-native-v18-control-outcome-v1"&&outcome.kind===d.kind&&attempt.executor_sha256===d.worker,"Legacy migration0 outcome");
  }else{
   assert(claim.schema==="p196-native-v18-sequential-"+d.family+"-claim-v1"&&claim.profile===d.profile&&claim.stage===d.stage&&claim.worker_sha256===d.worker,"Sequential claim "+name);
   assert(outcome.schema==="p196-native-v18-sequential-"+d.family+"-outcome-v1"&&outcome.profile===d.profile&&outcome.stage===d.stage&&outcome.claim_sha256===c.sha256&&attempt.claim_sha256===c.sha256,"Sequential outcome "+name);
   assert(r.profile===d.profile&&r.stage===d.stage&&r.offset===d.offset&&r.new_search_decisions===0&&r.production_activated===false&&r.right_witness_constructed===false&&r.goal_id===GOAL,"Inactive qualified control "+name);
  }
  if(name.startsWith("migration")){
   assert(r.status==="V18_ORIGINAL_COMPATIBLE17413_GOAL_MIGRATION_CONTROL_ONLY_INACTIVE"&&r.separate_parent_full_compact_validation===true,"Migration qualification "+name);
   assert(r.full?.driver_schema===DRIVER_SCHEMA&&r.packet?.driver_schema===DRIVER_SCHEMA&&r.cursor_sha256===sha(canonical(r.packet))&&r.full.stats.decisions===r.packet.stats.decisions,"Exact migration target "+name);
  }else{
   const m=s.load(PREFIX+"migration_control_"+d.offset);
   assert(r.status==="PASS_ACTUAL_MAPPING_MIGRATION_FULL_COMPACT_WIRE_UNDO"&&r.model_instances_created===0&&r.input_full_sha256===sha(canonical(m.full))&&r.input_cursor_sha256===sha(canonical(m.packet)),"Same-target restore qualification "+name);
   assert(r.source_cursor_sha256===m.source_cursor_sha256&&r.target_cursor_sha256===m.cursor_sha256&&r.domain_count===26221&&r.factor_count===18582&&r.full_failure_checked===true&&r.wire_roundtrip_checked===true,"Complete physical restore "+name);
   assert(Array.isArray(r.temporary_controls)&&equal(r.temporary_controls.map(x=>x.phase),[0,76,152])&&r.temporary_controls.every(x=>x.all_domains_and_supports_restored===true),"All three undo roots "+name);
   assert(r.stage_receipts?.full?.prior_worker_exited===true&&r.stage_receipts?.compact?.prior_worker_exited===true&&equal(r.stage_receipts,claim.prerequisite_stage_receipts),"Exact completed stage receipts "+name);
  }
  out[name]={result_key:d.result,result_sha256:resultSha,attempt_sha256:sha(canonical(attempt)),claim_sha256:c.sha256,outcome_sha256:o.sha256,controller_sha256:d.controller,worker_sha256:d.worker};
 }
 return out;
}

function dataSnapshot(x,o){
 const mutable=new Set([x.k.state,x.k.cursor,x.k.result,x.k.candidate,CHECKPOINT_KEY]),metadata=new Set([x.k.intent,x.k.attempt,x.k.receipt]);
 const protectedValues={},sourceHashes={};
 for(const key of x.s.keys().sort()){
  if(mutable.has(key)||metadata.has(key))continue;
  const value=x.s.load(key);protectedValues[key]=valueHash(value);
  if(typeof value==="string")sourceHashes[key]=sha(value);
 }
 const other=keys(o.offset===0?2:0,o.ordinal);
 return {input_bindings:{checkpoint:binding(x.s,CHECKPOINT_KEY),full:binding(x.s,x.k.state),cursor:binding(x.s,x.k.cursor),result:binding(x.s,x.k.result),candidate:binding(x.s,x.k.candidate)},
 other_offset_bindings:{offset:o.offset===0?2:0,full:binding(x.s,other.state),cursor:binding(x.s,other.cursor),result:binding(x.s,other.result),candidate:binding(x.s,other.candidate)},
 source_hashes:sourceHashes,protected_store_sha256:sha(canonical(protectedValues)),protected_value_count:Object.keys(protectedValues).length,protectedValues};
}
function typedActive(x,o){
 const cp=x.s.load(CHECKPOINT_KEY),full=x.s.load(x.k.state),cursor=x.s.load(x.k.cursor),result=x.s.load(x.k.result);
 assert(cp?.active_engine===ENGINE&&cp.active_driver?.goal_id===GOAL&&cp.active_driver.schema===DRIVER_SCHEMA,"Typed V18 activation required");
 assert(cp.active_driver.source_sha256===DRIVER_SHA&&cp.active_driver.wire_source_sha256===WIRE_SHA&&cp.active_driver.factory_source_sha256===FACTORY_SHA,"Exact active driver/wire/factory");
 const holds=cp.absorbed_word_layer?.production_holds?.offsets;
 assert(Array.isArray(holds)&&holds.length===0,"All source/control/search holds must be cleared");
 assert(equal(Object.keys(cp.inputs||{}),["0","2"]),"Complete two-offset checkpoint required");
 assert(full?.driver_schema===DRIVER_SCHEMA&&cursor?.driver_schema===DRIVER_SCHEMA&&result?.goal_id===GOAL,"Exact typed selected state and cursor");
 const decisions=result.total_including_inherited;
 assert(Number.isSafeInteger(decisions)&&decisions>=0&&full.stats?.decisions===decisions&&cursor.stats?.decisions===decisions,"Reconciled complete full/cursor/result counters required");
 assert(!["EXHAUSTED_COMPUTATIONAL_ONLY","CANDIDATE_PENDING_LEAN"].includes(result.status)&&!x.s.has(x.k.candidate),"No exhausted or candidate batch may be reselected");
 assert(equal(cp.inputs[o.offset].result,result)&&equal(cp.inputs[o.offset].cursor,cursor),"Checkpoint contains exact selected complete result and cursor");
 for(const key of ["originalCompatibleProof","originalCompatibleBinding","originalCompatibleDriverBinding"])assert(equal(full[key],cursor[key])&&full[key]!==undefined,"All V18 proof/binding fields retained");
 assert(full.originalCompatibleBinding.goal_id===GOAL&&full.originalCompatibleDriverBinding.goal_id===GOAL,"Selected packet goal binding");
 const other=o.offset===0?2:0,ok=keys(other,o.ordinal),of=x.s.load(ok.state),oc=x.s.load(ok.cursor),orr=x.s.load(ok.result);
 assert(of?.driver_schema===DRIVER_SCHEMA&&oc?.driver_schema===DRIVER_SCHEMA&&orr?.goal_id===GOAL&&of.stats?.decisions===oc.stats?.decisions&&oc.stats?.decisions===orr.total_including_inherited&&equal(cp.inputs[other].cursor,oc)&&equal(cp.inputs[other].result,orr),"Other offset remains completely typed and reconciled");
 return {cp,full,cursor,result,decisions};
}
function sourcePins(x,intent){
 assert(typeof intent.runner_source_key==="string"&&intent.runner_source_key.length>0&&typeof intent.publisher_source_key==="string"&&intent.publisher_source_key.length>0&&intent.runner_source_key!==intent.publisher_source_key,"Existing exact runner and publisher source keys");
 assert(new Set([FACTORY_KEY,PREFIX+"driver_source",PREFIX+"wire_source",intent.runner_source_key,intent.publisher_source_key]).size===5,"Distinct source-key namespaces");
 const pins={[FACTORY_KEY]:FACTORY_SHA,[PREFIX+"driver_source"]:DRIVER_SHA,[PREFIX+"wire_source"]:WIRE_SHA,[intent.runner_source_key]:RUNNER_SHA,[intent.publisher_source_key]:PUBLISHER_SHA};
 for(const [key,pin] of Object.entries(pins)){const source=x.s.load(key);assert(typeof source==="string"&&sha(source)===pin,"Installed exact source "+key);}
 return {pins,runner:x.s.load(intent.runner_source_key)};
}

function completeBindings(s){
 const out={checkpoint:binding(s,CHECKPOINT_KEY),offsets:{}};
 for(const off of [0,2]){const k=keys(off,1);out.offsets[off]={full:binding(s,k.state),cursor:binding(s,k.cursor),result:binding(s,k.result),candidate:binding(s,k.candidate)};}
 return out;
}
function inspectData(pkg,manifest,offset,runnerSourceKey,publisherSourceKey){
 const x=virtualStore(pkg,manifest);x.k=keys(offset,1);
 const typed=typedActive(x,{offset}),sources=sourcePins(x,{runner_source_key:runnerSourceKey,publisher_source_key:publisherSourceKey});
 const controls=verifyControls(x.s,x.controlFile),snapshot=dataSnapshot(x,{offset});
 return {status:"DATA_ONLY_VALIDATION_NO_MODEL",input_bindings:snapshot.input_bindings,other_offset_bindings:snapshot.other_offset_bindings,
 source_hashes:snapshot.source_hashes,protected_store_sha256:snapshot.protected_store_sha256,protected_value_count:snapshot.protected_value_count,
 control_bindings:controls,complete_runtime_bindings:completeBindings(x.s),initial_decisions:typed.decisions,
 runtime_sources:sources.pins,models_created:0,runner_invocations:0,raw_queries:0};
}
async function prepare(request){
 assert(plain(request)&&plain(request.intent),"Exact external intent request");
 const ir=await externalJson(request.intent,true),i=ir.value;
 assert(i.schema==="p196-cloud-v18-intent-v1"&&i.status==="PREPARED_NOT_INVOKED","Frozen first-only intent");
 const k=keys(i.offset,i.ordinal);
 assert(Number.isInteger(i.budget?.milliseconds)&&i.budget.milliseconds>=1&&i.budget.milliseconds<=55000&&Number.isInteger(i.budget.max_decisions)&&i.budget.max_decisions>=1&&i.budget.max_decisions<=10000,"Unchanged bounded runner budget");
 const packageKey=CLOUD+"input_"+reference(i.input_manifest).sha256;
 assert(request.package_key===packageKey,"Isolated package bound to exact manifest");
 const sourceRef=reference(i.executor_source);
 const sr=await T.mcp__codex_apps__github_fetch_file({repository_full_name:REPO,ref:sourceRef.commit,path:sourceRef.path});
 const source=sr.structuredContent?.content;
 assert(!sr.isError&&typeof source==="string"&&sha(source)===sourceRef.sha256&&source===Function.prototype.toString.call(makeCloudV18Continuation)+"\n","Exact frozen executed wrapper source");
 const [mr,ar,cr,actr]=await Promise.all([externalJson(i.input_manifest),externalJson(i.authority_handoff),externalJson(i.checkpoint_reference),externalJson(i.activation_record)]);
 const authority=ar.value;
 assert(authority.schema==="p196-cloud-v18-no-native-run-handoff-v1"&&authority.status==="CLOUD_OVERLAY_AUTHORIZED_NATIVE_RUN_FORBIDDEN","Explicit separate cloud authority");
 assert(authority.native_production_runner_invocations===0&&authority.native_run_forbidden===true&&authority.native_reenable_requires_reconciliation===true,"No native production run or concurrent authority");
 assert(authority.serialized_by==="root"&&authority.no_competing_cloud_invocations===true,"Sole serialized root authority required");
 const preservation=mr.value.preservation;
 assert(preservation?.schema==="p196-cloud-v18-preservation-v1"&&preservation.status==="COMPLETE_BASELINE_EXTERNALLY_PRESERVED"&&preservation.input_inventory_complete===true&&preservation.native_metadata_unknown_preserved===true&&Array.isArray(preservation.immutable_sources)&&preservation.immutable_sources.length>0,"Complete external baseline/source/proof preservation");
 for(const r of preservation.immutable_sources)reference(r);
 assert(authority.native_metadata_intent_state==="UNKNOWN_NO_ABSENCE_INFERRED"||authority.native_metadata_intent_state==="OBSERVED_METADATA_ONLY_NO_RUN","Preserved native metadata uncertainty");
 assert(equal(authority.checkpoint_reference,i.checkpoint_reference)&&equal(authority.input_manifest,i.input_manifest)&&authority.runner_sha256===RUNNER_SHA&&authority.factory_sha256===FACTORY_SHA,"Authority binds exact complete current inputs");
 const pkg=hostLoad(packageKey);assert(pkg!==undefined,"Prepared isolated input package required");
 const x=virtualStore(clone(pkg),mr.value);x.k=k;
 const typed=typedActive(x,i),sources=sourcePins(x,i),controls=verifyControls(x.s,x.controlFile),snapshot=dataSnapshot(x,i);
 assert(equal(typed.cp,cr.value),"Whole authoritative checkpoint preserved byte-for-value");
 const activation=x.s.load("p196_native_v18_data_activation_completed");
 assert(activation?.status==="COMPLETED_DATA_ONLY_ACTIVATION"&&activation.models_created===0&&activation.new_search_decisions===0&&activation.raw_queries===0,"Completed data-only activation required");
 assert(equal(activation,actr.value)&&sha(canonical(activation))===i.activation_record.sha256,"Exact original activation binding");
 assert(equal(i.input_bindings,snapshot.input_bindings)&&equal(i.other_offset_bindings,snapshot.other_offset_bindings),"All exact prepared inputs");
 assert(equal(i.source_hashes,snapshot.source_hashes)&&i.protected_store_sha256===snapshot.protected_store_sha256&&i.protected_value_count===snapshot.protected_value_count,"Complete frozen source/proof inventory");
 assert(equal(i.control_bindings,controls)&&equal(authority.control_bindings,controls),"All four completed actual controls reused");
 const all=completeBindings(x.s);
 assert(equal(authority.physical_bindings,all.offsets),"Exact six physical values and candidate state");
 let previous=null;
 if(i.previous_cloud_outcome===null){
  assert(i.ordinal===1,"First cloud ordinal");
  for(const off of [0,2]){
   const m=x.s.load(PREFIX+"migration_control_"+off),ok=keys(off,1);
   assert(equal(x.s.load(ok.state),m.full)&&equal(x.s.load(ok.cursor),m.packet),"First cloud physical states are unchanged accepted migration targets");
  }
 }else{
  previous=(await externalJson(i.previous_cloud_outcome)).value;
  assert(previous.schema==="p196-cloud-v18-external-outcome-v1"&&previous.status==="COMPLETED"&&previous.ordinal+1===i.ordinal&&previous.goal_id===GOAL&&previous.runner_sha256===RUNNER_SHA&&previous.factory_sha256===FACTORY_SHA,"Exact completed prior cloud batch");
  assert(equal(previous.complete_runtime_bindings.offsets,all.offsets),"Continue only actual saved physical frontiers");
  assert(equal(authority.previous_cloud_outcome,i.previous_cloud_outcome),"Explicit current checkpoint metadata handoff");
 }
 const ns=CLOUD+"run_"+ar.sha256+"_"+i.ordinal+"/";
 for(const name of ["claim","attempt","terminal","external_outcome"])assert(hostLoad(ns+name)===undefined,"Existing isolated invocation forbids repetition");
 const frontier=sha(canonical({goal_id:GOAL,runner_sha256:RUNNER_SHA,factory_sha256:FACTORY_SHA,offset:i.offset,full:snapshot.input_bindings.full.lossless_sha256,cursor:snapshot.input_bindings.cursor.lossless_sha256}));
 return {request,intent:i,intent_sha256:ir.sha256,authority,authority_sha256:ar.sha256,input_manifest:mr.value,x,typed,sources,controls,snapshot,all,previous,ns,frontier,input_package_sha256:valueHash(pkg)};
}
async function inspect(request){
 const v=await prepare(request);
 return {status:"DATA_ONLY_READY_NOT_CLAIMED_NOT_INVOKED",ordinal:v.intent.ordinal,offset:v.intent.offset,frontier:v.frontier,namespace:v.ns,
 complete_runtime_bindings:v.all,control_bindings:v.controls,source_hashes:v.snapshot.source_hashes,runner_invocations:0,models_created:0,raw_queries:0};
}

function toolText(r){return typeof r?.structuredContent?.content==="string"?r.structuredContent.content:(r?.content||[]).filter(x=>x.type==="text").map(x=>x.text).join("\n");}
async function requireAbsentBranch(name){
 assert(name.startsWith("maintenance/13b-cloud-v18-"),"Isolated metadata branch only");
 const r=await T.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+REPO+"/git/matching-refs/heads/"+name});
 assert(!r.isError,"Remote claim absence is unobserved");
 const refs=JSON.parse(toolText(r));assert(Array.isArray(refs)&&refs.length===0,"Existing remote claim or conflicting prefix forbids evaluation");
}
async function exactBranch(name,commit){
 await requireAbsentBranch(name);
 const r=await T.mcp__codex_apps__github_create_branch({repository_full_name:REPO,branch_name:name,sha:commit});
 assert(!r.isError&&r.structuredContent?.branch===name,"Single isolated branch creation failed or unknown");
 const b=await T.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+REPO+"/git/ref/heads/"+name});
 assert(!b.isError,"Created branch readback unavailable");
 const j=JSON.parse(toolText(b));assert(j.ref==="refs/heads/"+name&&j.object?.sha===commit,"Exact permanent remote claim readback");
 return {name,commit};
}
async function metadataCommit(parent,path,value){
 assert(/^[a-f0-9]{40}$/.test(parent)&&path.startsWith("research/checkpoints/13b-cloud-v18-continuation/runtime/"),"Isolated immutable metadata commit");
 const text=canonical(value);
 const t=await T.mcp__codex_apps__github_create_tree({repository_full_name:REPO,base_tree_sha:null,tree_elements:[{path,mode:"100644",type:"blob",content:text}]});
 assert(!t.isError&&/^[a-f0-9]{40}$/.test(t.structuredContent?.sha||""),"Metadata tree creation failed or unknown");
 const c=await T.mcp__codex_apps__github_create_commit({repository_full_name:REPO,parent_sha:parent,tree_sha:t.structuredContent.sha,message:"Preserve isolated cloud V18 continuation metadata"});
 assert(!c.isError&&/^[a-f0-9]{40}$/.test(c.structuredContent?.sha||""),"Metadata commit creation failed or unknown");
 const ref={repository:REPO,commit:c.structuredContent.sha,path,sha256:sha(text)};
 const check=await externalJson(ref,true);assert(check.text===text,"Metadata exact readback");
 return ref;
}
async function claim(v){
 const i=v.intent,frontierBranch="maintenance/13b-cloud-v18-frontier/"+v.frontier;
 const ordinalBranch="maintenance/13b-cloud-v18-ordinal/"+v.authority_sha256+"/"+i.ordinal;
 await requireAbsentBranch(frontierBranch);await requireAbsentBranch(ordinalBranch);
 const record={schema:"p196-cloud-v18-claim-v1",status:"CLAIMED_NEVER_AUTO_RETRY",ordinal:i.ordinal,offset:i.offset,
 claimed_at_utc:new Date().toISOString(),goal_id:GOAL,active_engine:ENGINE,executor_source:i.executor_source,
 runner_sha256:RUNNER_SHA,factory_sha256:FACTORY_SHA,publisher_sha256:PUBLISHER_SHA,
 external_intent:v.request.intent,authority_handoff:i.authority_handoff,input_manifest:i.input_manifest,
 checkpoint_reference:i.checkpoint_reference,activation_record:i.activation_record,budget:i.budget,
 frontier:v.frontier,initial_bindings:v.all,control_bindings:v.controls,
 protected_store_sha256:v.snapshot.protected_store_sha256,source_hashes_sha256:sha(canonical(v.snapshot.source_hashes)),
 native_metadata_intent_state:v.authority.native_metadata_intent_state,native_run_forbidden:true,
 serialized_by:"root",no_automatic_retry:true,
 interruption_boundary:"If runtime replacement loses local progress before external publication, outcome is UNKNOWN_NO_RETRY. This claim and physical frontier must never be evaluated again."};
 const path="research/checkpoints/13b-cloud-v18-continuation/runtime/claims/"+v.authority_sha256+"_"+i.ordinal+".json";
 const ref=await metadataCommit(i.authority_handoff.commit,path,record);
 await exactBranch(frontierBranch,ref.commit);await exactBranch(ordinalBranch,ref.commit);
 const local=putNew(v.ns+"claim",{...record,remote_reference:ref,frontier_branch:frontierBranch,ordinal_branch:ordinalBranch});
 return {record,reference:ref,sha256:sha(canonical(record)),local,frontier_branch:frontierBranch,ordinal_branch:ordinalBranch};
}
function splitText(text){
 assert(typeof text==="string","Exact UTF-8 text");
 const parts=[];for(let start=0;start<text.length;){
  let end=Math.min(start+200000,text.length);
  if(end<text.length&&/[\uD800-\uDBFF]/.test(text[end-1]))end--;
  assert(end>start,"Nonempty text part");parts.push(text.slice(start,end));start=end;
 }
 return parts;
}
async function preserveText(ns,label,text){
 assert(/^[a-z0-9_.-]+$/.test(label),"Exact publication label");
 const parts=splitText(text),refs=[];
 for(let n=0;n<parts.length;n++){
  const part=parts[n],digest=sha(part),key=ns+"published_blob/"+label+"/"+n;
  if(hostLoad(key)!==undefined){
   const saved=readLocal(key).value;
   assert(saved.sha256===digest&&saved.part===n&&saved.parts===parts.length,"Same data-only publication continuation");
   refs.push(saved);continue;
  }
  const r=await T.mcp__codex_apps__github_create_blob({repository_full_name:REPO,content:part,encoding:"utf-8"});
  const blob=r.structuredContent?.sha;assert(!r.isError&&/^[a-f0-9]{40}$/.test(blob||""),"Original progress blob publication failed or unknown");
  const check=await T.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+REPO+"/git/blobs/"+blob});
  assert(!check.isError&&toolText(check)===part,"Published progress blob exact readback");
  const item={repository:REPO,blob,part:n,parts:parts.length,sha256:digest,utf8_bytes:unescape(encodeURIComponent(part)).length};
  putNew(key,item);refs.push(item);
 }
 assert(refs.length===parts.length,"All exact publication parts retained");
 return {sha256:sha(text),utf8_bytes:unescape(encodeURIComponent(text)).length,parts:refs};
}
async function publishSaved(namespace){
 assert(typeof namespace==="string"&&namespace.startsWith(CLOUD+"run_")&&namespace.endsWith("/"),"Exact isolated completed invocation");
 if(hostLoad(namespace+"external_outcome")!==undefined)return readLocal(namespace+"external_outcome").value;
 const localClaim=readLocal(namespace+"claim"),localTerminal=readLocal(namespace+"terminal");
 const c=localClaim.value,t=localTerminal.value;
 assert(["COMPLETED_LOCAL","ERROR_LOCAL_NO_RETRY"].includes(t.status),"Only an actual terminal record may be published");
 const {remote_reference,frontier_branch,ordinal_branch,...originalClaim}=c;
 assert(sha(canonical(originalClaim))===t.claim_sha256&&remote_reference.sha256===t.claim_sha256,"Exact local and permanent claim binding");
 assert(t.highest_recorded_sequence===t.progress_entries.length&&Number.isSafeInteger(t.highest_recorded_sequence)&&t.highest_recorded_sequence>=0&&t.highest_attempted_sequence>=t.highest_recorded_sequence&&t.highest_attempted_sequence<=t.highest_recorded_sequence+1,"Exact recorded prefix and attempted tail");
 let tail=null;const progress=[];
 for(let seq=1;seq<=t.highest_recorded_sequence;seq++){
  const base=namespace+"progress/"+String(seq).padStart(8,"0"),entry=readLocal(base+".entry");
  const e=entry.value;
  assert(canonical(e)===entry.text&&e.sequence===seq&&e.claim_sha256===t.claim_sha256&&e.previous_entry_sha256===tail&&t.progress_entries[seq-1].entry_sha256===entry.sha256,"Complete append-only progress chain");
  const preserved=await preserveText(namespace,"entry_"+seq,entry.text);
  let committed=null;
  if(hostLoad(base+".committed")!==undefined){
   const cr=readLocal(base+".committed"),cv=cr.value;
   assert(cv.claim_sha256===t.claim_sha256&&cv.sequence===seq&&cv.entry_sha256===entry.sha256,"Exact committed overlay marker");
   committed=await preserveText(namespace,"committed_"+seq,cr.text);
  }
  progress.push({sequence:seq,kind:e.kind,key:e.key,entry:preserved,committed});
  tail=entry.sha256;
 }
 assert(t.progress_chain_tail_sha256===tail,"Complete terminal progress tail");
 let unconfirmedTail=null;
 if(t.highest_attempted_sequence>t.highest_recorded_sequence){
  assert(t.status==="ERROR_LOCAL_NO_RETRY","Incomplete attempted record cannot be accepted");
  const seq=t.highest_attempted_sequence,key=namespace+"progress/"+String(seq).padStart(8,"0")+".entry",raw=hostLoad(key);
  assert(raw===undefined||typeof raw==="string","Unconfirmed tail text qualification");
  unconfirmedTail={sequence:seq,status:"NOT_CONFIRMED_BEFORE_ERROR",entry:raw===undefined?null:await preserveText(namespace,"unconfirmed_"+seq,raw)};
 }
 const terminal=await preserveText(namespace,"terminal",localTerminal.text);
 const outcome={schema:"p196-cloud-v18-external-outcome-v1",status:t.status==="COMPLETED_LOCAL"?"COMPLETED":"ERROR_NO_AUTOMATIC_RETRY",
 cloud_namespace:namespace,ordinal:t.ordinal,offset:t.offset,goal_id:GOAL,active_engine:ENGINE,runner_sha256:RUNNER_SHA,factory_sha256:FACTORY_SHA,publisher_sha256:PUBLISHER_SHA,
 permanent_claim:remote_reference,frontier_branch,ordinal_branch,claim_sha256:t.claim_sha256,
 external_intent:c.external_intent,authority_handoff:c.authority_handoff,input_manifest:c.input_manifest,
 checkpoint_reference:c.checkpoint_reference,activation_record:c.activation_record,
 actual_runner_invocations_started:t.actual_runner_invocations_started,actual_runner_invocations_completed:t.actual_runner_invocations_completed,
 actual_model_instances_created:"UNOBSERVED_UNMODIFIED_RUNNER",raw_query_invocations:0,
 complete_runtime_bindings:t.complete_runtime_bindings??null,latest_saved_cursor:t.latest_saved_cursor,
 initial_decisions:t.initial_decisions,total_decisions:t.total_decisions??null,new_decisions:t.new_decisions??null,
 terminal,progress,progress_count:progress.length,unconfirmed_tail:unconfirmedTail,highest_attempted_sequence:t.highest_attempted_sequence,progress_chain_tail_sha256:tail,
 original_globals_written:false,native_journal_written:false,public_publisher_invoked:false,native_run_forbidden:true,
 automatic_retry:false,finished_at_utc:t.finished_at_utc,
 recovery_requirement:t.status==="COMPLETED_LOCAL"?"Use these exact saved values under a fresh authoritative checkpoint handoff.":"Preserve all original entries and reconcile any partial cursor independently. Never repeat this claim, ordinal or physical frontier."};
 const path="research/checkpoints/13b-cloud-v18-continuation/runtime/outcomes/"+t.authority_sha256+"_"+t.ordinal+".json";
 const ref=await metadataCommit(remote_reference.commit,path,outcome);
 const branch="maintenance/13b-cloud-v18-outcome/"+t.authority_sha256+"/"+t.ordinal;
 await exactBranch(branch,ref.commit);
 const result={...outcome,external_reference:ref,outcome_branch:branch};
 putNew(namespace+"external_outcome",result);return result;
}

let invocationRequested=false;
async function run(request){
 assert(!invocationRequested,"One run request per wrapper instance; no automatic retry");
 invocationRequested=true;
 const v=await prepare(request),i=v.intent,x=v.x,initialCheckpoint=v.typed.cp,initialDecisions=v.typed.decisions;
 const claimed=await claim(v),claimSha=claimed.sha256;
 const allowed=new Set([x.k.state,x.k.cursor,x.k.result,x.k.candidate,CHECKPOINT_KEY]);
 let sequence=0,lastEntrySha=null,phase="SEARCH",lastCursorDecisions=initialDecisions,latestCursor=null;
 const entries=[],texts=[];
 let sourceEvaluationStarted=false,invocationsStarted=0,invocationsCompleted=0;
 let savedFull=null,savedCursor=null,savedResult=null,savedCheckpoint=null,savedCandidate=null;
 function recordEntry(kind,key,value){
  const n=++sequence,payload=encode(value),entry={schema:"p196-cloud-v18-progress-v1",claim_sha256:claimSha,ordinal:i.ordinal,offset:i.offset,
   sequence:n,kind,key,created_at_utc:new Date().toISOString(),previous_entry_sha256:lastEntrySha,
   json_sha256:sha(canonical(value)),lossless_sha256:sha(canonical(payload)),encoded_value:payload};
  const path=v.ns+"progress/"+String(n).padStart(8,"0")+".entry",stored=putNew(path,entry);
  const summary={sequence:n,kind,key,cloud_key:path,entry_sha256:stored.sha256,json_sha256:entry.json_sha256,lossless_sha256:entry.lossless_sha256};
  entries.push(summary);lastEntrySha=stored.sha256;return summary;
 }
 function exactPacket(value){
  assert(value?.driver_schema===DRIVER_SCHEMA&&Number.isSafeInteger(value.stats?.decisions)&&value.stats.decisions>=initialDecisions,"Typed bounded batch packet");
  for(const key of ["originalCompatibleProof","originalCompatibleBinding","originalCompatibleDriverBinding"])assert(equal(value[key],v.typed.cursor[key]),"Retained proof/binding "+key);
 }
 function runnerLoad(key){
  assert(typeof key==="string"&&key.length>0,"Exact store key");
  const value=x.s.load(key);
  if(own(v.snapshot.protectedValues,key))assert(valueHash(value)===v.snapshot.protectedValues[key],"Protected value changed before load "+key);
  else if(!allowed.has(key))assert(!x.s.has(key),"Unexpected or private transport metadata load "+key);
  return value;
 }
 function runnerStore(key,value){
  assert(allowed.has(key),"Runner write outside selected offset and complete checkpoint");
  let nextPhase=phase;
  if(key===x.k.state){
   assert(phase==="SEARCH"&&savedFull===null,"Single final full-state write after callbacks");exactPacket(value);
   assert(value.stats.decisions>=lastCursorDecisions,"Final full state cannot precede saved progress");nextPhase="FULL";
  }else if(key===x.k.cursor){
   assert(phase==="SEARCH"||phase==="FULL","Cursor write order");exactPacket(value);
   assert(value.stats.decisions>=lastCursorDecisions,"Saved callback cursor counters are monotone");
   if(phase==="FULL"){assert(value.stats.decisions===savedFull.stats.decisions,"Final full/cursor counter identity");nextPhase="CURSOR";}
  }else if(key===x.k.result){
   assert(phase==="CURSOR"&&savedResult===null&&value?.goal_id===GOAL&&value.right_witness_constructed===false,"Single typed final result");
   assert(value.total_including_inherited===savedCursor.stats.decisions&&value.total_including_inherited===savedFull.stats.decisions,"Complete result/full/cursor counters");
   assert(Number.isInteger(value.last_batch?.new_decisions)&&value.last_batch.new_decisions===value.total_including_inherited-initialDecisions&&value.last_batch.new_decisions>=0,"Actual bounded-batch decision delta");
   nextPhase="RESULT";
  }else if(key===CHECKPOINT_KEY){
   assert(phase==="RESULT"&&savedCheckpoint===null,"Single complete checkpoint after result");
   const expected={...initialCheckpoint,inputs:{...initialCheckpoint.inputs,[i.offset]:{...initialCheckpoint.inputs[i.offset],result:savedResult,cursor:savedCursor}}};
   assert(equal(value,expected),"Complete checkpoint may change only selected result and cursor");nextPhase="CHECKPOINT";
  }else{
   assert(phase==="CHECKPOINT"&&savedCandidate===null&&savedResult.status==="CANDIDATE_PENDING_LEAN","Only the actual pending candidate may be recorded");
   assert(value?.goal_id===GOAL&&value.candidate_scope==="LEFT_ROWS_PENDING_LEAN_AND_NONEMPTY_SAME_CARRY_RIGHT"&&equal(value.full,savedFull)&&equal(value.compact,savedCursor)&&equal(value.result,savedResult)&&Array.isArray(value.rows)&&value.rows.length===228,"Exact pending candidate scope and packets");
   nextPhase="CANDIDATE";
  }
  // Write-ahead cloud record is saved and read back BEFORE any virtual runtime mutation.
  const item=recordEntry("store",key,value);
  x.s.store(key,value);
  assert(valueHash(x.s.load(key))===item.lossless_sha256,"Virtual overlay exact readback");
  const committed={schema:"p196-cloud-v18-progress-commit-v1",status:"LOCAL_COMMITTED_RUNTIME_DEPENDENT",claim_sha256:claimSha,
   sequence:item.sequence,key,entry_sha256:item.entry_sha256,lossless_sha256:item.lossless_sha256};
  const marker=putNew(v.ns+"progress/"+String(item.sequence).padStart(8,"0")+".committed",committed);
  item.committed_sha256=marker.sha256;phase=nextPhase;
  if(key===x.k.state)savedFull=x.s.load(key);
  if(key===x.k.cursor){lastCursorDecisions=value.stats.decisions;latestCursor={...item,decisions:lastCursorDecisions};if(nextPhase==="CURSOR")savedCursor=x.s.load(key);}
  if(key===x.k.result)savedResult=x.s.load(key);
  if(key===CHECKPOINT_KEY)savedCheckpoint=x.s.load(key);
  if(key===x.k.candidate)savedCandidate=x.s.load(key);
 }
 function collectText(value){const item=recordEntry("text",null,value);texts.push(item);}
 let terminal;
 try{
  putNew(v.ns+"attempt",{schema:"p196-cloud-v18-attempt-v1",status:"RUNNING",claim_sha256:claimSha,
   ordinal:i.ordinal,offset:i.offset,permanent_claim:claimed.reference,started_at_utc:new Date().toISOString()});
  // The exact runner/factory source is evaluated only after BOTH permanent remote claims and their readbacks.
  sourceEvaluationStarted=true;
  const runner=Function("load","store","text",'"use strict"; return ('+v.sources.runner+');')(runnerLoad,runnerStore,collectText);
  assert(typeof runner==="function","Exact reviewed runner must be callable");
  invocationsStarted++;
  const returned=runner(i.offset,i.budget.milliseconds,i.budget.max_decisions);
  invocationsCompleted++;
  assert(returned===undefined,"Exact synchronous reviewed runner returns no independent result");
  assert(phase==="CHECKPOINT"||phase==="CANDIDATE","Complete final full/cursor/result/checkpoint sequence required");
  assert(savedResult.status==="CANDIDATE_PENDING_LEAN"?phase==="CANDIDATE":phase==="CHECKPOINT","Candidate recording matches actual result");
  assert(texts.length===1&&latestCursor!==null,"Exactly one reviewed summary and a saved final cursor");
  const after=dataSnapshot(x,i);
  assert(equal(after.protectedValues,v.snapshot.protectedValues)&&equal(after.source_hashes,v.snapshot.source_hashes),"Every original protected value and source key is unchanged");
  assert(equal(after.other_offset_bindings,v.snapshot.other_offset_bindings),"Other offset remains byte-bound unchanged");
  assert(equal(verifyControls(x.s,x.controlFile),v.controls),"All four accepted control records remain unchanged");
  assert(valueHash(hostLoad(request.package_key))===v.input_package_sha256,"Original isolated input package remains unchanged");
  terminal={schema:"p196-cloud-v18-local-terminal-v1",status:"COMPLETED_LOCAL",ordinal:i.ordinal,offset:i.offset,
   authority_sha256:v.authority_sha256,claim_sha256:claimSha,goal_id:GOAL,active_engine:ENGINE,
   executor_source:i.executor_source,external_intent:request.intent,authority_handoff:i.authority_handoff,
   checkpoint_reference:i.checkpoint_reference,activation_record:i.activation_record,budget:i.budget,
   initial_input_bindings:v.snapshot.input_bindings,actual_output_bindings:after.input_bindings,
   complete_runtime_bindings:completeBindings(x.s),initial_decisions:initialDecisions,total_decisions:savedResult.total_including_inherited,
   new_decisions:savedResult.last_batch.new_decisions,result_status:savedResult.status,right_witness_constructed:false,
   highest_attempted_sequence:sequence,highest_recorded_sequence:entries.length,latest_saved_cursor:latestCursor,progress_entries:entries,text_entries:texts,
   progress_chain_tail_sha256:lastEntrySha,other_offset_unchanged:true,all_source_keys_unchanged:true,all_protected_values_unchanged:true,
   control_bindings:v.controls,source_evaluation_started:sourceEvaluationStarted,
   actual_runner_invocations_started:invocationsStarted,actual_runner_invocations_completed:invocationsCompleted,
   actual_model_instances_created:"UNOBSERVED_UNMODIFIED_RUNNER",raw_query_invocations:0,
   original_globals_written:false,native_journal_written:false,public_publisher_invoked:false,
   automatic_retry:false,finished_at_utc:new Date().toISOString()};
 }catch(error){
  terminal={schema:"p196-cloud-v18-local-terminal-v1",status:"ERROR_LOCAL_NO_RETRY",ordinal:i.ordinal,offset:i.offset,
   authority_sha256:v.authority_sha256,claim_sha256:claimSha,goal_id:GOAL,active_engine:ENGINE,
   executor_source:i.executor_source,external_intent:request.intent,authority_handoff:i.authority_handoff,
   checkpoint_reference:i.checkpoint_reference,activation_record:i.activation_record,budget:i.budget,
   initial_decisions:initialDecisions,highest_attempted_sequence:sequence,highest_recorded_sequence:entries.length,last_completed_phase:phase,
   error:{name:String(error?.name||"Error"),message:String(error?.message||error),stack:typeof error?.stack==="string"?error.stack:null},
   latest_saved_cursor:latestCursor,progress_entries:entries,text_entries:texts,progress_chain_tail_sha256:lastEntrySha,
   source_evaluation_started:sourceEvaluationStarted,actual_runner_invocations_started:invocationsStarted,
   actual_runner_invocations_completed:invocationsCompleted,actual_model_instances_created:"UNOBSERVED_UNMODIFIED_RUNNER",
   raw_query_invocations:0,original_globals_written:false,native_journal_written:false,public_publisher_invoked:false,
   automatic_retry:false,finished_at_utc:new Date().toISOString(),
   recovery_requirement:"Preserve permanent claims and every write-ahead entry. Reconcile the newest saved cursor and complete checkpoint independently. Never replay this ordinal or original physical frontier."};
  try{terminal.complete_runtime_bindings=completeBindings(x.s);}catch(e){terminal.snapshot_error=String(e?.message||e);}
 }
 // Publication is outside the physical-run try/catch: a failed publication can never re-enter the runner.
 putNew(v.ns+"terminal",terminal);
 try{return await publishSaved(v.ns);}
 catch(error){
  const failure={schema:"p196-cloud-v18-publication-interruption-v1",status:"DATA_PUBLICATION_INCOMPLETE_NO_RUN_RETRY",
   namespace:v.ns,claim_sha256:claimSha,permanent_claim:claimed.reference,local_terminal_sha256:sha(canonical(terminal)),
   message:String(error?.message||error),runner_invocations_started:invocationsStarted,runner_invocations_completed:invocationsCompleted,
   recovery:"If this cloud namespace still exists, a separately requested publishSaved call may continue DATA ONLY. If lost, retain UNKNOWN_NO_RETRY and recover existing immutable branches/blobs without evaluating the runner."};
  if(hostLoad(v.ns+"publication_interruption")===undefined)putNew(v.ns+"publication_interruption",failure);
  return failure;
 }
}
return Object.freeze({pack,inspectData,inspect,run,publishSaved});
}
