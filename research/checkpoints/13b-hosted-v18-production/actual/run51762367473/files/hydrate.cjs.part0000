"use strict";
// Data-only hydration. No stored source string or model is evaluated.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const ROOT="/home/runner/work/_temp/p196_hosted_v18_production01";
const CACHE=path.join(ROOT,"component_cache"),JOURNAL=path.join(ROOT,"native_journal");
const ADAPTER_SHA="a327c388790d8dd07dd18001043b958b30ec58af15b76f0590b4e633abdf2030";
const BOOTSTRAP_SHA="70f51283c76363c6fefc07f8106d5e88494e7b63ff72613604ab671b738a8163";
const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k);
const assert=(v,m)=>{if(!v)throw Error(m);};
const plain=x=>x!==null&&typeof x==="object"&&!Array.isArray(x)&&(Object.getPrototypeOf(x)===Object.prototype||Object.getPrototypeOf(x)===null);
const sha=x=>crypto.createHash("sha256").update(x).digest("hex"),canonical=x=>JSON.stringify(x)+"\n";
const hashFile=f=>{const h=crypto.createHash("sha256"),fd=fs.openSync(f,"r"),b=Buffer.alloc(65536);try{let n;while((n=fs.readSync(fd,b,0,b.length,null))>0)h.update(b.subarray(0,n));}finally{fs.closeSync(fd);}return h.digest("hex");};
function textFile(file,max=8388608){const st=fs.lstatSync(file);assert(st.isFile()&&!st.isSymbolicLink()&&st.size<=max,"Bounded regular input");const b=fs.readFileSync(file),s=b.toString("utf8");assert(Buffer.from(s,"utf8").equals(b),"Exact UTF-8 input");return s;}
function newFile(file,text){fs.mkdirSync(path.dirname(file),{recursive:true,mode:0o700});const fd=fs.openSync(file,"wx",0o600);try{fs.writeFileSync(fd,text);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}const d=fs.openSync(path.dirname(file),"r");try{fs.fsyncSync(d);}finally{fs.closeSync(d);}}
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
const lossless=v=>sha(canonical(encode(v)));
function referenceText(r){
 assert(plain(r)&&r.repository==="taco-jpg/p196-algorithm"&&/^[a-f0-9]{64}$/.test(r.sha256||""),"Immutable component digest");
 if(r.kind==="git_blob")assert(/^[a-f0-9]{40}$/.test(r.blob_sha||""),"Exact immutable Git blob");
 else assert(/^[a-f0-9]{40}$/.test(r.commit||"")&&typeof r.path==="string"&&r.path.startsWith("research/checkpoints/")&&!r.path.split("/").includes(".."),"Immutable component path");
 assert(Number.isSafeInteger(r.bytes)&&r.bytes>=0&&r.bytes<=8388608,"Bounded immutable component");
 const f=path.join(CACHE,r.sha256+".bin");assert(fs.statSync(f).size===r.bytes&&hashFile(f)===r.sha256,"Component bytes rehashed");
 return textFile(f);
}
function select(v,pointer){
 assert(Array.isArray(pointer)&&pointer.length<=32,"Explicit data-only selector");
 for(const k of pointer){assert((typeof k==="string"||Number.isSafeInteger(k))&&v!==null&&typeof v==="object"&&own(v,k),"Existing selected field");v=v[k];}return v;
}
function resolve(recipe,depth=0){
 assert(depth<=32&&plain(recipe),"Bounded data-only recipe");
 let value;
 if(recipe.kind==="text"){value=referenceText(recipe.reference);}
 else if(recipe.kind==="json"||recipe.kind==="lossless"){
  value=select(JSON.parse(referenceText(recipe.reference)),recipe.select||[]);
  if(recipe.kind==="lossless")value=decode(value);
 }else if(recipe.kind==="literal"){
  assert(Buffer.byteLength(canonical(recipe.value))<=4096,"Only small explicit literal values");value=recipe.value;
 }else if(recipe.kind==="object"){
  assert(Array.isArray(recipe.entries)&&recipe.entries.length<=1024,"Explicit ordered object recipe");value={};
  for(const e of recipe.entries){assert(plain(e)&&typeof e.key==="string"&&!own(value,e.key),"Unique composed field");Object.defineProperty(value,e.key,{value:resolve(e.value,depth+1),enumerable:true,writable:true,configurable:true});}
 }else if(recipe.kind==="array"){assert(Array.isArray(recipe.items)&&recipe.items.length<=1024,"Bounded array recipe");value=recipe.items.map(x=>resolve(x,depth+1));}
 else throw Error("Unsupported recipe; functions and source evaluation are forbidden");
 if(recipe.json_sha256!==undefined)assert(sha(canonical(value))===recipe.json_sha256,"Recipe canonical value pin");
 if(recipe.lossless_sha256!==undefined)assert(lossless(value)===recipe.lossless_sha256,"Recipe lossless value pin");
 return value;
}
function writeBootstrap(b){
 const target=path.join(ROOT,"bootstrap_store.json"),fd=fs.openSync(target,"wx",0o600);
 try{
  if(b.mode==="ordered_parts"){
   assert(Array.isArray(b.parts)&&b.parts.length>0,"Ordered bootstrap parts");
   for(const p of b.parts)fs.writeSync(fd,referenceText(p));
  }else{
   assert(b.mode==="ordered_entries"&&Array.isArray(b.entries)&&b.entries.length===296,"Exact ordered bootstrap recipe");
   const seen=new Set();fs.writeSync(fd,"{");
   for(let i=0;i<b.entries.length;i++){const e=b.entries[i];assert(typeof e.key==="string"&&!seen.has(e.key),"Unique bootstrap key");seen.add(e.key);const value=resolve(e.value);if(i)fs.writeSync(fd,",");fs.writeSync(fd,JSON.stringify(e.key)+":"+JSON.stringify(value));if(global.gc)global.gc();}
   fs.writeSync(fd,"}\n");
  }
  fs.fsyncSync(fd);
 }finally{fs.closeSync(fd);}
 assert(hashFile(target)===BOOTSTRAP_SHA&&fs.statSync(target).size===20498403,"Original 296-value bootstrap bytes, not a new equivalent snapshot");
}
function main(){
 assert(process.version==="v24.24.0","Qualified pinned Node runtime");
 const file=process.argv[2],pin=process.argv[3],t=textFile(file,2097152);assert(sha(t)===pin,"Externally pinned hydration manifest");
 const m=JSON.parse(t);assert(m.schema==="p196-hosted-v18-hydration-v1"&&m.status==="EXACT_IMMUTABLE_COMPONENTS_PINNED","Completed hydration manifest required");
 assert(m.native_directory_capture_claimed===false&&m.source_evaluation_permitted===false,"Logical reconstruction only");
 assert(hashFile(path.join(ROOT,"native_adapter_sequential_keys.cjs"))===ADAPTER_SHA,"Exact reviewed sequential adapter");
 assert(!fs.existsSync(JOURNAL)&&!fs.existsSync(path.join(ROOT,"bootstrap_store.json")),"Fresh isolated hosted data directory");
 writeBootstrap(m.bootstrap);
 const s=require(path.join(ROOT,"native_adapter_sequential_keys.cjs")).openStore({bootstrap:path.join(ROOT,"bootstrap_store.json"),journal:JOURNAL});
 const seen=new Set();
 for(const entry of m.values){
  assert(typeof entry.key==="string"&&!seen.has(entry.key),"Unique final journal override");seen.add(entry.key);
  const value=resolve(entry.value);assert(lossless(value)===entry.lossless_sha256&&sha(canonical(value))===entry.json_sha256,"Exact override value pins");
  s.store(entry.key,value);assert(lossless(s.load(entry.key))===entry.lossless_sha256,"Actual single-record journal readback");if(global.gc)global.gc();
 }
 assert(Number.isSafeInteger(m.historical_production_batches)&&m.historical_production_batches>=0,"Explicit completed hosted history count");
 const priorFiles=new Set();
 for(const f of m.history_files){
  assert(/^native_journal\/runs\/[A-Za-z0-9_.-]+\.json$/.test(f.path),"Exact preserved history filename");
  const prior=/^native_journal\/runs\/v18_production_batch_([1-9][0-9]*)\.(claim|outcome)\.json$/.exec(f.path);
  if(f.path.includes("v18_production_batch_")){
   assert(prior&&Number(prior[1])<=m.historical_production_batches&&m.historical_production_origin==="EXACT_PREVIOUS_COMPLETED_HOSTED_OUTCOMES","Only prior completed hosted batches, never unobserved native history");
   assert(typeof f.reference.path==="string"&&f.reference.path.startsWith("research/checkpoints/13b-hosted-v18-production/actual/"),"Immutable actual hosted record");
   priorFiles.add(Number(prior[1])+":"+prior[2]);
  }
  const text=referenceText(f.reference);assert(sha(text)===f.reference.sha256,"Historical exact bytes");
  if(prior&&prior[2]==="outcome")assert(JSON.parse(text).status==="COMPLETED","An interrupted batch cannot be silently resumed");
  newFile(path.join(ROOT,f.path),text);
 }
 assert(priorFiles.size===2*m.historical_production_batches,"Every preceding complete claim and outcome is preserved");
 const inventory=[],sourceHashes={};
 for(const key of s.keys().sort()){
  const value=s.load(key),r={key,json_sha256:sha(canonical(value)),lossless_sha256:lossless(value)};
  if(typeof value==="string"){r.raw_string_sha256=sha(value);sourceHashes[key]=r.raw_string_sha256;}
  inventory.push(r);if(global.gc)global.gc();
 }
 assert(canonical(inventory)===canonical(m.expected_inventory),"Complete exact baseline inventory; missing metadata is not ignored");
 assert(canonical(sourceHashes)===canonical(m.expected_source_hashes)&&Object.keys(sourceHashes).length===148,"All 148 original source/text keys retained");
 const cp=s.load("p196_neutral_fixed_carry_checkpoint");
 assert(sha(canonical(cp))===m.authoritative_checkpoint.sha256,"Complete authoritative checkpoint including current metadata");
 assert(s.has("p196_native_v18_data_activation_completed"),"Original completed activation retained");
 assert(s.load("p196_untried_q0_forward_actual_attempt").status==="RUNTIME_REPLACED_OUTCOME_UNKNOWN_NO_REQUERY","Lost raw-query scope remains permanently closed");
 const result={schema:"p196-hosted-v18-hydration-receipt-v1",status:"COMPLETE_EXACT_DATA_ONLY_HYDRATION",node_version:process.version,manifest_sha256:pin,bootstrap_sha256:BOOTSTRAP_SHA,inventory_sha256:sha(canonical(inventory)),values:inventory.length,source_hashes:sourceHashes,authoritative_checkpoint:m.authoritative_checkpoint,native_directory_capture_claimed:false,source_evaluations:0,models_created:0,controls_rerun:0,queries:0};
 newFile(path.join(ROOT,"hosted","HYDRATION_RECEIPT.json"),canonical(result));
 newFile(path.join(ROOT,"hosted","BASELINE_INVENTORY.json"),canonical(inventory));
 process.stdout.write(canonical(result));
}
if(require.main===module){try{main();}catch(e){process.stderr.write(canonical({status:"DATA_HYDRATION_REJECTED_NO_MODEL",error:e.message}));process.exitCode=1;}}
