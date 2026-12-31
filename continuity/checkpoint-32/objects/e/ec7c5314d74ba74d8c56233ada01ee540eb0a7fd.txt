import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";

const CONTROL = "docs/audit/verification/intake-source-replay-840";
const WORKFLOW = ".github/workflows/organization-intake-source-replay-840.yml";
const SOURCE_PIN = {"bytes":321516,"sha256":"d500952834e08fd945587f6647940ae1b709340d74b0d9be5cb501b89758dd0e","git_blob":"becb34efdb76613ff93ae990d8388bdbb1751b2e"};
const INDEX_PIN = {"bytes":207698,"sha256":"8effe33f2c4d67fde0e899ac6c3cbc0b6c82ab8a7f43d04bb1193cf27c7a73d8","git_blob":"39ac0264e00b5b3664c2b4be74fda2ed5ec2d9f6"};
const CANDIDATE = {"commit":"37e4e34de62f8b32d16159bbdc22710bfca7c634","tree":"743ade8e08be6b562a3b16841f48d45781e0b03e"};
const PREFIX = "P196_SOURCE_REPLAY_840_JSON ";
const END_PREFIX = "P196_SOURCE_REPLAY_840_END ";
const fail = (id, condition) => { if (!condition) throw new Error(id); };
const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
const samePin = (a,b) => !!a && !!b && a.bytes===b.bytes && a.sha256===b.sha256 && a.git_blob===b.git_blob;
function utf8(value) {
  fail("UTF8_STRING_REQUIRED", typeof value === "string");
  const bytes=Buffer.from(value,"utf8");
  fail("LOSSLESS_UTF8_REQUIRED", bytes.toString("utf8")===value);
  return bytes;
}
const sha1=bytes=>crypto.createHash("sha1").update(bytes).digest("hex");
const sha256=bytes=>crypto.createHash("sha256").update(bytes).digest("hex");
function identity(bytes) {
  fail("BYTE_ARRAY_REQUIRED", bytes instanceof Uint8Array);
  return {bytes:bytes.length,sha256:sha256(bytes),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+bytes.length+"\0","utf8")).update(bytes).digest("hex")};
}
const H={utf8,sha1,sha256,identity,pin:text=>identity(utf8(text))};
const pretty=value=>JSON.stringify(value,null,2)+"\n";
function makeChunks(name, raw, hash) {
  if(typeof name!=="string" || !/^[a-z0-9][a-z0-9_.-]*$/.test(name) || typeof raw!=="string") throw Error("CHUNK_INPUT");
  const chunks=[];
  for(let start=0;start<raw.length;) {
    let end=Math.min(raw.length,start+16384);
    if(end<raw.length && raw.charCodeAt(end-1)>=55296 && raw.charCodeAt(end-1)<=56319 && raw.charCodeAt(end)>=56320 && raw.charCodeAt(end)<=57343) end--;
    while(hash.utf8(JSON.stringify(raw.slice(start,end))).length>28000) {
      end=start+Math.max(1,Math.floor((end-start)*0.75));
      if(end<raw.length && raw.charCodeAt(end-1)>=55296 && raw.charCodeAt(end-1)<=56319 && raw.charCodeAt(end)>=56320 && raw.charCodeAt(end)<=57343) end--;
      if(end<=start) throw Error("CHUNK_NO_PROGRESS");
    }
    chunks.push(raw.slice(start,end));start=end;
  }
  if(chunks.length===0) chunks.push("");
  const whole=hash.pin(raw);
  const records=chunks.map((data,n)=>({schema:"p196.source-replay-log-part.v1",record:name,part_index:n,part_count:chunks.length,whole_identity:whole,chunk_identity:hash.pin(data),data}));
  const lines=records.map(r=>PREFIX+JSON.stringify(r)+"\n");
  if(lines.some(line=>hash.utf8(line).length>30000))throw Error("CHUNK_LINE_BOUND");
  if(records.map(r=>r.data).join("")!==raw)throw Error("CHUNK_INVERSE");
  return {lines,part_count:records.length,identity:whole};
}
function stdout(raw) {
  const bytes=utf8(raw);let offset=0;
  while(offset<bytes.length){const n=fs.writeSync(1,bytes,offset,bytes.length-offset);fail("STDOUT_PROGRESS",n>0);offset+=n;}
}
function readRegular(file) {
  const stat=fs.lstatSync(file);
  fail("REGULAR_FILE_REQUIRED/"+path.basename(file),stat.isFile()&&!stat.isSymbolicLink());
  const bytes=fs.readFileSync(file),raw=bytes.toString("utf8");
  fail("LOSSLESS_FILE_UTF8/"+path.basename(file),Buffer.from(raw,"utf8").equals(bytes));
  return {raw,identity:identity(bytes),observed_mode:stat.mode&0o777};
}
function hashCompatibility(inline) {
  const old=new Function(inline["hash-adapter.js"])()(new Function(inline["hash.js"])(),new Function(inline["incremental.js"])());
  const values=["","abc","\0\r\n\\\"","A\u4e2d\ud83d\ude00Z","x".repeat(262143),"x".repeat(262144),("a\u4e2d\ud83d\ude00").repeat(60000)];
  const checks=[];
  for(const [n,raw] of values.entries()){
    const bytes=H.utf8(raw),a=old.pin(raw),b=H.pin(raw);
    fail("HASH_COMPATIBILITY/"+n,samePin(a,b)&&Buffer.from(old.utf8(raw)).equals(bytes)&&old.sha1(bytes)===H.sha1(bytes)&&old.sha256(bytes)===H.sha256(bytes));
    checks.push({case:n,identity:b,pass:true});
  }
  for(const [n,raw] of ["",pretty({quotes:'"\\\n',unicode:"\u4e2d\ud83d\ude00"}),'"\\\n'.repeat(30000),"\u4e2d\ud83d\ude00".repeat(24000)].entries()){
    const split=makeChunks("roundtrip-"+n+".json",raw,H);
    const recovered=split.lines.map(line=>JSON.parse(line.slice(PREFIX.length))).sort((a,b)=>a.part_index-b.part_index).map(x=>x.data).join("");
    fail("LOG_CHUNK_ROUNDTRIP/"+n,recovered===raw&&samePin(H.pin(recovered),split.identity));
    checks.push({chunk_case:n,bytes:H.pin(raw).bytes,parts:split.part_count,pass:true});
  }
  return {schema:"p196.source-replay-functional-hash-and-log-tests.v1",status:"PASS",conditions:checks.length,checks};
}

const environment={
  repository:process.env.GITHUB_REPOSITORY??null,
  ref:process.env.GITHUB_REF??null,
  event_name:process.env.GITHUB_EVENT_NAME??null,
  run_id:process.env.GITHUB_RUN_ID??null,
  run_attempt:process.env.GITHUB_RUN_ATTEMPT??null,
  job:process.env.GITHUB_JOB??null,
  head:process.env.GITHUB_SHA??null,
  workflow_ref:process.env.GITHUB_WORKFLOW_REF??null,
  workflow_sha:process.env.GITHUB_WORKFLOW_SHA??null,
  node:process.version,
  platform:process.platform,
  arch:process.arch
};
let outputDir=null,manifest=null,before=null,after=null,result=null,sourceRaw=null,indexRaw=null;
let phase="INITIALIZE",primaryFailure=null,afterFailure=null;
const outputs=new Map();
function output(name,value,isRaw=false) {
  fail("OUTPUT_NAME",/^[a-z0-9][a-z0-9_.-]*$/.test(name));
  const raw=isRaw?value:pretty(value);H.pin(raw);
  if(outputDir!==null)fs.writeFileSync(path.join(outputDir,name),raw,{encoding:"utf8",flag:"wx"});
  outputs.set(name,raw);return H.pin(raw);
}
function describeError(error) {
  return {name:String(error?.name??"Error"),message:String(error?.message??error),stack:String(error?.stack??"")};
}
function descriptorList() {
  const rows=[
    {role:"control-manifest",path:CONTROL+"/FIXTURE_MANIFEST.json",identity:JSON.parse(process.env.P196_MANIFEST_IDENTITY??"null")},
    {role:"control-driver",path:CONTROL+"/driver.mjs",identity:manifest.driver},
    {role:"control-workflow",path:WORKFLOW,identity:null},
    {role:"complete-source",path:CONTROL+"/fixtures/SOURCE.json",identity:SOURCE_PIN},
    {role:"complete-index",path:CONTROL+"/fixtures/INDEX.json",identity:INDEX_PIN},
    ...manifest.wires.map(w=>({role:w.role,path:CONTROL+"/fixtures/"+w.file,identity:w.identity}))
  ];
  fail("INPUT_DESCRIPTOR_COUNT",rows.length===599);
  fail("INPUT_UNIQUE_PATHS",new Set(rows.map(r=>r.path)).size===rows.length);
  fail("INPUT_UNIQUE_ROLES",new Set(rows.map(r=>r.role)).size===rows.length);
  return rows;
}
function census(root,phaseName) {
  const rows=[];
  for(const descriptor of descriptorList()){
    const got=readRegular(path.join(root,descriptor.path));
    if(descriptor.identity!==null)fail("CENSUS_PIN/"+descriptor.role,samePin(got.identity,descriptor.identity));
    rows.push({role:descriptor.role,path:descriptor.path,identity:got.identity,observed_mode:got.observed_mode,expected_identity:descriptor.identity});
  }
  const control=path.join(root,CONTROL),fixtures=path.join(control,"fixtures");
  fail("CONTROL_ROOT_DOMAIN",equal(fs.readdirSync(control).sort(),["FIXTURE_MANIFEST.json","driver.mjs","fixtures"].sort()));
  fail("FIXTURE_DOMAIN",equal(fs.readdirSync(fixtures).sort(),["SOURCE.json","INDEX.json",...manifest.wires.map(w=>w.file)].sort()));
  fail("FIXTURE_DIRECTORY",fs.lstatSync(fixtures).isDirectory()&&!fs.lstatSync(fixtures).isSymbolicLink());
  return {schema:"p196.source-replay-complete-input-census.v1",phase:phaseName,files:rows.length,wire_files:manifest.wires.length,wire_bytes:manifest.wires.reduce((n,w)=>n+w.identity.bytes,0),inputs:rows};
}
try {
  fail("EVENT_SCOPE",environment.repository==="taco-jpg/p196-algorithm"&&environment.ref==="refs/heads/organization/intake-source-replay-840"&&environment.event_name==="push"&&environment.run_attempt==="1"&&/^[0-9]+$/.test(environment.run_id??"")&&/^[0-9a-f]{40}$/.test(environment.head??""));
  fail("NODE_VERSION",Number(process.versions.node.split(".")[0])>=20);
  const root=fs.realpathSync(process.env.GITHUB_WORKSPACE??"");
  fail("DRIVER_LOCATION",fileURLToPath(import.meta.url)===path.join(root,CONTROL,"driver.mjs"));
  const temporary=fs.realpathSync(process.env.RUNNER_TEMP??"");
  outputDir=path.join(temporary,"intake-source-replay-840");
  fail("OUTPUT_ABSENT",!fs.existsSync(outputDir));
  fs.mkdirSync(outputDir,{mode:0o700});
  phase="MANIFEST";
  const manifestRead=readRegular(path.join(root,CONTROL,"FIXTURE_MANIFEST.json"));
  fail("MANIFEST_IDENTITY",samePin(manifestRead.identity,JSON.parse(process.env.P196_MANIFEST_IDENTITY??"null")));
  manifest=JSON.parse(manifestRead.raw);
  fail("MANIFEST_SCHEMA",manifest.schema==="p196.isolated-intake-source-replay-manifest.v1");
  fail("MANIFEST_SCOPE",manifest.control_root===CONTROL&&manifest.workflow_path===WORKFLOW&&manifest.branch==="organization/intake-source-replay-840"&&equal(manifest.candidate,CANDIDATE));
  fail("MANIFEST_FIXED_INPUTS",samePin(manifest.source,SOURCE_PIN)&&samePin(manifest.index,INDEX_PIN));
  fail("MANIFEST_COUNTS",manifest.wires.length===594&&manifest.wires.reduce((n,w)=>n+w.identity.bytes,0)===72019252);
  fail("MANIFEST_WIRE_FILES",manifest.wires.every((w,n)=>w.file===String(n).padStart(4,"0")+".utf8"&&typeof w.role==="string"&&w.identity.bytes<=700000));
  phase="BEFORE_CENSUS";
  before=census(root,"before");
  output("input-before.json",before);
  sourceRaw=readRegular(path.join(root,CONTROL,"fixtures/SOURCE.json")).raw;
  indexRaw=readRegular(path.join(root,CONTROL,"fixtures/INDEX.json")).raw;
  const source=JSON.parse(sourceRaw),index=JSON.parse(indexRaw),inline={};
  fail("INDEX_SOURCE_JOIN",samePin(index.source,SOURCE_PIN)&&equal(index.candidate,CANDIDATE));
  fail("SOURCE_RECORD_COUNT",source.records.length===518&&source.record_count===518&&index.records.length===518);
  const actualWires=[];
  for(const [n,record] of source.records.entries()){
    const indexed=index.records[n];
    fail("INDEX_RECORD_JOIN/"+n,indexed.role===record.role&&indexed.delivery===record.delivery&&samePin(indexed.identity,record.identity)&&equal(indexed.parts??null,record.parts??null));
    if(record.delivery==="inline-utf8"){
      fail("INLINE_PIN/"+record.role,samePin(H.pin(record.complete_utf8),record.identity));inline[record.role]=record.complete_utf8;
    }else if(record.delivery==="external-whole"){
      actualWires.push({role:record.role,identity:record.identity});
    }else{
      fail("PARTS_DELIVERY/"+record.role,record.delivery==="external-utf8-parts");
      for(const part of record.parts)actualWires.push({role:part.role,identity:part.identity});
    }
  }
  fail("INLINE_COUNT",Object.keys(inline).length===18);
  fail("EXACT_WIRE_ROLE_PIN_MAP",equal(actualWires,manifest.wires.map(w=>({role:w.role,identity:w.identity}))));
  phase="FUNCTIONAL_HASH_AND_LOG_CHECKS";
  output("hash-and-log-checks.json",hashCompatibility(inline));
  phase="READ_ALL_EXACT_WIRES";
  const external={};
  for(const w of manifest.wires){
    fail("WIRE_UNIQUE_ROLE/"+w.role,!Object.hasOwn(external,w.role));
    const got=readRegular(path.join(root,CONTROL,"fixtures/"+w.file));
    fail("WIRE_PIN/"+w.role,samePin(got.identity,w.identity));external[w.role]=got.raw;
  }
  phase="UNCHANGED_SOURCE_CHECK";
  const T=new Function(inline["git-tree.js"])();
  result=new Function(inline["source-check"])()(H,T,sourceRaw,external);
  fail("SOURCE_RESULT_PASS",result.status==="PASS"&&samePin(result.source,SOURCE_PIN)&&equal(result.candidate,CANDIDATE));
  const expected={records:518,inline_records:18,external_whole_records:472,multipart_records:28,external_wire_bodies:594,role_authenticated_bytes:72127943,content_conditions:10454,actual_conditions:55742,original_delta_conditions:19938,route_conditions:14615,history_conditions:12633,support_conditions:438,tree_inverse_conditions:3563};
  for(const [key,value] of Object.entries(expected))fail("RESULT_COUNT/"+key,result.counts[key]===value);
  fail("ACTUAL_CONTENT_OUTPUT_JOINS",samePin(result.exact_outputs.actual,index.actual_result)&&samePin(result.exact_outputs.content,index.content_result));
  output("source-result.json",result);
  phase="SOURCE_COMPLETE";
}catch(error){
  primaryFailure={phase,...describeError(error)};
}finally{
  if(manifest!==null&&outputDir!==null){
    try{
      after=census(fs.realpathSync(process.env.GITHUB_WORKSPACE??""),"after");
      output("input-after.json",after);
      const unchanged=before!==null&&equal(before.inputs,after.inputs);
      output("input-inverse.json",{schema:"p196.source-replay-input-identity-inverse.v1",status:unchanged?"PASS":"HOLD",before:before===null?null:H.pin(pretty(before)),after:H.pin(pretty(after)),complete_input_rows:after.inputs.length,all_input_bytes_and_modes_unchanged:unchanged});
      fail("COMPLETE_BEFORE_AFTER_INPUT_INVERSE",unchanged);
    }catch(error){afterFailure={phase:"AFTER_CENSUS",...describeError(error)};}
  }
  const ok=primaryFailure===null&&afterFailure===null&&result!==null&&before!==null&&after!==null;
  if(primaryFailure!==null||afterFailure!==null)output("failure.json",{schema:"p196.source-replay-failure.v1",status:"FAILED",primary_failure:primaryFailure,after_failure:afterFailure});
  output("receipt.json",{
    schema:"p196.isolated-intake-source-replay-receipt.v1",status:ok?"PASS":"FAILED",
    environment,candidate:CANDIDATE,source:SOURCE_PIN,index:INDEX_PIN,
    source_result:result===null?null:H.pin(pretty(result)),
    before:before===null?null:H.pin(pretty(before)),after:after===null?null:H.pin(pretty(after)),
    whole_source_checker_invoked:result!==null||primaryFailure?.phase==="UNCHANGED_SOURCE_CHECK",
    whole_source_checker_completed:result!==null,
    complete_input_inverse:ok,
    original_actual_and_content_outputs_compared_by_unchanged_checker:result!==null,
    application_native_execution:false,production_workflows_executed:false,original_Actions_endpoint_requests:0,
    Git_API_requests:0,ref_updates:0,current_native_credit:false,current_ledger_acceptance:false,
    authority:"SOURCE reproduction only. Parent physical adoption, runtime A table, separate language owner, native gates and main publication remain separate.",
    primary_failure:primaryFailure,after_failure:afterFailure
  });
  try {
    const catalog={schema:"p196.source-replay-log-catalog.v1",status:ok?"PASS":"FAILED",source:SOURCE_PIN,candidate:CANDIDATE,records:[]};
    for(const [name,raw] of outputs){
      const packets=makeChunks(name,raw,H);
      catalog.records.push({record:name,identity:packets.identity,part_count:packets.part_count});
      for(const line of packets.lines)stdout(line);
    }
    const catalogRaw=pretty(catalog);
    if(outputDir!==null)fs.writeFileSync(path.join(outputDir,"catalog.json"),catalogRaw,{encoding:"utf8",flag:"wx"});
    const catalogPackets=makeChunks("catalog.json",catalogRaw,H);
    for(const line of catalogPackets.lines)stdout(line);
    stdout(END_PREFIX+JSON.stringify({schema:"p196.source-replay-log-end.v1",status:ok?"PASS":"FAILED",catalog:catalogPackets.identity,catalog_parts:catalogPackets.part_count,record_count:catalog.records.length,complete_record_parts:catalog.records.reduce((n,r)=>n+r.part_count,0),all_emitted:true})+"\n");
  }catch(error){
    stdout(END_PREFIX+JSON.stringify({schema:"p196.source-replay-log-end.v1",status:"EXPORT_FAILED",all_emitted:false,error:describeError(error)})+"\n");
    process.exitCode=1;
  }
  if(!ok)process.exitCode=1;
}
