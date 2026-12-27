"use strict";
// Pure DATA checker. Supply complete immutable UTF8 packet bodies as an object.
// This file performs no network, filesystem, subprocess, Lean, model, or original-provider operation.

function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

function canon(v){if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";return JSON.stringify(v);}
function crc32(bytes){let c=0xffffffff;for(const b of bytes){c^=b;for(let i=0;i<8;i++)c=(c>>>1)^((c&1)?0xedb88320:0);}return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
function from64(s){if(s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("noncanonical base64");const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];for(let i=0;i<s.length;i+=4){const n=(chars.indexOf(s[i])<<18)|(chars.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:chars.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:chars.indexOf(s[i+3]));a.push((n>>>16)&255);if(s[i+2]!=="=")a.push((n>>>8)&255);if(s[i+3]!=="=")a.push(n&255);}if(to64(a)!==s)throw Error("noncanonical base64 bits");return a;}
function to64(a){const c="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<a.length;i+=3){const n=(a[i]<<16)|((a[i+1]??0)<<8)|(a[i+2]??0);s+=c[n>>>18]+c[(n>>>12)&63]+(i+1<a.length?c[(n>>>6)&63]:"=")+(i+2<a.length?c[n&63]:"=");}return s;}
function bytePin(a){return{bytes:a.length,sha256:sha256(a),git_blob_sha1:sha1(utf8("blob "+a.length+"\0").concat(a)),crc32:crc32(a)};}

function gitTreeHash(entries) {
 const sorted=[...entries].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const data=[];for(const e of sorted){data.push(...utf8(e.mode.replace(/^0(?=40000$)/,"")+" "+e.path+"\0"));for(let i=0;i<40;i+=2)data.push(parseInt(e.sha.slice(i,i+2),16));}
 return sha1([...utf8("tree "+data.length+"\0"),...data]);
}
function treeFromFiles(rows) {
 const node={};for(const r of rows){let p=node;const segs=r.path.split("/");for(const s of segs.slice(0,-1))p=p[s]??(p[s]={});p[segs.at(-1)]={_blob:r};}
 const trees={};function build(n,prefix){const entries=Object.entries(n).map(([path,x])=>x._blob?{path,mode:x._blob.mode,type:"blob",sha:x._blob.git_blob_sha1,size:x._blob.bytes}:{path,mode:"040000",type:"tree",sha:build(x,prefix?prefix+"/"+path:path)});const sha=gitTreeHash(entries);trees[prefix]={sha,tree:entries};return sha;}
 return {sha:build(node,""),trees};
}
function decodeCanonicalBase64(text){
 const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 if(text.length%4!==0)throw Error("Base64 length");
 const raw=[];
 for(let i=0;i<text.length;i+=4){
  const a=alpha.indexOf(text[i]),b=alpha.indexOf(text[i+1]),c=alpha.indexOf(text[i+2]),d=alpha.indexOf(text[i+3]);
  if(a<0||b<0)throw Error("Base64 leading alphabet");
  if(text[i+2]==="="){
   if(i+4!==text.length||text[i+3]!=="="||(b&15)!==0)throw Error("Base64 one-byte padding");
   raw.push((a<<2)|(b>>>4));
  }else if(text[i+3]==="="){
   if(i+4!==text.length||c<0||(c&3)!==0)throw Error("Base64 two-byte padding");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2));
  }else{
   if(c<0||d<0)throw Error("Base64 alphabet");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2),((c&3)<<6)|d);
  }
 }
 return raw;
}



function verifyQOneTwoRepair(files) {
  const checks = [];
  function check(label, passed) {
    checks.push({check: label, passed: !!passed});
    if (!passed) throw Error(label);
  }
  const parse = p => JSON.parse(files[p]);
  const same = (a, b) => canon(a) === canon(b);
  const source = files["draft/OuterElevenTenEightSeventeenQOneTwoSupport.lean.txt"];
  const old = files["original/Source.lean.txt"];
  const audit = files["draft/FullTypeAudit.lean.txt"];
  const delta = parse("PROOF_DELTA.json");
  const types = parse("PUBLIC_TYPES.json");
  const prior = parse("original/PUBLIC_TYPES.json");
  const input = parse("INPUT_BINDINGS.json");
  const closure = parse("EXACT_SOURCE_CLOSURE.json");
  const accepted = parse("authority/accepted_imports46.json");
  const scope = parse("ROOT_SCOPE.json");
  const reuse = parse("SOURCE_REUSE.json");
  check("Original source is exact observed preserved QOneTwo",
    pins(old).sha256 === "eb880effa10dfb6a6447a679f595329a400a026c66ce2e14302dd07e8e35ce95" &&
    same(pins(old), delta.original));
  check("Current source identity", same(pins(source), delta.repaired));
  check("Exactly two nil-tail edits", delta.groups.length === 2);
  let forward = old;
  for (const [i, g] of delta.groups.entries()) {
    check("Unique old span " + i, forward.split(g.before).length === 2);
    check("Unique new span " + i, source.split(g.after).length === 2);
    check("Only exact nil-reduction additions " + i,
      g.after.replace("List.not_mem_nil, or_false, ", "") === g.before);
    check("Old span SHA " + i, pins(g.before).sha256 === g.before_sha256);
    check("New span SHA " + i, pins(g.after).sha256 === g.after_sha256);
    check("Old byte offset " + i,
      pins(old.slice(0, old.indexOf(g.before))).bytes === g.original_utf8_offset);
    check("New byte offset " + i,
      pins(source.slice(0, source.indexOf(g.after))).bytes === g.repaired_utf8_offset);
    forward = forward.replace(g.before, g.after);
  }
  check("Complete forward source equality", forward === source);
  let inverse = source;
  for (const g of [...delta.groups].reverse()) inverse = inverse.replace(g.after, g.before);
  check("Complete inverse source equality", inverse === old);
  const headers = s => [...s.matchAll(/^(?:private )?theorem\s[\s\S]*? := by/gm)].map(m => m[0]);
  const currentHeaders = headers(source), oldHeaders = headers(old);
  check("All16 theorem headers", currentHeaders.length === 16 && same(currentHeaders, oldHeaders));
  for (let i = 0; i < currentHeaders.length; i++)
    check("Exact theorem header " + i, currentHeaders[i] === oldHeaders[i]);
  const marker = "theorem actual196_0001000_ten_eight_seventeen_q_one_two_support";
  check("Full public suffix unchanged", source.slice(source.indexOf(marker)) === old.slice(old.indexOf(marker)) &&
    same(pins(source.slice(source.indexOf(marker))), delta.public_suffix));
  check("Original imports and options", same(source.match(/^(?:import|set_option).*$/gm),
    old.match(/^(?:import|set_option).*$/gm)));
  check("Full source declaration present", source.includes(types.full_declaration + " := by"));
  check("Full literal audit present", audit.includes(types.full_literal_type));
  check("Original17/14/five", types.original_binders === 17 && types.original_premises === 14 &&
    types.conclusion_implications === 5 && types.public_telescope === prior.public_telescope);
  check("Both complete types and initial LF unchanged", types.literal_type === prior.literal_type &&
    types.full_literal_type === prior.full_literal_type && types.literal_type.startsWith("\n") &&
    types.full_literal_type.startsWith("\n"));
  check("All17 literal support rows unchanged", types.literal_rows.length === 17 &&
    same(types.literal_rows, prior.literal_rows));
  const copied = JSON.parse(JSON.stringify(types));
  copied.source = prior.source;
  copied.status = prior.status;
  check("Only current source pin and status in type metadata", same(copied, prior));
  check("Exact literal audit bytes", pins(audit).sha256 ===
    "cf0ac2f032bc4585388d393ab605ad6af615267611aeacb9c63493859b8bc202");
  check("Target source pin", same(input.current_target.source,
    {file: "draft/OuterElevenTenEightSeventeenQOneTwoSupport.lean.txt", ...pins(source)}));
  check("Target audit pin", same(input.current_target.audit,
    {file: "draft/FullTypeAudit.lean.txt", ...pins(audit)}));
  check("Explicit STATIC_ONLY classification", scope.status ===
    "STATIC_ONLY_PREVENTATIVE_SOURCE_REPAIR_UNCOMPILED" &&
    scope.observed_Lean_failure_for_this_module === null && scope.native_stages_observed_for_this_module === 0);
  const run = parse("authority/ORIGINAL_RUN.json");
  check("Exact original run body", pins(files["authority/ORIGINAL_RUN.json"]).sha256 ===
    "e0f03d142c06334f3e6a704771a48edbdf7710b3c758c2d60efc7b5ab70ae14d");
  check("Original stopped at QFour compile; no QOneTwo stage", run.status === "failed" &&
    run.native_processes_started === 1 && run.stages.length === 1 &&
    run.stages[0].module.endsWith(".OuterElevenTenEightSeventeenQFourTwelfthSupport") &&
    run.stages[0].returncode === 1 && run.targets.length === 0);
  check("No invented QOneTwo failure", parse("authority/QFOUR_ORIGINAL_FAILURE_RECEIPT.json").qone_two_stages === 0);
  check("Source-only disabled packet", scope.enabled === false && input.enabled === false &&
    scope.source_only === true && scope.native_acceptance === null && reuse.current_review === null);
  check("All46 accepted records exact", input.accepted_input_count === 46 && input.inputs.length === 46 &&
    same(input.inputs, accepted.imports) && same(input.providers, accepted.providers));
  for (const record of accepted.imports) {
    const got = input.inputs.find(x => x.module === record.module);
    check("Full accepted record " + record.module, same(record, got));
    check("Source provider/modes " + record.module, same(record.source, got.source));
    check("Object provider/modes " + record.module, same(record.object, got.object));
    check("Accepted graph imports " + record.module, same(record.imports, closure.accepted_graph[record.module]));
  }
  check("Separate genuine20/19 admission unchanged", pins(files["authority/ROOT_NATIVE_ACCEPTANCE.json"]).sha256 ===
    "05b8d3b553e69ad632ef5778f69c2eb3fbefdd0a1e71a41ba5b9c06dbdeb8895");
  const pending = input.pending_dependencies;
  check("Exactly one explicit pending repair", pending.length === 1 && input.pending_input_count === 1 &&
    pending[0].source.commit === "bd84a7669d1a5887a5b4640ffde40acb320b2538");
  check("Exact QFour repaired source", pins(files["pending_qfour/Source.lean.txt"]).sha256 ===
    "9740a5aaa95be8cfa774a18c915f08df642ed81ae21d514c9ea56b64215aa852" &&
    pending[0].source.sha256 === pins(files["pending_qfour/Source.lean.txt"]).sha256);
  check("Exact QFour literal audit", pending[0].audit.sha256 === pins(files["pending_qfour/FullTypeAudit.lean.txt"]).sha256);
  check("Pending QFour not relabeled approved or compiled", pending[0].genuine_source_review === null &&
    pending[0].native_acceptance === null && pending[0].object === null &&
    pending[0].trace === null && pending[0].canonical_replay_key === null);
  check("Exact48-node source graph", Object.keys(closure.graph).length === 48 && closure.total_nodes === 48 &&
    closure.project_edges === 84 && closure.standard_edges === 5);
  let edges = 0, standard = 0;
  for (const [name, imports] of Object.entries(closure.graph)) {
    const wanted = name === types.module ? input.direct_imports : name === pending[0].module ?
      pending[0].imports : accepted.imports.find(x => x.module === name).imports;
    check("Exact graph row " + name, same(imports, wanted));
    for (const dep of imports) {
      if (dep in closure.graph) {
        edges++;
        check("Topological edge " + name + " / " + dep,
          closure.topological_order.indexOf(dep) < closure.topological_order.indexOf(name));
      } else {
        standard++;
        check("Only actual Std external import", dep === "Std");
      }
    }
  }
  check("Exact edge recount", edges === 84 && standard === 5);
  const seen = new Set();
  function visit(name) {
    if (seen.has(name)) return;
    seen.add(name);
    for (const dep of closure.graph[name] || []) if (dep in closure.graph) visit(dep);
  }
  visit(types.module);
  check("All48 nodes reachable", seen.size === 48);
  check("Exact complete historical117-body binding map", reuse.historical_full_117_body_bindings.length === 117 &&
    treeFromFiles(reuse.historical_full_117_body_bindings).sha === reuse.historical_candidate.packet_tree);
  check("Historical original source review", parse("original/INDEPENDENT_SOURCE_REVIEW.json").candidate.commit ===
    "6cd6d9a06036fc21591122b53e6609562ee5ae8e" &&
    pins(files["original/INDEPENDENT_SOURCE_REVIEW.json"]).sha256 === reuse.historical_review.sha256);
  for (const api of parse("API_BINDINGS.json").APIs) {
    check("Whole primary API " + api.name, same(pins(files[api.provider.file]),
      {bytes: api.provider.bytes, sha256: api.provider.sha256, git_blob_sha1: api.provider.git_blob_sha1}));
    check("Exact primary declaration " + api.name, files[api.provider.file].includes(api.exact_header));
  }
  check("No introduced proof escape", !/\b(native_decide|sorry|admit)\b/.test(
    delta.groups.map(x => x.after).join("\n")));
  return {schema: 1, status: "PASS_STATIC_ONLY_SOURCE_REPAIR_DATA_CHECKS_UNCOMPILED",
    check_count: checks.length, failed_count: checks.filter(x => !x.passed).length, checks,
    qualification: "Pure JavaScript text/hash/graph/inverse checks only. No Lean, checker, model, Python AST, helper, controller or original-provider execution. QOneTwo has zero observed native stages; this correction is preventive."};
}
