// Data-only source and metadata validator. It contains no Lean or mathematical search execution.
function utf8(s){return Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));}
function sha256(s){
const b=utf8(s),n=b.length;
const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
b.push(128);while(b.length%64!==56)b.push(0);
const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;
for(let j=3;j>=0;j--)b.push((hi>>>(j*8))&255);
for(let j=3;j>=0;j--)b.push((lo>>>(j*8))&255);
const R=(x,k)=>(x>>>k)|(x<<(32-k));
for(let off=0;off<b.length;off+=64){
const w=new Array(64);
for(let t=0;t<16;t++)w[t]=((b[off+4*t]<<24)|(b[off+4*t+1]<<16)|(b[off+4*t+2]<<8)|b[off+4*t+3])>>>0;
for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2],a=R(x,7)^R(x,18)^(x>>>3),c=R(y,17)^R(y,19)^(y>>>10);w[t]=(w[t-16]+a+w[t-7]+c)>>>0;}
let [a,c,d,e,f,g,h,i]=H;
for(let t=0;t<64;t++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^(~f&h))+K[t]+w[t])>>>0;const t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
H=H.map((v,j)=>(v+[a,c,d,e,f,g,h,i][j])>>>0);
}return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
"use strict";
function stripLeanCommentsAndStrings(text) {
  let out = "", depth = 0, quoted = false, escaped = false;
  for (let i = 0; i < text.length; i++) {
    const c = text[i], n = text[i + 1];
    if (depth) {
      if (c === "/" && n === "-") { depth++; out += "  "; i++; }
      else if (c === "-" && n === "/") { depth--; out += "  "; i++; }
      else out += c === "\n" ? "\n" : " ";
    } else if (quoted) {
      out += c === "\n" ? "\n" : " ";
      if (escaped) escaped = false;
      else if (c === "\\") escaped = true;
      else if (c === '"') quoted = false;
    } else if (c === "/" && n === "-") { depth = 1; out += "  "; i++; }
    else if (c === "-" && n === "-") {
      while (i < text.length && text[i] !== "\n") { out += " "; i++; }
      if (i < text.length) out += "\n";
    } else if (c === '"') { quoted = true; out += " "; }
    else out += c;
  }
  if (depth || quoted) throw new Error("Unterminated Lean comment or string");
  return out;
}
function inspectLeanSource(text) {
  const clean = stripLeanCommentsAndStrings(text), imports = [], audits = [], declarations = {};
  const stack = [];
  let offset = 0;
  for (const line of clean.split("\n")) {
    let m;
    if ((m = /^\s*import\s+(.+?)\s*$/.exec(line))) imports.push(...m[1].split(/\s+/));
    if ((m = /^\s*namespace\s+([A-Za-z0-9_.]+)\s*$/.exec(line))) stack.push(m[1]);
    else if (/^\s*section(?:\s|$)/.test(line)) stack.push("");
    else if (/^\s*end(?:\s|$)/.test(line)) {
      if (!stack.length) throw new Error("Unbalanced namespace end");
      stack.pop();
    } else if ((m = /^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/.exec(line))) {
      const ns = stack.filter(Boolean).join(".");
      audits.push(m[1].startsWith("_root_.") ? m[1].slice(7) : ns ? ns + "." + m[1] : m[1]);
    }
    if ((m = /^\s*(?:(?:private|protected)\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)(?=\s|:|\(|$)/.exec(line))) {
      const start = offset + line.search(/\S/), rest = clean.slice(start);
      const body = /:=\s*by\b/.exec(rest);
      if (!body) throw new Error("No explicit by proof at declaration " + m[1]);
      const ns = stack.filter(Boolean).join(".");
      const name = ns ? ns + "." + m[1] : m[1];
      declarations[name] = {header:text.slice(start,start + body.index + 2),start};
    }
    offset += line.length + 1;
  }
  if (stack.length) throw new Error("Unclosed namespace");
  return {imports,audits,declarations};
}



function validateRepairPacket(input) {
  const checks=[];
  function check(name,ok,detail=null){checks.push({name,pass:!!ok,detail});if(!ok)throw new Error(name);}
  const files=input.author_packet, gate=JSON.parse(input.gate_text), core=JSON.parse(input.accepted_core_text);
  const registry=JSON.parse(files["endpoint_registry.json"]);
  const deps=JSON.parse(files["dependency_bindings.json"]);
  check("exact original gate pin",sha256(input.gate_text)==="59c0ecb0ec931b1237fa460c81d929ab896e0f96d9a7e093b48aff504c9d8024");
  check("exact accepted439 core pin",sha256(input.accepted_core_text)==="dbc7ac56a96907f0a969587a44878f1ac414e6096897f9b826981d3cfc6ce1d7");
  check("accepted439 row count",core.pairs.length===439);
  check("author packet count",Object.keys(files).length===18);
  check("registry module count",registry.total_modules===2&&registry.modules.length===2);
  check("registry endpoint count",registry.total_endpoints===4&&registry.modules.reduce((n,r)=>n+r.endpoints.length,0)===4);
  check("two exact current source names",registry.modules.map(r=>r.module.split(".").pop()).join("|")==="RootEightPhaseThirtyInterior|RootEightPhaseTwentyThreeSixEdges");
  const results=[];
  let edits=0,headers=0;
  for(const row of registry.modules){
    const n=row.module.split(".").pop();
    const old=files[n+"/source.before.lean.txt"],cur=files[row.source],log=files[n+"/compile.log"],rt=files[n+"/receipt.json"];
    const repair=JSON.parse(files[n+"/repair.json"]),receipt=JSON.parse(rt);
    const orig=parseInt(n==="RootEightPhaseThirtyInterior"?"2":"6",10);
    const gt=gate.targets.find(x=>x.module===row.module);
    check(n+": frozen source fresh readback",old===input.frozen_sources[n]);
    check(n+": original SHA",sha256(old)===repair.original_source_sha256);
    check(n+": current SHA",sha256(cur)===row.source_sha256&&sha256(cur)===repair.successor_source_sha256);
    check(n+": current UTF8 bytes",utf8(cur).length===row.utf8_bytes&&utf8(cur).length===repair.successor_source_utf8_bytes);
    check(n+": original receipt module/source",receipt.module===row.module&&receipt.source_sha256===sha256(old));
    check(n+": original gate failed status",gt&&gt.status==="FAILED_NOT_ACCEPTED");
    check(n+": original gate source pin",gt.source_sha256===sha256(old));
    check(n+": original gate receipt pin",gt.builder_receipt_sha256===sha256(rt));
    check(n+": repair receipt pin",repair.original_receipt_sha256===sha256(rt));
    check(n+": full original compile log pin",sha256(log)===receipt.steps[0].log_sha256&&sha256(log)===repair.original_full_compile_log_sha256);
    check(n+": full original compile log byte count",utf8(log).length===repair.original_full_compile_log_utf8_bytes);
    check(n+": failed compile only",receipt.passed===false&&receipt.source_unchanged===true&&receipt.steps.length===1&&receipt.steps[0].name==="compile"&&receipt.steps[0].exit_code===1);
    let forward=old;
    for(const [i,r] of repair.exact_replacements.entries()){
      check(n+": unique old edit "+i,forward.split(r.before).length===2);
      forward=forward.replace(r.before,r.after);
      edits++;
    }
    check(n+": exact forward delta",forward===cur);
    let inverse=cur;
    for(const [i,r] of repair.exact_replacements.slice().reverse().entries()){
      check(n+": unique inverse edit "+i,inverse.split(r.after).length===2);
      inverse=inverse.replace(r.after,r.before);
    }
    check(n+": exact inverse delta",inverse===old);
    const a=inspectLeanSource(old),b=inspectLeanSource(cur);
    check(n+": exact imports",JSON.stringify(a.imports)===JSON.stringify(b.imports));
    check(n+": exact audit statements",JSON.stringify(a.audits)===JSON.stringify(b.audits));
    check(n+": registry endpoints",JSON.stringify(b.audits)===JSON.stringify(row.endpoints));
    check(n+": original gate endpoints",JSON.stringify(b.audits)===JSON.stringify(gt.endpoints));
    check(n+": exact theorem-name set",JSON.stringify(Object.keys(a.declarations))===JSON.stringify(Object.keys(b.declarations)));
    check(n+": expected public/private theorem count",Object.keys(a.declarations).length===orig);
    for(const [decl,v]of Object.entries(a.declarations)){
      check(n+": exact header "+decl,v.header===b.declarations[decl].header); headers++;
    }
    const control=s=>(s.match(/^(?:set_option|namespace|open|end)\b.*$/gm)||[]);
    check(n+": options namespaces and opens",JSON.stringify(control(old))===JSON.stringify(control(cur)));
    check(n+": resource limits unchanged",/set_option maxHeartbeats 5000000/.test(cur)&&/set_option maxRecDepth 10000/.test(cur));
    check(n+": no new unsafe proof admission",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(cur));
    check(n+": all P196 imports in accepted tuple projection",b.imports.filter(x=>x.startsWith("P196.")).every(x=>deps.direct_accepted_tuples.some(t=>t.module===x)));
    results.push({module:row.module,original_source_sha256:sha256(old),source_sha256:sha256(cur),source_utf8_bytes:utf8(cur).length,
      original_receipt_sha256:sha256(rt),original_compile_log_sha256:sha256(log),original_compile_seconds:receipt.steps[0].seconds,
      exact_edit_count:repair.exact_replacements.length,all_theorem_headers:Object.fromEntries(Object.entries(b.declarations).map(([k,v])=>[k,v.header])),
      imports:b.imports,endpoints:b.audits});
  }
  check("five precise proof sites",edits===5);
  check("eight unchanged theorem headers",headers===8);
  for(const t of deps.direct_accepted_tuples){
    const a=core.pairs.find(r=>r.module===t.module);
    check("exact accepted tuple "+t.module,!!a&&JSON.stringify(a)===JSON.stringify(t));
  }
  check("three accepted direct dependency tuples",deps.direct_accepted_tuples.length===3);
  const thirty=files["RootEightPhaseThirtyInterior/RootEightPhaseThirtyInterior.lean"];
  const six=files["RootEightPhaseTwentyThreeSixEdges/RootEightPhaseTwentyThreeSixEdges.lean"];
  check("normalized modulo equality uses exact displayed reverse-cons carry",thirty.includes("have hqm' : exitCarry (u::R.reverse) 0%10=")&&thirty.includes("List.nil_append,List.singleton_append,hqm']"));
  check("length beta reduction immediately precedes original rewrite",six.includes("have hlen := congrArg (fun L : List Nat => L.length) hmap\n        dsimp only at hlen\n        rw [six_phase20_length] at hlen"));
  check("original no-goals sites 306 310 355",["306:10: error: no goals to be solved","310:10: error: no goals to be solved","355:16: error: no goals to be solved"].every(x=>files["RootEightPhaseTwentyThreeSixEdges/compile.log"].includes(x)));
  check("original length failure retains unexposed lambda",files["RootEightPhaseTwentyThreeSixEdges/compile.log"].includes("hlen : (fun L => L.length) (phase20Prefix"));
  check("original modulo failure retains u::R.reverse",files["RootEightPhaseThirtyInterior/compile.log"].includes("⊢ exitCarry (u :: R.reverse) 0 % 10 ::"));
  for(const r of input.author_readbacks){
    check("actual Git content "+r.path,typeof files[r.path]==="string"&&sha256(files[r.path])===r.sha256&&utf8(files[r.path]).length===r.bytes);
  }
  check("all eighteen actual content readbacks",input.author_readbacks.length===18);
  return {schema:"p196-completion30-tail-repair-cap-data-validation/v1",
    status:"PASS_DATA_ONLY",runtime:"functions.exec V8 JavaScript",
    native_processes:0,compiler_calls:0,checker_calls:0,proof_calls:0,intake_calls:0,numeric_queries:0,object_bytes_accessed:false,
    check_count:checks.length,all_checks_pass:true,checks,modules:results};
}
