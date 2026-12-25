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




function sha1Bytes(bytes){const n=bytes.length,a=Array.from(bytes);a.push(128);while(a.length%64!==56)a.push(0);const bits=n*8;for(let j=7;j>=0;j--)a.push(j>=4?Math.floor(bits/Math.pow(256,j))&255:(bits>>> (j*8))&255);let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=new Array(80);for(let j=0;j<16;j++)w[j]=((a[off+4*j]<<24)|(a[off+4*j+1]<<16)|(a[off+4*j+2]<<8)|a[off+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1)>>>0;let A=h0,B=h1,C=h2,D=h3,E=h4;for(let j=0;j<80;j++){let f,k;if(j<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(j<40){f=B^C^D;k=0x6ed9eba1;}else if(j<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[j])>>>0;E=D;D=C;C=rol(B,30)>>>0;B=A;A=t;}h0=(h0+A)>>>0;h1=(h1+B)>>>0;h2=(h2+C)>>>0;h3=(h3+D)>>>0;h4=(h4+E)>>>0;}return[h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");}
function gitBlobOfText(text,utf8){const body=utf8(text);return sha1Bytes([...utf8("blob "+body.length+"\u0000"),...body]);}
function validatePacket(input,docs) {
 const checks=[],ck=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const r of input.fixed_files){const s=docs[r.path];ck("present:"+r.path,typeof s==="string");if(typeof s!=="string")continue;ck("sha:"+r.path,sha256(s)===r.sha256);ck("blob:"+r.path,gitBlobOfText(s,utf8)===r.git_blob);ck("bytes:"+r.path,utf8(s).length===r.utf8_bytes);}
 const source=docs[input.source_path],p=inspectLeanSource(source),headers=JSON.parse(docs["complete_headers.json"]),deps=JSON.parse(docs["dependency_bindings.json"]),core=JSON.parse(docs["evidence/accepted514_core.json"]);
 ck("own_hash",sha256(source)===input.source_pin.sha256);ck("imports",eq(p.imports,input.registry.imports));ck("three_audits",p.audits.length===3&&eq(p.audits,input.registry.endpoints));ck("four_declarations",Object.keys(p.declarations).length===4);ck("no_admit",!/(^|\s)(sorry|admit)(\s|$)/m.test(source));ck("no_new_axiom",!/^\s*(axiom|opaque)\b/m.test(source));ck("limits",source.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option maxRecDepth 10000"));
 for(const[n,d]of Object.entries(p.declarations))ck("complete_header:"+n,eq(d,headers.declarations[n]));
 ck("core514",core.pairs.length===514);ck("nineteen_api_snapshots",deps.accepted514_api_tuples.length===19);
 for(const r of deps.support_files){const s=docs[r.path];ck("support_sha:"+r.path,sha256(s)===r.sha256);ck("support_imports:"+r.path,eq(inspectLeanSource(s).imports,r.imports));if(r.accepted514_tuple){const a=core.pairs.find(x=>x.module===r.accepted514_tuple.module);ck("accepted_tuple:"+r.path,eq(a,r.accepted514_tuple)&&a.source_sha256===r.sha256);}}
 for(const r of [...deps.direct_imports,...deps.verified_transitive_inputs]){const q=JSON.parse(docs[r.receipt_path]);ck("receipt_sha:"+r.module,sha256(docs[r.receipt_path])===r.receipt_sha256);ck("receipt_source:"+r.module,sha256(docs[r.source_path])===q.source_sha256&&q.source_sha256===r.source_sha256);ck("compile:"+r.module,q.steps.some(x=>x.name==="compile"&&x.exit_code===0));ck("kernel:"+r.module,q.steps.some(x=>x.name==="official_kernel_replay"&&x.exit_code===0));ck("pass:"+r.module,q.passed&&q.source_unchanged&&q.axiom_audit_passed&&q.olean_sha256===r.object_sha256);ck("audits:"+r.module,Object.keys(q.axioms).length===inspectLeanSource(docs[r.source_path]).audits.length&&Object.values(q.axioms).every(a=>a.every(n=>["propext","Classical.choice","Quot.sound"].includes(n))));}
 ck("direct_order",eq(deps.direct_imports.map(x=>x.module),p.imports));
 const cur=inspectLeanSource(docs["support/RootEightPhaseNineteenSeventeenSecondThree.lean"]),old=inspectLeanSource(docs["evidence/second_three/original_failed_99f5_source.lean.txt"]);
 for(const[n,d]of Object.entries(old.declarations))ck("210_header:"+n,cur.declarations[n]?.header===d.header);ck("210_audits",eq(cur.audits,old.audits));
 const f=JSON.parse(docs["evidence/second_three/original_failed_99f5_receipt.json"]),c=JSON.parse(docs["evidence/second_three/receipt.json"]);
 ck("failed99_history",f.passed===false&&f.steps.some(x=>x.name==="compile"&&x.exit_code!==0)&&f.source_sha256===sha256(docs["evidence/second_three/original_failed_99f5_source.lean.txt"]));
 ck("failed99_log",f.steps.find(x=>x.name==="compile").log_sha256===sha256(docs["evidence/second_three/original_failed_99f5_compile.log"]));
 ck("current210_log",c.steps.find(x=>x.name==="compile").log_sha256===sha256(docs["evidence/second_three/compile.log"]));
 ck("current210_replay_log",c.steps.find(x=>x.name==="official_kernel_replay").log_sha256===sha256(docs["evidence/second_three/official_kernel_replay.log"]));
 for(const a of deps.private_api_reuse)ck("private_API:"+a.macro,!!inspectLeanSource(docs[a.snapshot]).declarations[a.name]);
 const oh=cur.declarations["UniformCapLeftTailDynamics.PhaseNineteenSeventeenSecondThree.returning_nine_nine_seventeen_second_three"].header;
 const oc=oh.slice(oh.indexOf("    PhaseFifteenNineteenHeadTrace Q V B ∧")).replace(/ :=$/,"");
 ck("same_B_literal_prefix",p.declarations["UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenLate.returning_nine_nine_seventeen_head31"].header.includes(oc+" ∧"));
 const markers=["(hmap : phase24Prefix E=Z++[4])","(hm28 : phase28Prefix W=A++[10])","(hm30 : phase30Prefix D=6::Z)","(hZtail : exitCarry Z.tail.reverse 0=1)","(hAtail : exitCarry A.tail.reverse 1=0)","let k := exitCarry U.reverse 1","let e := exitCarry R.reverse 1","let c := exitCarry V.reverse 1","let q := exitCarry M.reverse 0","have hsdiv : (s+q)/10=1","have hsmod : s%10=s-10","have hy : (Q 25).tail.headD 0=10+k","nine_nine_late_head31_support _ _ _ hs31","simp only [phase24Prefix,hhi,htr] at hh","simp only [phase28Prefix,hhi] at hh","simp only [phase30Prefix,hhiD,hsr,hsdiv] at hh"];
 markers.forEach((m,i)=>ck("actual_word_port:"+i,source.includes(m)));
 const delta=JSON.parse(docs["history/prepublication_staging_delta.json"]);let inv=source;for(const[a,b]of [...delta.replacements].reverse())inv=inv.replace(b,a);
 ck("unexecuted_inverse",inv===docs["history/initial_unexecuted_03af.lean.txt"]);
 ck("unexecuted_headers",eq(Object.fromEntries(Object.entries(inspectLeanSource(inv).declarations).map(([n,d])=>[n,d.header])),Object.fromEntries(Object.entries(p.declarations).map(([n,d])=>[n,d.header]))));
 ck("no_native_by_author",deps.source_author_native_calls===0&&deps.source_author_accepted_replay_calls===0&&deps.source_author_intake_calls===0);
 return {schema:"p196-phase23-seventeen-late-data-validation/v1",status:checks.every(x=>x.pass)?"PASS_DATA_ONLY":"FAIL_DATA_ONLY",execution_context:"CLOUD_V8_TEXT_AND_HASH_ONLY",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
