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



function sha1bytes(input){const b=input.slice(),n=b.length; b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let j=3;j>=0;j--)b.push((hi>>>(j*8))&255);for(let j=3;j>=0;j--)b.push((lo>>>(j*8))&255);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=new Array(80);for(let t=0;t<16;t++)w[t]=((b[o+4*t]<<24)|(b[o+4*t+1]<<16)|(b[o+4*t+2]<<8)|b[o+4*t+3])>>>0;for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1)>>>0;let [a,c,d,e,f]=h;for(let t=0;t<80;t++){let g,k;if(t<20){g=(c&d)|((~c)&e);k=0x5a827999;}else if(t<40){g=c^d^e;k=0x6ed9eba1;}else if(t<60){g=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{g=c^d^e;k=0xca62c1d6;}const z=(rol(a,5)+g+f+k+w[t])>>>0;f=e;e=d;d=rol(c,30)>>>0;c=a;a=z;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])>>>0);}return h.map(x=>x.toString(16).padStart(8,"0")).join("");}function gitBlobOfText(t){const b=utf8(t);return sha1bytes(utf8("blob "+b.length+"\0").concat(b));}
function extractTarget(s,n,k="body"){const re=new RegExp("^(?:(?:private|noncomputable) )*(?:def|abbrev|theorem|structure) "+n+"(?=\\s|\\()","m"),m=re.exec(s);if(!m)throw Error("Missing "+n);const tail=s.slice(m.index);if(k==="header"){const p=tail.indexOf(":=");if(p<0)throw Error("No header delimiter "+n);return tail.slice(0,p+2);}const stop=/\n(?=(?:(?:private|noncomputable) )*(?:def|abbrev|theorem|structure|namespace|end|macro)\b|#print\b|\/--|\/-!)/;const q=stop.exec(tail.slice(1));return(q?tail.slice(0,q.index+1):tail).trimEnd();}
function reviewPhase52(input) {
 const c=[];const ck=(name,pass)=>c.push({name,pass:!!pass}); const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=t=>({git_blob:gitBlobOfText(t),sha256:sha256(t),bytes:utf8(t).length});
 const src=input.files["RootEightPhaseFiftyTwoSeventeenHeadRaw.lean"],s=input.scope,p=inspectLeanSource(src);
 ck("subject exact identity",eq(pin(src),s.source)); ck("four new complete bodies",Object.keys(p.declarations).length===4);
 ck("three exact public audit requests",eq(p.audits,s.audits));ck("three exact imports",eq(p.imports,s.direct_imports));
 const clean=stripLeanCommentsAndStrings(src);ck("no proof holes or new axioms",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(clean)&&!/^\s*(?:axiom|unsafe)\b/m.test(clean));
 for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])ck("unchanged fixed option "+o,src.includes("set_option "+o));
 ck("core614 full identity",sha256(input.core_text)===s.authority.sha256&&utf8(input.core_text).length===s.authority.bytes&&input.core.accepted_count===614);
 const by=new Map(input.core.pairs.map((r,i)=>[r.module,{row:r,ordinal:i+1}]));
 ck("actual sole author parent",input.commit.parents.length===1&&input.commit.parents[0].sha===input.binding.sole_parent);
 ck("actual author commit and tree",input.commit.sha===input.binding.commit&&input.commit.commit.tree.sha===input.binding.tree);
 ck("nineteen exact added-only paths",input.commit.files.length===19&&input.commit.files.every(f=>f.status==="added"&&f.deletions===0));
 for(const r of input.binding.files){
  const t=input.files[r.path],a=input.commit.files.find(x=>x.filename===input.binding.prefix+"/"+r.path);
  ck("current exact path/blob "+r.path,!!a&&a.sha===r.git_blob);
  ck("complete exact current content "+r.path,typeof t==="string"&&eq(pin(t),{git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes}));
 }
 const manifest=JSON.parse(input.files["manifest.json"]);
 for(const r of manifest.files)ck("manifest complete exact content "+r.path,eq(pin(input.files[r.path]),{git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes}));
 for(const r of input.suppliers){
  const t=input.files[r.path],a=by.get(r.module);
  ck("full accepted supplier "+r.module,eq(pin(t),{git_blob:r.source_git_blob,sha256:r.source_sha256,bytes:r.source_bytes}));
  ck("accepted tuple and ordinal "+r.module,!!a&&a.ordinal===r.ordinal&&a.row.source_sha256===r.source_sha256&&a.row.object_sha256===r.object_sha256&&eq(inspectLeanSource(t).imports,a.row.imports));
 }
 for(const a of input.contracts.project){
  const t=a.kind==="new_theorem"?src:input.files[input.suppliers.find(r=>r.module===a.module).path];
  const n=a.name.split(".").pop(),text=extractTarget(t,n,a.kind==="definition"?"body":"header");
  ck("complete exact project contract "+a.name,text===a.text&&sha256(text)===a.sha256);
  if(a.kind==="new_theorem")ck("complete exact new body "+a.name,sha256(extractTarget(t,n))===a.body_sha256);
 }
 for(const a of input.contracts.standard){const t=input.files[a.source_path];ck("full standard source pin "+a.name,sha256(t)===a.source_sha256&&gitBlobOfText(t)===a.source_git_blob);ck("actual standard declaration "+a.name,t.includes(a.text)&&sha256(a.text)===a.sha256);}
 ck("exact full row definition",extractTarget(src,"HeadRows")===input.defs.HeadRows);
 ck("pure accepted445 identifier alias",src.includes(input.defs.macro)&&input.defs.macro.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore")&&input.defs.macro.includes("RootEightPhaseFifteenTwelveOneSecond")&&!input.defs.macro.includes("eval"));
 const seen=new Set(),missing=[],stack=[...p.imports];while(stack.length){const m=stack.pop();if(!m.startsWith("P196.")||seen.has(m))continue;const a=by.get(m);if(!a){missing.push(m);continue;}seen.add(m);stack.push(...a.row.imports);}
 ck("exact83 accepted reachable inputs",seen.size===83&&missing.length===0&&input.closure.pairs.length===83);
 ck("maximum ordinal445",Math.max(...[...seen].map(m=>by.get(m).ordinal))===445);
 ck("complete ordered closure tuples",eq(input.core.pairs.filter(r=>seen.has(r.module)),input.closure.pairs));
 for(const r of input.closure.pairs)ck("current accepted pair "+r.module,eq(by.get(r.module).row,r));
 for(const [n,t]of input.source_fragments)ck(n,src.includes(t));
 const fail=c.filter(x=>!x.pass);return{schema:"p196-independent-source-data-checks/v1",checks:c,count:c.length,passed:c.length-fail.length,failed:fail.length,status:fail.length?"FAIL":"PASS",native:false,accepted_replay:false,scalar_enumeration_executed:false};
}
export { reviewPhase52 };
