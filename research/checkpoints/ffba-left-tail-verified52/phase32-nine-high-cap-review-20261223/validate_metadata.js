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



function validate(files,binding,actual){
 const checks=[];
 const ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const srcPath="RootEightPhaseThirtyTwoNineHighSources.lean";
 const src=files[srcPath], ins=inspectLeanSource(src);
 const registry=JSON.parse(files["registry.json"]);
 const manifest=JSON.parse(files["manifest.json"]);
 const dep=JSON.parse(files["accepted_dependency_bindings.json"]);
 const core=JSON.parse(files["authority/core580.json"]);
 const ann=JSON.parse(files["authority/accepted581_new_original_pass.json"]);
 const a580=JSON.parse(files["authority/accepted580_review.json"]);
 const a581=JSON.parse(files["authority/accepted581_review.json"]);
 const pre=JSON.parse(files["prerequisite_binding.json"]);
 const peer=JSON.parse(files["adopted_reviews/phase32_nine_environment_review.json"]);
 ck("source fixed SHA256",sha256(src)==="866f92947d5fd953185763340c20aed3e7e0804eb2176e9bc633de994ffcc67a");
 ck("source fixed UTF8 bytes",utf8(src).length===7952);
 ck("source exact sole import",eq(ins.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoNineSources"]));
 ck("three full audit endpoints",eq(ins.audits,registry.endpoints)&&ins.audits.length===3);
 ck("four theorem declarations",Object.keys(ins.declarations).length===4);
 ck("no proof placeholders or new axioms",!/(?:\bsorry\b|\badmit\b|\baxiom\s|\bunsafe\s|native_decide|\bby_contra\b)/.test(stripLeanCommentsAndStrings(src)));
 ck("literal bounded namespace opened",src.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge"));
 ck("accounting namespace opened",src.includes("open N76UniformCapAccounting Agent2Exterior"));
 ck("fixed finite source settings",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>src.includes(x)));
 ck("registry source metadata",registry.source.sha256===sha256(src)&&registry.source.bytes===utf8(src).length&&registry.source.git_blob==="4d4af845dc998fe0e36baedd74d7b71e5de381f1");
 ck("manifest source metadata",manifest.source.sha256===sha256(src)&&manifest.source.bytes===utf8(src).length);
 ck("own native status remains pending",registry.status==="SOURCE_ONLY_NATIVE_PENDING"&&manifest.status==="SOURCE_ONLY_NATIVE_PENDING");
 ck("author file count",binding.files.length===46&&Object.keys(files).length===46);
 ck("author aggregate byte count",binding.files.reduce((n,r)=>n+r.bytes,0)===631827&&binding.total_bytes===631827);
 const ac=actual.commits||[];
 ck("one actual source commit",ac.length===1&&ac[0].sha===binding.commit&&binding.commit==="1184aefd2a7b2b515b7d9704fa7254986684326e");
 ck("actual source tree",ac[0]?.commit?.tree?.sha===binding.tree&&binding.tree==="1d986332ca14dc1c9c6bd2141a12e69f97833ada");
 ck("actual sole parent",eq(ac[0]?.parents?.map(p=>p.sha),["e3a4708bdff2e1cba3ffd64fde114cb264e40d01"]));
 ck("actual base tree",actual.base_commit?.commit?.tree?.sha===binding.base_tree);
 ck("actual added-only file count",actual.files.length===46&&actual.files.every(r=>r.status==="added"));
 for(const r of binding.files){
   ck("full content hash "+r.path,typeof files[r.path]==="string"&&sha256(files[r.path])===r.sha256);
   ck("full content byte count "+r.path,typeof files[r.path]==="string"&&utf8(files[r.path]).length===r.bytes);
   const ar=actual.files.find(x=>x.filename===binding.prefix+"/"+r.path);
   ck("actual current path/blob "+r.path,ar?.sha===r.git_blob&&ar?.status==="added");
 }
 ck("manifest inventory exact excluding itself",manifest.files.length===45&&manifest.files.every(r=>binding.files.some(b=>b.path===r.path&&b.sha256===r.sha256&&b.bytes===r.bytes&&b.git_blob===r.git_blob)));
 const headers=JSON.parse(files["complete_headers.json"]);
 ck("complete own header inventory",eq(Object.keys(headers),Object.keys(ins.declarations)));
 for(const [n,r] of Object.entries(headers))ck("own complete header "+n,ins.declarations[n]?.header===r.header&&sha256(r.header)===r.sha256);
 ck("historical core exact authoritative count",core.accepted_count===580&&core.pairs.length===580&&sha256(files["authority/core580.json"])===dep.historical_core_sha256);
 ck("prior report binds exact core",a580.outputs["core580.json"].sha256===sha256(files["authority/core580.json"])&&a580.status==="PASS_ORIGINAL_EVIDENCE_ONLY");
 ck("separate newer original record exact",sha256(files["authority/accepted581_new_original_pass.json"])===dep.newer_original_authority_sha256&&a581.outputs["new_original_pass.json"].sha256===dep.newer_original_authority_sha256);
 ck("separate accepted581 context preserves580",ann.accepted_context.count===580&&ann.accepted_context.accepted_core_sha256===dep.historical_core_sha256&&a581.accepted_count===581&&a581.original544_whole_gate_passed===false);
 ck("original581 source/object/receipt status",ann.status==="PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_2_IN_MODULE_AXIOM_AUDITS"&&ann.separate_imported_audit_claimed===false&&ann.receipt_sha256==="772a4968781b66e307b571f895aa0345aea6b86ef0809e74f6d477af5fd5240c");
 ck("seventeen accepted source snapshots",dep.tuples.length===17);
 for(const r of dep.tuples){
   const s=files[r.source_path], si=inspectLeanSource(s);
   ck("accepted full source text "+r.module,sha256(s)===r.source_sha256&&utf8(s).length===r.source_bytes);
   ck("literal imports "+r.module,eq(si.imports,r.imports));
   if(r.module===ann.module){
     ck("accepted581 source/object pair "+r.module,r.source_sha256===ann.source_sha256&&r.object_sha256===ann.object_sha256&&r.original_receipt_sha256===ann.receipt_sha256&&r.imports.every(x=>ann.accepted_context.closure.includes(x)));
   }else{
     const p=core.pairs.find(x=>x.module===r.module);
     ck("accepted580 exact tuple "+r.module,p&&r.source_sha256===p.source_sha256&&r.object_sha256===p.object_sha256&&eq(r.imports,p.imports));
   }
 }
 const apis=JSON.parse(files["api_contracts.json"]);
 ck("ten complete API contracts",apis.length===10);
 for(const a of apis){
   const s=files[a.path], si=inspectLeanSource(s);
   ck("complete supplier header "+a.name,si.declarations[a.name]?.header===a.header&&sha256(a.header)===a.header_sha256&&sha256(s)===a.source_sha256);
 }
 const defs=JSON.parse(files["complete_definitions.json"]);
 ck("fourteen full defining texts",defs.length===14);
 for(const d of defs)ck("complete defining text "+d.name,files[d.path].includes(d.full_text)&&sha256(d.full_text)===d.sha256);
 const macros=JSON.parse(files["api_macro_contracts.json"]);
 ck("three exact private macro contracts",macros.length===3);
 for(const m of macros){
  ck("full macro expansion "+m.name,files[m.path].includes(m.complete_macro)&&sha256(files[m.path])===m.source_sha256);
  ck("complete private target "+m.name,!!inspectLeanSource(files[m.target_path]).declarations[m.target_name]);
 }
 ck("exact unchanged pending parent",sha256(files["prerequisite/RootEightPhaseThirtyTwoNineSources.lean"])===pre.source.sha256&&pre.source.sha256==="080716d1e588ad46b552a4ae652f5c1652c681c135e9fd543c383ef2443716e2"&&pre.accepted_object_sha256===null&&pre.original_success_receipt===null);
 ck("full parent peer adopted",sha256(files["adopted_reviews/phase32_nine_environment_review.json"])===pre.independent_peer.review_sha256&&peer.subject.sha256===pre.source.sha256&&peer.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API"&&peer.correction_requested===false);
 ck("parent publication binding preserved",sha256(files["prerequisite/publication_binding.json"])===pre.publication_binding.sha256);
 ck("parent review current binding preserved",sha256(files["adopted_reviews/phase32_nine_environment_publication_binding.json"])===pre.independent_peer.publication_binding_sha256);
 ck("physical original trace retained",src.includes("SecondNineCompleteTrace Q ∧")&&src.includes("have hkeep := hwhole")&&src.includes("refine ⟨hkeep,T,R,A"));
 ck("raw original nine-source result retained",src.includes("NineEarlierSources 1 S M A ∧")&&src.includes("have hkeep := hsource"));
 ck("actual low quotient retained",src.includes("digits M ((f+u/10)/10)")&&src.includes("padded_tail_head_lower M ((f+u/10)/10)"));
 ck("terminal16 and actual source ports retained",src.includes("phase32AfterSecond R 17 1=A++[16]")&&src.includes("exitCarry T.reverse 0=0 ∧ exitCarry T 0=0"));
 ck("whole-word physical prefixes retained",["Q 31=8::15::8::T","Q 32=17::10::17::R","Q 33=12::9::9::A"].every(x=>src.includes(x)));
 ck("actual complete charge retained",src.includes("(alternatingSum (9::A)+8*paritySign (9::A).length)%11=1"));
 ck("nil source and output boundaries explicit",src.includes("change (10:Nat)=15 at hh")&&src.includes("| nil => exact False.elim (hKne rfl)"));
 ck("no artificial nonempty T R A premises",!src.includes("(hTne : T≠[])")&&!src.includes("(hRne : R≠[])")&&!src.includes("(hAne : A≠[])"));
 const report={schema:"p196-independent-text-data-validation/v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",check_count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),execution_context:"CLOUD_V8_TEXT_DATA_ONLY",checks};
 return report;
}
