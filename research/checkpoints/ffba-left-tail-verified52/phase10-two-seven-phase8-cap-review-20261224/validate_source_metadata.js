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


function validateB10PhaseEightSource(input) {
  const checks = [];
  function check(name, pass) { checks.push({name, passed:!!pass}); }
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const m=JSON.parse(input.files["manifest.json"]);
  const sourcePath="source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwoSevenPhaseEight.lean.txt";
  const s=input.files[sourcePath], parsed=inspectLeanSource(s);
  const byteLength=s=>utf8(s).length;
  check("actual candidate commit",input.candidate.sha==="adfbe5ee46995aeddd9ae15c44bfd2181fb1f5f5");
  check("actual main tree",input.candidate.tree.sha==="71f1bd88051493b447ad9ac193ba633ea5bfbb0f");
  check("actual sole parent",same(input.candidate.parents.map(p=>p.sha),["20729ef1756dcef5ab62f4b94d97e742b7e16b4f"]));
  check("author subtree complete",input.tree.truncated===false && input.tree.tree.filter(e=>e.type==="blob").length===7);
  check("author packet exact file set",same(Object.keys(input.files).sort(),input.tree.tree.filter(e=>e.type==="blob").map(e=>e.path).sort()));
  for (const rb of input.readbacks) {
    const e=input.tree.tree.find(e=>e.path===rb.path);
    check("file content "+rb.path,sha256(input.files[rb.path])===rb.sha256 && byteLength(input.files[rb.path])===rb.utf8_bytes);
    check("file tree "+rb.path,!!e && e.sha===rb.git_blob_sha && e.size===rb.utf8_bytes);
  }
  check("source manifest SHA",sha256(s)===m.source_sha256 && m.source_sha256==="18101665f6b91907915af7e60242cef4f9de7184c831f5fb96e7287472fc9b2e");
  check("source byte count",byteLength(s)===7098 && m.bytes===7098);
  check("ordered imports",same(parsed.imports,m.imports));
  check("exact two audits",same(parsed.audits,m.endpoints) && parsed.audits.length===2);
  check("exact two public theorem headers",Object.keys(parsed.declarations).length===2 && m.endpoints.every(e=>parsed.declarations[e]));
  for(const d of m.dependency_sources) {
    const t=input.files["dependency_source/"+d.file];
    check("dependency text "+d.file,sha256(t)===d.sha256 && byteLength(t)===d.bytes);
  }
  check("accepted439 core identity",input.accepted_count===439 && input.accepted_core_sha256==="dbc7ac56a96907f0a969587a44878f1ac414e6096897f9b826981d3cfc6ce1d7");
  for(const [module,path,objectSha] of [
    ["P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic","dependency_source/RootEightBackwardArithmetic.lean.txt","f4150a5aa58f6f0e3e30c4127f7800e32244b57fae2fc1407843a475da1d90e7"],
    ["P196.UniformCapLeftTailDynamics.RootEightPhaseEightSixteenPrefix","dependency_source/RootEightPhaseEightSixteenPrefix.lean.txt","dd35c4d58bf710e0ece9162e0556fda9e07e34fca792db71754f6b6830fea072"]
  ]) {
    const row=input.accepted_dependencies.find(r=>r.module===module);
    check("accepted tuple "+module,!!row && row.source_sha256===sha256(input.files[path]) && row.object_sha256===objectSha && same(row.imports,inspectLeanSource(input.files[path]).imports));
  }
  const neutral=input.accepted_dependencies.find(r=>r.module==="P196.N152CarrySeparation.NeutralRunInverse");
  check("accepted neutral transitive source",neutral.source_sha256===sha256(input.support.neutral) && neutral.object_sha256==="2bbbc9fa30fbfc78b2aa08f50b8c638066d806619754ed18e5a5ef5f3bf255ce");
  const backward=input.files["dependency_source/RootEightBackwardArithmetic.lean.txt"];
  const privateHeader=inspectLeanSource(backward).declarations["UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair"]?.header;
  check("exact private API arity",privateHeader?.includes("(x k d : Nat)") && privateHeader.includes("(hx : x≤18) (hk : k≤1) (hd : d≤8)") && privateHeader.includes("x=d ∨ x=d+9"));
  check("private-name module and namespace",s.includes(String.fromCharCode(96)+"P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic") && s.includes(String.fromCharCode(96)+"UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair"));
  check("private API exact argument order",s.includes("ffba_two7_phase8_preimage_pair a c 3 ha hc (by decide)"));
  check("exact adopted phase9 review",sha256(input.adopted_phase9_review)==="8bf6d3c4ca621d182b699e3dc93f71b3d85488c10da58527c7a899c285df96bf");
  const prior=JSON.parse(input.adopted_phase9_review);
  check("phase9 review binds exact source",prior.candidate.source_sha256===sha256(input.files["dependency_source/RootEightPhaseTenTwoSevenPhaseNine.lean.txt"]));
  check("phase9 review source-only boundary",prior.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API" && prior.execution.compiler_calls===0);
  check("whole8/9 snapshot exact",sha256(input.support.whole_phase8_9)==="46193cb2abc44e07b5298470aa927cecfa9538e03a6adebf0fd62b0613f2f851");
  check("prior physical snapshot exact",sha256(input.support.b10_physical)==="081c1bc0e62c84080d13063b12fa0f839f0b8cdcc4a5370467910b0cbf7e5ace");
  check("prior physical independent review exact",sha256(input.own_prior_physical_review)==="08c9249ecbdce1c070c63d9da8bdd874c0f09548c221056f7d6567aa60dc8dbf");
  check("whole8/9 independent review exact",sha256(input.whole8_9_env_review)==="edae6f842f1f613074e8ab70e9e8fca2e34b1eb71b6707f0b069b5f850d9a834");
  check("full residual terminal text",s.includes("(digits E (x/10)++[8+exitCarry E (x/10)])") && s.includes("((x+exitCarry E.reverse 0)%10::(digits E.reverse 0).reverse)"));
  check("actual coupled carry equation",s.includes("let c := exitCarry C.reverse 0") && s.includes("let d := exitCarry E.reverse 0") && s.includes("have hcarry : (x+d)/10=c"));
  check("all four claimed front rows",s.includes("(b=4 ∧ x=1 ∧ c=0) ∨ (b=4 ∧ x=10 ∧ c=1)") && s.includes("(b=9 ∧ x=6 ∧ c=0) ∨ (b=9 ∧ x=15 ∧ c=1)"));
  check("original physical variables and theorem application",s.includes("returning_phase10_two_seven_phase9_source Q h R A T z hrow10 htrace"));
  check("raw SAME Q8 and D application",s.includes("(Q 8) D b h8 hDne hb hmap"));
  check("complete residual equality in both headers",m.endpoints.every(e=>parsed.declarations[e].header.includes("phase8Residual E x=D++[16]")));
  check("actual low inlet transport in both headers",m.endpoints.every(e=>parsed.declarations[e].header.includes("(x+(a+1)/10)/10=x/10")));
  check("actual reverse port in both headers",m.endpoints.every(e=>parsed.declarations[e].header.includes("(exitCarry (x::E).reverse 0)")));
  check("explicit empty and singleton W branches",s.includes("cases W with") && s.includes("cases C with") && s.includes("have hf := hs"));
  check("explicit nonempty residual length proof",s.includes("congrArg List.length hfull") && s.includes("List.length_eq_zero_iff.mp"));
  check("no placeholder or unsafe source tactic",!/\b(?:sorry|admit|axiom|native_decide|by_contra|conv_lhs|evalTactic)\b/.test(s));
  check("source-only scope",m.status==="SOURCE_COMPLETE_REVIEW_AND_PROOF_GATES_PENDING" && m.proof_acceptance==="PENDING" && m.outside_completion30===true && m.new_B10_exclusion===false);
  const failed=checks.filter(c=>!c.passed);
  return {schema:"p196-b10-phase8-source-data-review/v1",execution:"FUNCTIONS_V8_TEXT_HASH_METADATA_ONLY",all_passed:failed.length===0,checks,check_count:checks.length,failed,compiler_calls:0,checker_calls:0,native_calls:0,numeric_queries:0,accepted_object_reads:0,source_edits:0};
}
