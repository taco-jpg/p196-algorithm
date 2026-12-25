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



function validateLateJoin(I){
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const s=I.current_source,o=I.original_source,info=inspectLeanSource(s),old=inspectLeanSource(o);
 ck("exact current source hash",sha256(s)==="18ae2bf56db863668d0891ac2d1cb9f37e1fac2214333e69b62e73fb7fd4a0a5");
 ck("exact current source size",utf8(s).length===9684);
 ck("exact unexecuted predecessor hash",sha256(o)==="ab8894371a440e3f12bf5b116af2c6ff43f80647de94cbff4b42f5c016063afb");
 const from="      Q h R z hz hrow10 V B htrace\n",to="      Q h R z hz hrow10 V B htrace hs hv\n";
 ck("unique original call site",o.split(from).length===2);
 ck("exact six-byte corrective delta",s===o.replace(from,to)&&utf8(s).length-utf8(o).length===6);
 ck("unchanged imports",JSON.stringify(info.imports)===JSON.stringify(old.imports));
 ck("exact two direct imports",JSON.stringify(info.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneThirteenTwelveHeads","P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFront"]));
 for(const [name,d] of Object.entries(old.declarations))ck("unchanged source header "+name,d.header===info.declarations[name]?.header);
 const eps=["UniformCapLeftTailDynamics.ThirteenTwelveFourthHeads.aligned_one_zero_phase8_head_filter","UniformCapLeftTailDynamics.returning_phase10_twelve_one_thirteen_twelve_phase7_fourth_heads"];
 ck("two exact audited endpoints",JSON.stringify(info.audits)===JSON.stringify(eps));
 ck("all three theorem declarations retained",Object.keys(info.declarations).length===3);
 const prior=I.interface_report;
 ck("entire previous physical conclusion retained",prior.literal_prior_conclusion_retained);
 ck("all65 previous constructor fields retained",prior.prior_constructor_count===65&&prior.prior_constructor_literal_fields_retained);
 ck("only two new output fields appended",JSON.stringify(prior.appended_fields)===JSON.stringify(["hFourth.1","hFourth.2"]));
 const projection=prior.opening_projection;
 ck("opening statement has123 flattened fields",projection.fields.length===123);
 ck("opening source constructor has123 fields",projection.constructor.length===123);
 ck("current projection pattern has123 fields",projection.pattern.length===123);
 ck("bound at exact position121",projection.bound_index===121&&projection.pattern[121]==="hbound");
 ck("projected proposition is the actual F7 upper bound",projection.fields[121].text==="F7.headD 0≤16"&&projection.constructor[121]==="hFbound");
 ck("remaining terminal field is retained in pattern",projection.pattern[122]==="_"&&projection.constructor[122]==="hFbound15");
 ck("existing producer receives both explicit hypotheses",s.includes(to));
 const br=inspectLeanSource(I.b12_source).declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_thirteen_twelve_phase9_heads"].header;
 ck("old API has explicit hs",br.includes("(hs : (Q 7).tail.headD 0=13)"));
 ck("old API has explicit hv",br.includes("(hv : (Q 7).tail.tail.headD 0=12)"));
 const pins=[["b12_source","730da616b4d95f1f0c94a7c2d557d9036407cc277bff2e9c0b01c8e2ea4cf8c3"],["opening_source","85f368314d184644f4fc01c584b32242c99a3ec375cf1e43eead4258191c29a0"],["b12_review_text","76f4f58d3985bf0beedd56f6e1ed7951c9feeb978e8539aa8684b5e18fa5501c"],["next_fronts_source","7ccad4c52da71fd670bf62b59e294b17e7e91912ce4a8ddbffa8df43d4738289"]];
 for(const [key,hash] of pins)ck("exact dependency/review pin "+key,sha256(I[key])===hash);
 ck("accepted NeutralRunInverse source pin",sha256(I.neutral_source)===I.accepted_neutral_tuple.source_sha256);
 ck("accepted NeutralRunInverse object pin",I.accepted_neutral_tuple.object_sha256==="2bbbc9fa30fbfc78b2aa08f50b8c638066d806619754ed18e5a5ef5f3bf255ce");
 ck("accepted NeutralRunInverse imports",JSON.stringify(inspectLeanSource(I.neutral_source).imports)===JSON.stringify(I.accepted_neutral_tuple.imports));
 const required=[
"let c := exitCarry J.reverse 0",
"let K := N152CarrySeparation.NeutralRunInverse.aligned J ((f+1)/10) 0++[8]",
"let k := exitCarry K.reverse 0",
"have hEword : E=e::K",
"have hFr' : (f+c)/10=1",
"have hEr : exitCarry (e::K).reverse 0=(e+k)/10",
"have hd : d=e%10+(6+(e+k)/10)%10",
"(hfull : phase8Residual E 0 6=D++[16])",
"(hEfull : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])",
"| nil => exact False.elim (hFne rfl)",
"| nil => exact False.elim (hDne rfl)",
"have hrow7' : Q 7=8::13::12::F",
"returning_phase0_seven_thirteen_twelve_complete_front Q h F hrow7'",
"F E D hF hFne hupper hE hDne hFr0 hEfull1 hfull6 hset",
"have hports : x=6 ∧ k=0 ∧ l=1 ∧ exitCarry F.reverse 0=1"
];
 for(const x of required)ck("exact actual-word/port expression "+x,s.includes(x));
 ck("phase8 residual retains actual terminal8",I.edges_source.includes("List.zipWith (·+·) (digits E k++[8+exitCarry E k])"));
 ck("phase8 residual retains preceding coefficient and reverse0 scan",I.edges_source.includes("((x+exitCarry E.reverse 0)%10::(digits E.reverse 0).reverse)"));
 ck("four-front actual13/12 row retains reverseF0=1",I.next_fronts_source.includes("x=6 ∧ k=0 ∧ e=0 ∧ v=12 ∧ d=1"));
 ck("reviewed late contract has exact five D heads",I.b12_source.includes("d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=15"));
 ck("new head set has exact five F heads",s.includes("f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=16"));
 const rows=["f=11 ∧ c=1 ∧ e=4 ∧ d=10","f=12 ∧ c=0 ∧ e=5 ∧ d=11","f=12 ∧ c=1 ∧ e=6 ∧ d=12","f=13 ∧ c=0 ∧ e=7 ∧ d=13","f=14 ∧ c=0 ∧ e=9 ∧ k=0 ∧ d=15","f=16 ∧ c=0 ∧ e=13 ∧ d=10","f=16 ∧ c=1 ∧ e=14 ∧ d=11"];
 for(const row of rows)ck("literal correlated row "+row,s.includes(row));
 ck("scalar proof keeps actual f outlet",(s.includes("(hFr : (f+c)/10=1)")));
 ck("scalar proof keeps actual e outlet",(s.includes("(hd : d=e%10+(6+(e+k)/10)%10)")));
 ck("public linked carry is actual F tail",info.declarations[eps[0]].header.includes("(exitCarry F.tail.reverse 0)"));
 ck("public linked carry is actual E tail",info.declarations[eps[0]].header.includes("(exitCarry E.tail.reverse 0)"));
 for(const t of ["open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge","set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])ck(t,s.includes(t));
 for(const r of [/\bsorry\b/,/\badmit\b/,/^\s*axiom\s/m,/\bnative_decide\b/,/\bby_contra\b/,/\bNat\.reduceEq\b/,/\brw\s*\[[^\]]*Nat\.reduce/,/\brw\s*\[[^\]]*\]\s*;\s*decide/])ck("excluded source construct "+r,!r.test(s));
 return {schema:"p196-late-thirteen-twelve-cap-data-validation/v1",status:checks.every(c=>c.pass)?"PASS_CLOUD_SOURCE_AND_INTERFACE_CHECKS":"FAIL",check_count:checks.length,passed:checks.filter(c=>c.pass).length,checks,current_source_sha256:sha256(s),compiler_calls:0,native_calls:0,proof_calls:0,numerical_queries:0,object_reads:0,scope:"Independent source identity and API transport checks; mathematical source review is recorded separately. No native acceptance."};
}

function validateLateJoinFinal(i){
  const r=validateLateJoin(i), checks=r.checks.slice();
  const add=(name,pass)=>checks.push({name,pass:Boolean(pass)});
  const c=i.actual_candidate_commit,m=JSON.parse(i.current_manifest_text),current=i.current_packet;
  add("Actual current successor commit and tree",c.sha==="3898c24ef6fae7c3b2ae5feafe8c6ee61897497f"&&c.tree.sha==="775b049e85f448da3dc7cf70f4b196ec28594688");
  add("Both actual ordered source/history parents retained",JSON.stringify(c.parents.map(x=>x.sha))===JSON.stringify(["97a6873da8257ffea611fd8e6353aa193e69b83c","e8c924cef22ccf8062e402088562f2246a189ade"]));
  add("Exact twelve-file actual scope",Object.keys(current).length===12&&JSON.stringify(Object.keys(current).sort())===JSON.stringify([...m.files.map(x=>x.path),"manifest.json"].sort()));
  add("All eleven listed author file hashes and UTF8 sizes",m.files.every(x=>sha256(current[x.path])===x.sha256&&utf8(current[x.path]).length===x.bytes));
  add("Current source snapshot equals exact current blob readback",current["RootEightThirteenTwelveFourthHeads.lean"]===i.current_source);
  add("Original unexecuted full source preserved",current["history/ab889_unexecuted/RootEightThirteenTwelveFourthHeads.lean"]===i.original_source);
  add("All source headers unchanged in current author packet",current["complete_headers.json"]===i.original_headers_text);
  add("Both dependency snapshots remain exact",current["dependencies/B12Heads.lean.txt"]===i.b12_source&&current["dependencies/OpeningFront.lean.txt"]===i.opening_source);
  const sr=JSON.parse(current["author_source_report.json"]);
  add("Current author report updated to corrected source",sr.source_sha256===sha256(i.current_source)&&sr.bytes===9684&&sr.opening_constructor_fields===123&&sr.bound_field_index===121);
  const pc=JSON.parse(current["proof_only_successor.json"]);
  add("Six-byte preventive correction recorded without own failure",pc.lean_byte_delta===6&&pc.statement_headers_unchanged===true&&pc.compiler_calls===0&&pc.status==="SOURCE_ONLY_NATIVE_PENDING");
  add("Current build recipe supplies exact missing hypotheses",current["build_source.py"].includes("obtain=obtain.replace('Q h R z hz hrow10 V B htrace','Q h R z hz hrow10 V B htrace hs hv')"));
  add("Current full opening independent review exact",sha256(i.opening_independent_review_text)==="8c44df579da25ec322f1ad0985c3e3a6aa0248306359c1f6da8e00c9575f8951");
  const or=JSON.parse(i.opening_independent_review_text);
  add("Opening peer reviewed the same source and author commit",or.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API"&&or.candidate.source_sha256===sha256(i.opening_source)&&or.candidate.commit==="e8c924cef22ccf8062e402088562f2246a189ade");
  add("Opening review retains both direct dependency native gates",or.scope.own_native_status==="PENDING"&&or.scope.direct_pending_sources.length===2);
  add("Actual12 current tree and content bindings",i.actual_readbacks.length===12&&i.actual_readbacks.every(x=>x.exact===true&&sha256(current[x.path])===x.sha256&&utf8(current[x.path]).length===x.utf8_bytes));
  add("Full input bundle accepted context remains488",i.accepted488_core_sha256==="910d97066c6dcccb92f58b4fb3bcd524320f50a17dff3e123452d26ff948e42c");
  add("Reviewer own-source independence boundary explicit",i.opening_dependency_review_status.includes("Env")&&i.opening_dependency_review_status.includes("Cap authored"));
  return {...r,schema:"p196-thirteen-twelve-fourth-heads-cap-final-validation/v1",status:checks.every(x=>x.pass)?"PASS_CLOUD_SOURCE_AND_INTERFACE_CHECKS":"FAILED_CLOUD_SOURCE_REVIEW_CHECK",check_count:checks.length,passed:checks.filter(x=>x.pass).length,checks,current_source_commit:c.sha,current_source_tree:c.tree.sha,actual_source_packet_files:12,opening_review_adopted_exactly:true,own_and_transitive_native_acceptance:"PENDING"};
}
