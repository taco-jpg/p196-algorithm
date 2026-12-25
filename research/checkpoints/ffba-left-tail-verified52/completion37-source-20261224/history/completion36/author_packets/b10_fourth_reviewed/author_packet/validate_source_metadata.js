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




function validateB10Fourth(input){
 const {files,coreText}=input, checks=[];
 const check=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw new Error(name);};
 const man=JSON.parse(files["manifest.json"]),src=files[man.source_file],p=inspectLeanSource(src);
 const deps=JSON.parse(files["dependency_bindings.json"]),contracts=JSON.parse(files["api_contracts.json"]);
 const stmts=JSON.parse(files["endpoint_statements.json"]),pres=JSON.parse(files["interface_preservation.json"]);
 const clean=stripLeanCommentsAndStrings(src),core=JSON.parse(coreText),coreByName=new Map(core.pairs.map(x=>[x.module,x]));
 check("exact final source hash",sha256(src)===man.source_sha256,man.source_sha256);
 check("exact final source bytes",utf8(src).length===man.source_utf8_bytes,man.source_utf8_bytes);
 check("direct import equality",JSON.stringify(p.imports)===JSON.stringify(man.imports),p.imports);
 check("three audit endpoints",p.audits.length===3&&JSON.stringify(p.audits)===JSON.stringify(man.endpoints),p.audits);
 check("registry equality",JSON.stringify(Object.values(JSON.parse(files["axiom_registry.json"])).flat())===JSON.stringify(p.audits),null);
 for(const e of stmts.endpoints)check("full header "+e.endpoint,p.declarations[e.endpoint]?.header===e.header,e.endpoint);
 check("no proof holes/evaluator",!/\b(?:sorry|admit|native_decide|run_tac|unsafe|axiom)\b|#eval|#reduce/.test(clean),null);
 check("no finite census",!/\bFin\s+\d|decide\s+\+kernel/.test(clean),null);
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check(option,clean.split(option).length-1===2,2);
 check("Accounting namespace on physical endpoint",clean.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"),null);
 const supportByHash=new Map();
 for(const [path,t] of Object.entries(files))if(path.endsWith(".lean")||path.endsWith(".lean.txt"))supportByHash.set(sha256(t),{path,text:t,parsed:inspectLeanSource(t)});
 for(const c of contracts){
   const s=supportByHash.get(c.source_sha256);check("API support source "+(c.endpoint||c.definition),!!s,c.source_sha256);
   if(c.header)check("exact API header "+c.endpoint,s.parsed.declarations[c.endpoint]?.header===c.header,s.path);
   else check("exact definition "+c.definition,s.text.includes(c.exact_text),s.path);
 }
 check("exact accepted488 context",sha256(coreText)===deps.accepted_context.core_sha256&&core.pairs.length===488,deps.accepted_context);
 for(const row of deps.accepted_supports){
   const a=coreByName.get(row.module),s=supportByHash.get(row.source_sha256);
   check("accepted source/object/import tuple "+row.module,!!a&&a.source_sha256===row.source_sha256&&a.object_sha256===row.object_sha256&&JSON.stringify(a.imports)===JSON.stringify(row.imports),row);
   check("accepted support complete source "+row.module,!!s,row.source_sha256);
   check("accepted support imports "+row.module,JSON.stringify(s.parsed.imports)===JSON.stringify(row.imports),row.imports);
 }
 const direct=deps.direct[0],dsrc=files["support_sources/RootEightPhaseTenTwoSevenNineHeadBounds.lean.txt"];
 check("direct pending source exact",sha256(dsrc)===direct.source_sha256,direct.source_sha256);
 check("direct source pending in488",!coreByName.has(direct.module)&&direct.status==="REVIEWED_SOURCE_NATIVE_PENDING",direct.module);
 const priorReview=JSON.parse(files["adopted_reviews/acc9_cap_review.json"]);
 check("exact adopted acc9 review",sha256(files["adopted_reviews/acc9_cap_review.json"])===direct.review_sha256&&priorReview.candidate.source_sha256===direct.source_sha256,direct.review_sha256);
 check("acc9 review is static",priorReview.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API",priorReview.status);
 const physical=p.declarations["UniformCapLeftTailDynamics.returning_phase10_two_early_branch_phase7_fourth_bounds"].header;
 const priorPhysical=inspectLeanSource(dsrc).declarations[pres.prior_endpoint].header;
 const oldC=priorPhysical.slice(priorPhysical.indexOf("    let V")).replace(/\s*:=\s*$/,"");
 const newC=physical.slice(physical.indexOf("    let V"));
 check("complete prior conclusion preserved literally",newC.startsWith(oldC+" ∧\n"),null);
 check("preservation metadata exact",pres.prior_complete_conclusion===oldC&&pres.prior_complete_conclusion_sha256===sha256(oldC),pres.prior_complete_conclusion_sha256);
 check("same B selected once",(clean.match(/returning_phase10_two_early_branch_phase9_bounds Q h R z hz hrow10/g)||[]).length===1,null);
 check("same actual full trace supplied",(clean.match(/returning_phase10_two_seven_phase9_head_bounds Q h R A T z hz hrow10 htrace/g)||[]).length===1,null);
 check("complete terminal8 retained",clean.includes("aligned F 1 0++[8]")&&clean.includes("aligned G ((f+1)/10) 0++[8]"),null);
 check("complete terminal16 retained",clean.includes("phase8Residual E x=D++[16]"),null);
 check("actual source reverse carry",clean.includes("let c := exitCarry G.reverse 0"),null);
 check("actual aligned reverse-tail carry",clean.includes("let e := exitCarry C.reverse 0"),null);
 check("actual aligned outlet",clean.includes("let q := exitCarry (u::C).reverse 0"),null);
 check("actual quotient used",clean.includes("q=(u+e)/10"),null);
 check("actual reverse membership pointwise",clean.includes("exact List.mem_reverse.mp ha"),null);
 check("both nil source and target controlled",clean.includes("exact False.elim (hFne rfl)")&&clean.includes("exact False.elim (hDne rfl)"),null);
 check("raw zero branch exact outlet",p.declarations[man.endpoints[0]].header.includes("(hFzero : exitCarry F.reverse 0=0)"),null);
 check("raw one branch exact outlet",p.declarations[man.endpoints[1]].header.includes("(hFone : exitCarry F.reverse 0=1)"),null);
 check("old third14 arm retained",physical.includes("PhaseTenEarlyTwoBranchTrace Q V B")&&!physical.includes("(Q 7).tail.tail.headD 0≠14"),null);
 const repair=JSON.parse(files["history/current35_seven_source_repair.json"]),rreview=JSON.parse(files["adopted_reviews/current35_seven_source_repair_review.json"]);
 const current=files["support_sources/RootEightPhaseTenTwoSevenSource.b035.lean.txt"];
 check("current selected transitive source",sha256(current)===repair.current.sha256&&repair.current.sha256===deps.seven_source_history.current35_successor_b035_sha256,repair.current);
 check("current repair review exact",sha256(files["adopted_reviews/current35_seven_source_repair_review.json"])===deps.seven_source_history.current_review_sha256,deps.seven_source_history.current_review_sha256);
 check("current repaired source reviewed",rreview.modules.some(m=>m.current_sha256===repair.current.sha256)&&rreview.status==="PASS_STATIC_EXACT_DELTA_MATHEMATICS_AND_API",rreview.status);
 check("current repaired source native pending",rreview.successor_native_status==="PENDING",rreview.successor_native_status);
 const src35=deps.transitive_current35_context.relevant_sources;
 check("frozen35 direct source unchanged",src35.some(x=>x.module===direct.module&&x.source_sha256===direct.source_sha256),null);
 for(const name of ["RootEightPhaseSevenNextFronts","RootEightPhaseTenTwoSevenPhaseEight","RootEightPhaseTenTwoSevenSource"]){
  const row=src35.find(x=>x.module.endsWith("."+name));check("current35 source bound "+name,!!row&&supportByHash.has(row.source_sha256),row?.source_sha256);
 }
 check("prospective scope outside35",man.selected_in_completion35===false&&man.own_native_status==="NOT_RUN",null);
 return {schema:"p196-b10-fourth-author-text-validation/v1",status:"PASS_SOURCE_TEXT_AND_API_BINDINGS_ONLY",check_count:checks.length,checks,execution:{lean:0,checker:0,proof:0,intake:0,numerical_query:0,accepted_replay:0,object_reads:0},native_status:"NOT_RUN",mathematical_proof_execution:false};
}
