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
function validate(input){
 const rows=[],check=(name,pass,evidence)=>rows.push({name,pass:Boolean(pass),evidence}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),bytes=s=>utf8(s).length,blob=s=>gitBlobOfText(s,utf8);
 const s=input.source,p=input.pin,parsed=inspectLeanSource(s),old=inspectLeanSource(input.history_source),core=JSON.parse(input.core_text),by=new Map(core.pairs.map(x=>[x.module,x]));
 check("source.sha",sha256(s)===p.sha256,sha256(s));check("source.git",blob(s)===p.git_blob,blob(s));check("source.bytes",bytes(s)===7171,bytes(s));
 check("source.module",p.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightElevenNineExclusion",p.module);
 check("source.only_accepted_import",same(parsed.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyHeadExclusion"]),parsed.imports);
 check("source.three_bodies",Object.keys(parsed.declarations).length===3,Object.keys(parsed.declarations));
 check("source.audits",same(parsed.audits,input.headers.map(x=>x.name)),parsed.audits);
 for(const h of input.headers)check("header."+h.name,parsed.declarations[h.name]?.header===h.header,h.header);
 check("source.no_holes",!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac)\b|#eval/.test(s.replace(/^#print axioms.*$/gm,"")),"No proof holes or evaluators");
 for(const [k,v] of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","10000"],["maxHeartbeats","4000000"]])check("option."+k,s.includes("set_option "+k+" "+v),v);
 check("namespace.Accounting",s.includes("open N76UniformCapAccounting"),"Explicit physical predicate namespace");
 check("namespace.LiteralBridge",s.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge"),"Explicit bounded namespace");
 check("registry.module",input.registry.module===p.module&&input.registry.source_sha256===p.sha256,input.registry.module);
 check("registry.endpoint_set",same(input.registry.endpoints.map(x=>x.name),parsed.audits),parsed.audits);
 for(const e of input.registry.endpoints)check("registry.header."+e.name,e.header===parsed.declarations[e.name].header&&e.audit_name===e.name,e.name);
 check("authority.core580",core.accepted_count===580&&core.pairs.length===580&&sha256(input.core_text)==="dce19637a90aaf8c549e5485f772c1541a8ce3b091b9250849ce5f646e8ce8e0",sha256(input.core_text));
 check("authority.no_new_accepted_module",!by.has(p.module),"Subject is not in the historical accepted authority");
 check("authority.supplier_count",input.inputs.accepted_supplier_tuples.length===8,input.inputs.accepted_supplier_tuples.length);
 for(const r of input.inputs.accepted_supplier_tuples){
  const row=by.get(r.module),t=input.suppliers[r.module].text;
  check("supplier.source."+r.module,sha256(t)===r.source_sha256&&r.source_sha256===row.source_sha256,r.source_sha256);
  check("supplier.object."+r.module,r.object_sha256===row.object_sha256,r.object_sha256);
  check("supplier.git."+r.module,blob(t)===r.git_blob,r.git_blob);
  check("supplier.bytes."+r.module,bytes(t)===r.bytes,r.bytes);
  check("supplier.imports."+r.module,same(inspectLeanSource(t).imports,row.imports)&&same(row.imports,r.imports),r.imports);
  check("supplier.index."+r.module,core.pairs[r.core580_index].module===r.module,r.core580_index);
 }
 check("api.count",input.apis.length===14,input.apis.length);
 for(const [i,a] of input.apis.entries()){
  const t=input.suppliers[a.module].text;
  check("api.sha."+i,sha256(a.text)===a.sha256,a.name);
  check("api.body."+i,t.includes(a.text),a.name);
  check("api.source."+i,sha256(t)===a.source_sha256&&blob(t)===a.source_git_blob,a.module);
  if(a.kind==="header"){const d=Object.entries(inspectLeanSource(t).declarations).find(([k])=>k.endsWith("."+a.name));check("api.full_header."+i,d?.[1].header===a.text,a.name);}
 }
 const seen=new Set(),external=new Set(),missing=new Set();
 function visit(mod){if(seen.has(mod)||external.has(mod)||missing.has(mod))return;const row=by.get(mod);if(!row){(mod.startsWith("P196.")?missing:external).add(mod);return;}seen.add(mod);row.imports.forEach(visit);}parsed.imports.forEach(visit);
 check("closure.accepted_only",missing.size===0&&input.inputs.pending_source_dependencies.length===0,[...missing]);
 check("closure.exact_members",same([...seen].sort(),input.inputs.import_closure.accepted_modules),seen.size);
 check("closure.count",seen.size===244,seen.size);
 check("closure.external",same([...external].sort(),["Init","Init.Data.List.Nat.TakeDrop","Lean.PrivateName","Std"]),[...external].sort());
 check("history.source_pin",sha256(input.history_source)===input.delta.before_source.sha256&&blob(input.history_source)===input.delta.before_source.git_blob,input.delta.before_source);
 check("history.inverse",s.replace(input.delta.after_text,input.delta.before_text)===input.history_source,"Sole explicit Nat.zero_add addition");
 check("history.headers",Object.keys(old.declarations).every(k=>old.declarations[k].header===parsed.declarations[k].header),"All three headers unchanged");
 check("history.no_failure_claim",input.delta.observed_compiler_failure===false&&input.delta.native_calls===0,input.delta.observed_compiler_failure);
 check("history.std_reduceAdd",input.standard_simproc_text.includes("reduceAdd ((_ + _ : Nat)) := reduceBin")&&input.standard_simproc_text.includes("let some m ← fromExpr? e.appArg! | return .continue"),"The exact Lean4.19 procedure checks both operands");
 check("history.std_zero_add",input.standard_nat_basic_text.includes("@[simp] protected theorem zero_add"),"Separate standard Nat.zero_add theorem");
 for(const [i,std] of input.inputs.standard_source_checks.entries())check("history.std_sha."+i,sha256(i===0?input.standard_simproc_text:input.standard_nat_basic_text)===std.sha256,std.url);
 const needles=[
  ["factor.full_phase48","phase48Prefix (11::9::N)="],
  ["factor.complete_residual","List.zipWith (·+·) (digits N 1++[2+exitCarry N 1])"],
  ["factor.actual_high_inlet","(((9+exitCarry N.reverse 0)%10)::(digits N.reverse 0).reverse)"],
  ["factor.actual_reverse_bound","have hc : exitCarry (9::N).reverse 0≤1"],
  ["factor.actual_reverse","have hrev : exitCarry (11::9::N).reverse 0=1"],
  ["factor.staged_digits","have hd11 : digits (11::9::N).reverse 0="],
  ["factor.explicit_symbolic_zero","List.cons_append,List.zipWith_cons_cons,Nat.zero_add,"],
  ["raw.complete_terminal4","(hmap : phase48Prefix (11::9::N)=A++[4])"],
  ["raw.output_bounds","(N A : List Nat) (hN : bounded N) (hA : bounded A)"],
  ["raw.empty_output","have hbad : 1+exitCarry (9::N).reverse 0=0"],
  ["raw.singleton_output","have hbad : 1+exitCarry (9::N).reverse 0=4"],
  ["raw.actual_second","have hb : b=1+exitCarry (9::N).reverse 0"],
  ["raw.bounded_actual_tail","exact hA x (List.mem_cons_of_mem 4 (List.mem_cons_of_mem b hx))"],
  ["raw.actual_tail_outlet","have hr : exitCarry T.reverse 0≤1"],
  ["raw.actual_quotient","have hq : (b+exitCarry T.reverse 0)/10=0"],
  ["raw.actual_following","have htail : exitCarry (b::T).reverse 0=0"],
  ["physical.accepted_supplier","have hprior := returning_phase50_head_exclusions Q h"],
  ["physical.complete_trace","have htrace := hkeep.2.2.2.2.2.1"],
  ["physical.preserved_prior","refine ⟨hkeep,hhead,?_⟩"],
  ["physical.actual_input","have hwhole : Q 48=11::9::(Q 48).tail.tail"],
  ["physical.nil_guard","simpa only [hcase,List.headD_nil] using h11"],
  ["physical.singleton_guard","have hz : (0:Nat)=9 := hVhead"],
  ["physical.literal_suffix_bound","have hN : bounded (Q 48).tail.tail"],
  ["physical.complete_map","have hmap : phase48Prefix (11::9::(Q 48).tail.tail)=Q 49++[4]"],
  ["physical.map_identity","(congrArg phase48Prefix hwhole).symm.trans h48map"],
  ["physical.actual_output","(Q 48).tail.tail (Q 49) hN hb49 hmap"],
  ["physical.accepted_head4_port","hhead.2.2.2.2.2.1 hnew.1"],
  ["physical.same_tail_contradiction","(hnew.2.symm.trans hone)"]
 ];
 for(const [name,text] of needles)check(name,s.includes(text),text);
 const physical=input.headers.find(x=>x.name.endsWith(".returning_phase48_eleven_nine_exclusion")).header;
 check("physical.public_contract",physical.includes("Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧\n      ((Q 48).headD 0=11 → (Q 48).tail.headD 0≠9)"),physical);
 check("status.pending",p.status==="SOURCE_ONLY_NATIVE_PENDING"&&input.registry.status==="SOURCE_ONLY_NATIVE_PENDING","Source only; no native result");
 return{schema:"p196-author-source-data-validation/v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",execution_context:"CLOUD_V8_TEXT_HASH_AND_SOURCE_STRUCTURE_ONLY",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows,compiler_calls:0,kernel_calls:0,object_reads:0,archive_reads:0,numerical_census_calls:0,source_execution_calls:0};
}
