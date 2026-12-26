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
function validate(input) {
 const rows=[];
 const check=(id,ok,evidence)=>rows.push({id,passed:Boolean(ok),evidence});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), bytes=s=>utf8(s).length, blob=s=>gitBlobOfText(s,utf8);
 const d=input.author,s=input.suppliers,src=d["RootEightPhaseFortyThreeFiveOnePrefix.lean"];
 const m=JSON.parse(d["manifest.json"]),headers=JSON.parse(d["complete_headers.json"]),b=JSON.parse(d["input_bindings.json"]),api=JSON.parse(d["api_contracts.json"]).contracts;
 const core=JSON.parse(input.prior_core_text),own=inspectLeanSource(src),module="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveOnePrefix",ns="UniformCapLeftTailDynamics.PhaseFortyThreeFiveOnePrefix.";
 check("source.sha256",sha256(src)==="5871e7291e175750244c0856461d9ba50bd93bcfd912d3b374df5887fcc25434",sha256(src));
 check("source.bytes",bytes(src)===8865,bytes(src));
 check("source.git_blob",blob(src)==="5edfdca952f4e59459554811740e64a6f54e58fc",blob(src));
 check("source.imports",same(own.imports,b.direct_imports.map(x=>x.module)),own.imports);
 check("source.theorem_count",Object.keys(own.declarations).length===6,Object.keys(own.declarations));
 check("source.audit_count",own.audits.length===3,own.audits);
 check("source.audits_exact",same(own.audits,headers.filter(x=>!x.private).map(x=>ns+x.name)),own.audits);
 check("source.no_proof_holes",!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac|#eval)\b/.test(src.replace(/^#print axioms.*$/gm,"")),"Subject contains no proof placeholders or evaluator calls");
 for(const [k,v] of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","10000"],["maxHeartbeats","4000000"]])check("source.option."+k,src.includes("set_option "+k+" "+v),v);
 check("source.namespace_accounting",src.includes("open N76UniformCapAccounting"),"Explicit namespace opening");
 for(const h of headers)check("header."+h.name,own.declarations[ns+h.name]?.header===h.header,h.header);
 check("manifest.module",m.source.module===module,m.source.module);
 check("manifest.source",m.source.sha256===sha256(src)&&m.source.bytes===bytes(src),m.source);
 check("manifest.native_pending",m.status==="SOURCE_ONLY_NATIVE_PENDING"&&m.native_started===false,m.status);
 check("manifest.pending_dependency",same(m.pending_dependencies,["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveOneSources"]),m.pending_dependencies);
 check("manifest.member_set",same(m.files.map(x=>x.path).sort(),Object.keys(d).filter(x=>x!=="manifest.json").sort()),m.files.length);
 for(const f of m.files){check("manifest.sha."+f.path,sha256(d[f.path])===f.sha256,sha256(d[f.path]));check("manifest.bytes."+f.path,bytes(d[f.path])===f.bytes,bytes(d[f.path]));}
 check("actual.commit",input.actual_commit.sha===input.source_commit,input.actual_commit.sha);
 check("actual.tree",input.actual_commit.commit.tree.sha===input.source_tree,input.actual_commit.commit.tree.sha);
 check("actual.parents",same(input.actual_commit.parents.map(x=>x.sha),["669dcbbb74bb4f62ee14df125a099d3d02a3bb7d","63931f5bb1d71bac10782de670c2057cc2d21672"]),input.actual_commit.parents.map(x=>x.sha));
 check("actual.added_count",input.actual_commit.files.length===8,input.actual_commit.files.length);
 for(const f of input.actual_commit.files){
   const rel=f.filename.slice(input.source_prefix.length+1),txt=d[rel];
   check("actual.path."+rel,f.filename===input.source_prefix+"/"+rel&&typeof txt==="string",f.filename);
   check("actual.status."+rel,f.status==="added",f.status);
   check("actual.blob."+rel,blob(txt)===f.sha,f.sha);
   const lines=f.patch.split("\n"),mm=lines[0].match(/^@@ -0,0 \+1,(\d+) @@$/),adds=lines.slice(1);
   check("actual.patch_complete."+rel,!!mm&&adds.every(x=>x.startsWith("+"))&&adds.length===Number(mm[1]),{declared:mm?Number(mm[1]):null,actual:adds.length});
   check("actual.patch_exact."+rel,adds.map(x=>x.slice(1)).join("\n")+"\n"===txt,"Complete added-file patch reproduces text and Git identity");
 }
 check("author.total_bytes",Object.values(d).reduce((a,x)=>a+bytes(x),0)===84525,Object.values(d).reduce((a,x)=>a+bytes(x),0));
 check("supplier.count",Object.keys(s).length===16,Object.keys(s).length);
 for(const [name,v] of Object.entries(s)){check("supplier.sha."+name,sha256(v.text)===v.sha256,sha256(v.text));check("supplier.blob."+name,blob(v.text)===v.git_blob,blob(v.text));if(v.bytes!==undefined)check("supplier.bytes."+name,bytes(v.text)===v.bytes,bytes(v.text));}
 check("authority.core580_count",core.accepted_count===580&&core.pairs.length===580,core.accepted_count);
 check("authority.core580_hash",sha256(input.prior_core_text)==="dce19637a90aaf8c549e5485f772c1541a8ce3b091b9250849ce5f646e8ce8e0",sha256(input.prior_core_text));
 for(const a of b.accepted_support_sources){
   const row=core.pairs.find(x=>x.module===a.module),text=s[a.module].text,parsed=inspectLeanSource(text);
   check("accepted.tuple."+a.module,same(row,a.accepted_tuple),row);
   check("accepted.source."+a.module,sha256(text)===a.accepted_tuple.source_sha256,sha256(text));
   check("accepted.imports."+a.module,same(parsed.imports,row.imports),parsed.imports);
   check("accepted.ordered_index."+a.module,core.pairs.findIndex(x=>x.module===a.module)===a.accepted583_ordered_index,a.accepted583_ordered_index);
 }
 const p=b.private_macro_defining_source,pr=core.pairs.find(x=>x.module===p.module),pt=s[p.module].text;
 check("private_macro.accepted_tuple",same(pr,{imports:p.imports,module:p.module,object_sha256:p.object_sha256,source_sha256:p.source_sha256}),pr);
 check("private_macro.imports",same(inspectLeanSource(pt).imports,pr.imports),pr.imports);
 const direct=b.direct_imports[0],original=b.original585_result,receipt=b.original585_receipt;
 check("original585.source_exact",sha256(s[direct.module].text)===direct.source_sha256,direct.source_sha256);
 check("original585.result_source",original.module===direct.module&&original.source_sha256===direct.source_sha256,original.source_sha256);
 check("original585.receipt_source",receipt.module===direct.module&&receipt.source_sha256===direct.source_sha256&&receipt.source_unchanged===true,receipt.source_sha256);
 check("original585.same_object",original.object_sha256===direct.object_sha256&&receipt.olean_sha256===direct.object_sha256,direct.object_sha256);
 check("original585.receipt_pin",original.receipt_sha256===direct.receipt_sha256,direct.receipt_sha256);
 check("original585.status",receipt.passed===true&&receipt.axiom_audit_passed===true,receipt.passed);
 check("original585.compile_replay",same(receipt.steps.map(x=>[x.name,x.exit_code]),[["compile",0],["official_kernel_replay",0]]),receipt.steps.map(x=>[x.name,x.exit_code]));
 check("original585.audits_exact",same(original.axioms,receipt.axioms)&&Object.keys(receipt.axioms).length===2,receipt.axioms);
 check("original585.audits_allowed",Object.values(receipt.axioms).every(x=>x.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))),receipt.axioms);
 check("original585.context",original.accepted_context.count===584&&original.accepted_context.accepted_compilations===0&&original.accepted_context.accepted_replays===0,original.accepted_context.count);
 check("original585.audit_scope",original.separate_imported_audit_claimed===false&&original.accepted_context.audit_kind==="ORIGINAL_IN_MODULE_AXIOM_AUDIT","Original in-module audit; no separate imported audit claimed");
 const pending=b.direct_imports[1];
 check("pending1ea4.unaccepted",pending.status==="SOURCE_ONLY_NATIVE_PENDING",pending.status);
 check("pending1ea4.source",sha256(s[pending.module].text)===pending.sha256&&blob(s[pending.module].text)===pending.git_blob,pending.sha256);
 check("pending1ea4.recorded_parent",input.actual_commit.parents.some(x=>x.sha===pending.commit),pending.commit);
 check("api.count",api.length===28,api.length);
 for(const [i,a] of api.entries()){
   const supplier=s[a.module];
   check("api.sha."+i,sha256(a.text)===a.sha256,a.name);
   check("api.full_source."+i,supplier.text.includes(a.text),a.module+"."+a.name);
   check("api.binding."+i,sha256(supplier.text)===a.source_sha256&&blob(supplier.text)===a.source_git_blob,a.source_git_blob);
   if(a.text.includes("theorem ")){const found=Object.entries(inspectLeanSource(supplier.text).declarations).find(([k])=>k.endsWith("."+a.name));check("api.complete_header."+i,!!found&&found[1].header===a.text,a.name);}
 }
 const five=s[direct.module].text,quote=String.fromCharCode(96);
 for(const [alias,target] of Object.entries(p.aliases)){
   const macro='macro "'+alias+'" : term =>',at=five.indexOf(macro),next=five.indexOf("\nmacro ",at+1),block=five.slice(at,next<0?five.indexOf("\nabbrev ",at):next);
   check("private_macro.target."+alias,at>=0&&block.includes("Lean.mkPrivateNameCore")&&block.includes(quote+p.module)&&block.includes(quote+"UniformCapLeftTailDynamics.PhaseThirtyNineSecondSources."+target),target);
   check("private_macro.used."+alias,src.includes(alias+" "),alias);
 }
 const required=[
  ["factor.actual_bound","(N : List Nat) (hNr : exitCarry N.reverse 0≤1)"],
  ["factor.staged_reverse","have hrev : exitCarry (1::13::N).reverse 0=0"],
  ["factor.staged_digits","have hhi : (digits (1::13::N).reverse 0).reverse="],
  ["factor.low_one","List.zipWith (·+·) (digits N 1++[2+exitCarry N 1])"],
  ["factor.high_zero","((3+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)"],
  ["bound.complete_terminal4","(hmap42 : phase42Prefix (1::13::N)=(6::5::L)++[4])"],
  ["bound.complete_cancellation","change phase42AfterThirteen N=L++[4] at hres"],
  ["bound.empty_output","| nil => decide"],
  ["bound.empty_input","have hl : (6:Nat)=l"],
  ["bound.modular_upper","Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))"],
  ["bound.actual_exit","exit_bound N.reverse 0 (by decide)"],
  ["row.actual_selection","l=13 ∧ c=1 ∧ n=7 ∧ r=0 ∧ w=9"],
  ["prefix.same_U","FiveOnePrefix L U"],
  ["prefix.following","exitCarry U.tail.tail.reverse 1=1"],
  ["prefix.supplier_following","using hfollowing hw9"],
  ["physical.actual_C","let C := (Q 41).tail.tail"],
  ["physical.actual_L","let L := (Q 43).tail.tail"],
  ["physical.actual_N","let N := N152CarrySeparation.NeutralRunInverse.aligned C 0 1"],
  ["physical.actual_C_reverse","have hCr : exitCarry C.reverse 1=0 := hfive.2.2.2"],
  ["physical.full_Q41","have h41whole : Q 41=10::6::C"],
  ["physical.full_Q43","have h43whole : Q 43=6::5::L"],
  ["physical.full_Q42","have h42shape : Q 42=1::13::N"],
  ["physical.complete_map","have hm42 : phase42Prefix (1::13::N)=(6::5::L)++[4]"],
  ["physical.same_supplier_U","obtain ⟨U,h45,hU,hUne,hUr,hUf,hsource⟩ := hcap.2.2.2.2 hk5 hfollowing"],
  ["physical.retains_all_supplier_fields","exact ⟨U,h45,hU,hUne,hUr,hUf,hsource,hprefix⟩"],
  ["physical.prior_predicates","refine ⟨hcap.1,hcap.2.1,hcap.2.2.1,hcap.2.2.2.1,\n    hcap.2.2.2.2,hrows,?_⟩"]
 ];
 for(const [id,needle] of required)check(id,src.includes(needle),needle);
 return {schema:"p196-independent-source-data-validation/v1",execution_context:"CLOUD_V8_TEXT_HASH_AND_SOURCE_STRUCTURE_ONLY",status:rows.every(x=>x.passed)?"PASS":"FAIL",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows,native_calls:0,compiler_calls:0,kernel_calls:0,object_reads:0,source_modified:false};
}
