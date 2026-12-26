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
 const checks=[],check=(id,pass,evidence)=>checks.push({id,pass:Boolean(pass),evidence}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),size=s=>utf8(s).length,blob=s=>gitBlobOfText(s,utf8),flat=s=>s.replace(/\s+/g," ").trim();
 const sp=input.subject_prefix+"/",rp=input.downstream_peer_prefix+"/",files=input.files,src=files[sp+"RootEightPhaseFortyThreeFiveOneExclusion.lean"],parsed=inspectLeanSource(src),b=JSON.parse(files[sp+"input_bindings.json"]),api=JSON.parse(files[sp+"api_contracts.json"]).contracts,headers=JSON.parse(files[sp+"complete_headers.json"]),manifest=JSON.parse(files[sp+"manifest.json"]),ns="UniformCapLeftTailDynamics.PhaseFortyThreeFiveOneExclusion.";
 check("source.sha256",sha256(src)==="b0137ce56bae155f413b18734a5b75e6206ff41c7f58f4c983784084e932a95b",sha256(src));
 check("source.bytes",size(src)===3802,size(src));
 check("source.git_blob",blob(src)==="3ed03582fd64eed780a461e3eb2befa6be0e5fc7",blob(src));
 check("source.imports",same(parsed.imports,b.direct_imports.map(x=>x.module)),parsed.imports);
 check("source.theorems",Object.keys(parsed.declarations).length===2,Object.keys(parsed.declarations));
 check("source.audits",same(parsed.audits,headers.map(x=>ns+x.name)),parsed.audits);
 for(const h of headers)check("source.header."+h.name,parsed.declarations[ns+h.name]?.header===h.header,h.header);
 check("source.no_holes",!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac)\b|#eval/.test(src.replace(/^#print axioms.*$/gm,"")),"No proof placeholders, custom axioms or evaluator calls");
 for(const [k,v] of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","10000"],["maxHeartbeats","4000000"]])check("source.option."+k,src.includes("set_option "+k+" "+v),v);
 check("source.namespace_accounting",src.includes("open N76UniformCapAccounting"),"Physical predicate namespace opened");
 check("actual.commit",input.actual_commit.sha===input.commit,input.actual_commit.sha);
 check("actual.tree",input.actual_commit.commit.tree.sha===input.tree,input.actual_commit.commit.tree.sha);
 check("actual.parents",same(input.actual_commit.parents.map(x=>x.sha),["256eded180010d2cbd3dcd9631d73ca4126a0c06","695f24765f7477e3201fa18f9148e1519616cbfa","433646fc0a2eee7256e8d295f0aa6a49961813c3","58b4a7abbb3490093457fe43b4f6b1f215d48b68"]),input.actual_commit.parents.map(x=>x.sha));
 check("actual.files",input.actual_commit.files.length===14,input.actual_commit.files.length);
 for(const f of input.actual_commit.files){
  const key=f.filename.slice(input.base_prefix.length+1),t=files[key],lines=f.patch.split("\n"),m=lines[0].match(/^@@ -0,0 \+1,(\d+) @@$/),a=lines.slice(1);
  check("actual.path."+key,typeof t==="string"&&f.filename===input.base_prefix+"/"+key,key);
  check("actual.added."+key,f.status==="added",f.status);
  check("actual.blob."+key,blob(t)===f.sha,f.sha);
  check("actual.complete_patch."+key,!!m&&a.length===Number(m[1])&&a.every(x=>x.startsWith("+")),m?Number(m[1]):null);
  check("actual.exact_patch."+key,a.map(x=>x.slice(1)).join("\n")+"\n"===t,"Full exact added-file patch");
 }
 check("packet.total_bytes",Object.values(files).reduce((n,t)=>n+size(t),0)===82860,Object.values(files).reduce((n,t)=>n+size(t),0));
 check("manifest.file_set",same(manifest.files.map(x=>x.path).sort(),Object.keys(files).filter(x=>x!==sp+"manifest.json").map(x=>input.base_prefix+"/"+x).sort()),manifest.files.length);
 for(const f of manifest.files){const t=files[f.path.slice(input.base_prefix.length+1)];check("manifest.sha."+f.path,sha256(t)===f.sha256,sha256(t));check("manifest.bytes."+f.path,size(t)===f.bytes,size(t));}
 const authorChecks=JSON.parse(files[sp+"author_checks.json"]),downChecks=JSON.parse(files[rp+"checks.json"]);
 check("author.check_record",authorChecks.checks.length===51&&authorChecks.checks.every(x=>x.pass===true),authorChecks.checks.length);
 check("adopted.downstream_check_record",downChecks.checks.length===159&&downChecks.checks.every(x=>x.pass===true),downChecks.checks.length);
 for(const [name,s] of Object.entries(input.suppliers)){check("supplier.sha."+name,sha256(s.text)===s.sha256,sha256(s.text));check("supplier.blob."+name,blob(s.text)===s.git_blob,blob(s.text));if(s.bytes!==undefined)check("supplier.bytes."+name,size(s.text)===s.bytes,size(s.text));}
 check("api.count",api.length===11,api.length);
 for(const [i,a] of api.entries()){
  const s=input.suppliers[a.module];
  check("api.sha."+i,sha256(a.text)===a.sha256,a.name);
  check("api.source_binding."+i,sha256(s.text)===a.source_sha256&&blob(s.text)===a.source_git_blob,a.module);
  check("api.full_text."+i,s.text.includes(a.text),a.name);
  if(a.kind==="header"){const match=Object.entries(inspectLeanSource(s.text).declarations).find(([k])=>k.endsWith("."+a.name));check("api.full_header."+i,match?.[1].header===a.text,a.name);}
 }
 const joined=src.slice(src.indexOf("abbrev FiveOneJoinedTrace"),src.indexOf("abbrev FiveOneExclusionTrace")).split(":=")[1].trim();
 const prefixHeader=api.find(x=>x.name==="returning_phase39_five_six_phase43_five_one_prefix").text;
 const prefixType=prefixHeader.match(/:\n\s*(Head12CompleteTrace[\s\S]*?)\s*:=/)[1];
 check("trace.literal_seven_part_supplier",flat(joined)===flat(prefixType),flat(joined));
 check("trace.seven_conjuncts",joined.split("∧").length===7,joined.split("∧").length);
 check("trace.saved_whole_join",src.includes("exact ⟨ht,hg.2.2.2,hzero⟩"),"Entire seven-part trace, downstream guard and conditional carry0 returned");
 const requirements=[
 ["same_U.literal_supplier","ht.2.2.2.2.2.2 hk5 hcarry"],
 ["same_U.exclusion","exact hg.2.2.2 U h45 hprefix.2.1 hprefix.2.2.1"],
 ["actual_bound.original_trace","obtain ⟨hKf,U,h45,hU,hUne,hUr,hsource⟩ := ht.2.2.2.1"],
 ["actual_bound.original_suffix","obtain ⟨k,L,hK,hL,hk7,hcarry,hrest⟩ := hsource"],
 ["actual_bound.literal_rewrite","simpa only [hK,List.tail_cons] using hcarry"],
 ["actual_bound.zero_inlet","have hbound : exitCarry (Q 43).tail.tail.reverse 0≤1"],
 ["actual_zero.only_head5","have hzero : (Q 43).tail.headD 0=5 →\n      exitCarry (Q 43).tail.tail.reverse 0=0"],
 ["original_branch.same_P","returning_phase12_two_second9_complete_continuation Q h P hrow12 h9"],
 ["original_branch.projections","ht.1.2.1.2.2.1 ht.2.2.2.2.1"],
 ["original_branch.retained","exact ⟨ht,hx⟩"]
 ];
 for(const [id,t] of requirements)check(id,src.includes(t),t);
 const old=input.suppliers["P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveTwoSecondNineContinuation"].text;
 check("accepted586.same_projection_consumed",old.includes("hprior.1.2.1.2.2.1 hp56"),"Accepted original passes this exact first-conjunct projection as actual hsix");
 check("accepted586.first_conjunct_preserved",old.includes("exact ⟨hprior.1,hmid.2.2.1,hlate.2.2,hprior.2,hp56,"),"The returned first predicate is literally hprior.1");
 const trace=api.find(x=>x.name==="SecondNineContinuationTrace").text;
 check("accepted586.fifth_hp",trace.includes("((Q 35).tail.tail.headD 0=0 ∨ (Q 35).tail.tail.headD 0=2) ∧\n    ((Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)"),"Actual Q39 second5/6 is the fifth predicate");
 const direct=b.direct_imports[2],receipt=direct.receipt;
 check("accepted586.status",direct.status==="ACCEPTED_ORIGINAL586"&&receipt.passed&&receipt.source_unchanged&&receipt.axiom_audit_passed,direct.status);
 check("accepted586.source",receipt.module===direct.module&&receipt.source_sha256===direct.source_sha256&&sha256(old)===direct.source_sha256,direct.source_sha256);
 check("accepted586.object",receipt.olean_sha256===direct.object_sha256,direct.object_sha256);
 check("accepted586.steps",same(receipt.steps.map(x=>[x.name,x.exit_code]),[["compile",0],["official_kernel_replay",0]]),receipt.steps.map(x=>[x.name,x.exit_code]));
 check("accepted586.audit_names",same(Object.keys(receipt.axioms),inspectLeanSource(old).audits),Object.keys(receipt.axioms));
 check("accepted586.audit_sets",Object.keys(receipt.axioms).length===2&&Object.values(receipt.axioms).every(x=>x.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))),receipt.axioms);
 const p=JSON.parse(input.prior_prefix_peer),r=JSON.parse(files[rp+"review.json"]),e=JSON.parse(input.pending_supplier_peer);
 check("prior5871.peer_pin",sha256(input.prior_prefix_peer)===b.direct_imports[0].independent_peer.sha256,sha256(input.prior_prefix_peer));
 check("prior5871.status",p.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API"&&p.subject.source_sha256===b.direct_imports[0].sha256,p.status);
 check("downstream.peer_pin",sha256(files[rp+"review.json"])===b.direct_imports[1].independent_peer_sha256,sha256(files[rp+"review.json"]));
 check("downstream.peer_source",r.source.sha256===b.direct_imports[1].sha256&&r.status==="PASS_COMPLETE_SOURCE_REVIEW_NATIVE_PENDING",r.source.sha256);
 check("downstream.peer_scope",r.scope.complete_proof_bodies===3&&r.scope.full_apis===17&&r.scope.full_accepted_supplier_sources===12&&r.scope.data_checks===159,r.scope);
 check("transitive1ea4.peer_pin",sha256(input.pending_supplier_peer)===b.pending_transitive.peer_sha256,sha256(input.pending_supplier_peer));
 check("transitive1ea4.peer_source",e.subject.sha256===b.pending_transitive.source_sha256&&e.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API",e.subject.sha256);
 check("pending.native_boundaries",b.direct_imports.slice(0,2).every(x=>x.status==="SOURCE_ONLY_NATIVE_PENDING")&&r.runtime.new_acceptance===false,"Both new direct suppliers remain native-pending");
 const core=JSON.parse(input.core580_text);
 for(const module of ["P196.N152CarrySeparation.TraceExit","P196.UniformCapAccounting.LeftPhase","P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixSources"]){
  const s=input.suppliers[module],t=core.pairs.find(x=>x.module===module);check("accepted_base.source."+module,sha256(s.text)===t.source_sha256,t.source_sha256);check("accepted_base.imports."+module,same(inspectLeanSource(s.text).imports,t.imports),t.imports);
 }
 const current=JSON.parse(files[sp+"CURRENT.json"]);
 check("status.never_run",current.latest_source.status==="SOURCE_ONLY_NATIVE_PENDING"&&current.native_pending.filter(x=>["b013","5871","c5bad","1ea4"].includes(x.source_prefix)).every(x=>x.native_status==="NEVER_RUN"),"Current new sources never run");
 check("status.original11768",current.executor.original11768==="UNKNOWN"&&current.executor.native_restarted===false,"UNKNOWN; no rerun or inferred outcome");
 return {schema:"p196-source-math-api-data-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",execution_context:"CLOUD_V8_TEXT_HASH_AND_SOURCE_STRUCTURE_ONLY",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source_modified:false,native_calls:0,compiler_calls:0,kernel_calls:0,object_reads:0,archive_reads:0};
}
