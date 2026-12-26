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
  const checks=[];
  const check=(name,pass,detail)=>checks.push({name,pass:!!pass,detail:detail??null});
  const old=input.old_source,cur=input.current_source;
  const oldPart="(by simpa [bounded] using h9N)";
  const newPart="(fun x hx => h9N x (List.mem_reverse.mp hx))";
  const count=(t,s)=>t.split(s).length-1;
  const a=inspectLeanSource(old),b=inspectLeanSource(cur);
  const hdr=x=>Object.entries(x.declarations).map(([name,v])=>({name,header:v.header}));
  const options=t=>t.split("\n").filter(x=>x.startsWith("set_option "));
  const receipt=JSON.parse(input.receipt_text),repair=JSON.parse(input.repair_text);
  const full=JSON.parse(input.priors.original_full_peer),delta=JSON.parse(input.priors.zero_add_delta_peer);
  check("old_source_sha",sha256(old)==="8a94679ff3e98718b215ac70caebfaa474af4e989fdfe32402bbf654f8a1379b");
  check("current_source_sha",sha256(cur)==="1227d8ea9fa2642ece3888528e61e53da3e9225bac185c0205fb2ffd8b45afc4");
  check("source_sizes",utf8(old).length===7199&&utf8(cur).length===7227);
  check("old_exactly_two_subproofs",count(old,oldPart)===2);
  check("new_exactly_two_subproofs",count(cur,newPart)===2);
  check("old_subproof_absent_current",!cur.includes(oldPart));
  check("forward_delta_exact",old.split(oldPart).join(newPart)===cur);
  check("inverse_delta_exact",cur.split(newPart).join(oldPart)===old);
  check("all_three_headers_exact",hdr(a).length===3&&JSON.stringify(hdr(a))===JSON.stringify(hdr(b)));
  check("two_audits_exact",a.audits.length===2&&JSON.stringify(a.audits)===JSON.stringify(b.audits));
  check("imports_exact",JSON.stringify(a.imports)===JSON.stringify(b.imports));
  check("all_options_exact",JSON.stringify(options(old))===JSON.stringify(options(cur)));
  check("first_actual_inlet1_call",cur.includes("exit_bound (9::N).reverse 1 (by decide) "+newPart));
  check("second_actual_inlet1_call",cur.includes("have hc : c≤1 := exit_bound (9::N).reverse 1 (by decide)\n    "+newPart));
  check("actual_c_definition_retained",cur.includes("let c := exitCarry (9::N).reverse 1"));
  check("no_added_assumption",JSON.stringify(hdr(a))===JSON.stringify(hdr(b))&&count(cur,"have h9N : bounded (9::N)")===2);
  check("prior_zero_add_retained",cur.includes("Nat.zero_add,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv"));
  check("repair_sha",sha256(input.repair_text)==="1b0bfb690372881e9480714c81b322ccab1db246e6d62e09c52eec19774f170e");
  check("repair_exact_replacements",repair.old_subproof===oldPart&&repair.new_subproof===newPart&&repair.replacement_count===2);
  check("diagnostic_sha",sha256(input.compile_log)==="5a3e0d4a1d18528bb4aa93c047df7dce6213b657e7c51e58dcebdb3261141377");
  check("exactly_two_reported_errors",(input.compile_log.match(/: error: type mismatch, term/g)||[]).length===2);
  check("first_error_line35",input.compile_log.includes(".lean:35:48: error: type mismatch"));
  check("second_error_line78",input.compile_log.includes(".lean:78:8: error: type mismatch"));
  check("expected_reverse_membership_diagnostic",count(input.compile_log,"x ∈ N ∨ x = 9 → x ≤ 18")===2);
  check("failed_axiom_outputs_preserved",count(input.compile_log,"sorryAx")===2);
  check("receipt_old_source",receipt.module===input.module&&receipt.source_sha256===sha256(old));
  check("receipt_compile_failed_only",receipt.passed===false&&receipt.steps.length===1&&receipt.steps[0].name==="compile"&&receipt.steps[0].exit_code===1);
  check("receipt_exact_log",receipt.steps[0].log_sha256===sha256(input.compile_log));
  check("receipt_source_unchanged",receipt.source_unchanged===true);
  check("full_prior_peer_exact",sha256(input.priors.original_full_peer)==="ccc22b59b3c5ecd27f447de83dbedaaf6570599ec53593efdd2f73e513c7abc8"&&full.scope.data_checks===159);
  check("zero_add_peer_exact",sha256(input.priors.zero_add_delta_peer)==="66280d2bebe14f3a8ce690f8f7b34f6517c3e114a88100a0c973d8f429aa1a6f"&&delta.checks.length===11&&delta.checks.every(x=>x.passed===true));
  check("prior_peers_link",delta.adopted_full_peer_sha256===sha256(input.priors.original_full_peer)&&delta.source_sha256===sha256(old)&&delta.old_source_sha256===full.source.sha256);
  check("actual_author_commit",input.author_commit.sha==="afa7fd2488e859e8be548a86451e32279c26c04d"&&input.author_commit.commit.tree.sha==="9f01d6a5753b2b6343f1f853fe7955064d5dd4bb");
  check("actual_author_parents",JSON.stringify(input.author_commit.parents.map(x=>x.sha))===JSON.stringify(["1c7efd362678e2d523089688ebc15a4399fe14e9","958169bbe7f73ba92303447ecbefedd9a5be471f"]));
  check("five_exact_author_paths",input.author_commit.files.length===5&&Object.keys(input.author_docs).length===5);
  for(const f of input.author_commit.files)check("current_blob_"+f.filename.split("/").slice(-2).join("/"),typeof input.author_docs[f.filename]==="string"&&gitBlobOfText(input.author_docs[f.filename],utf8)===f.sha&&f.status==="added");
  check("published_current_matches_local",Object.entries(input.author_docs).some(([p,t])=>p.endsWith("/RootEightPhaseFortySixFiveNineExclusion.lean")&&t===cur));
  check("published_old_matches_local",Object.entries(input.author_docs).some(([p,t])=>p.endsWith("/failed8a946/source.lean")&&t===old));
  check("published_log_matches_local",Object.entries(input.author_docs).some(([p,t])=>p.endsWith("/failed8a946/compile.log")&&t===input.compile_log));
  check("published_repair_matches_local",Object.entries(input.author_docs).some(([p,t])=>p.endsWith("/repair.json")&&t===input.repair_text));
  for(const api of input.apis){const s=input.supports[api.module];check("full_api_"+api.name,sha256(api.text)===api.sha256&&s.text.includes(api.text)&&sha256(s.text)===api.source_sha256&&gitBlobOfText(s.text,utf8)===api.source_git_blob);}
  check("exact_required_apis",JSON.stringify(input.apis.map(x=>x.name).sort())===JSON.stringify(["bounded","exit_bound"]));
  return {schema:"p196-independent-delta-data-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",execution_context:"CLOUD_V8_TEXT_ONLY",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,compiler_calls:0,checker_calls:0,accepted_proof_replays:0,object_reads:0,archive_reads:0};
}
