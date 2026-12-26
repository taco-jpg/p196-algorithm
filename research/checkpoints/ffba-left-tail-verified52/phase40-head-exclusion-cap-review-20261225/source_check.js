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




function validatePhase40Review(i) {
 const out=[]; function ok(name,pass){out.push({name,pass:!!pass}); if(!pass)throw Error(name);}
 const s=i.source,c=JSON.parse(i.accepted_core_text),by=new Map(c.pairs.map(x=>[x.module,x]));
 const imp=t=>[...t.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ok("source SHA256",sha256(s)==="55c350912c783269ed9e63c01f4543adffdbfaab8a59d3873408a85559159bf7");
 ok("source UTF8 bytes",utf8(s).length===9817);
 ok("source immutable Git",i.source_git_blob==="ba9c72a95feac64e95c7ea95afbf0386977add37");
 ok("source commit",i.source_commit==="db0448910ba590b54e45343ae493f09a87c96ed0");
 ok("source tree",i.source_tree==="a9480915a2b2bb7adfaffbf5fa7c78563d9542e7");
 ok("source ordered parents",eq(i.source_parents,["668dbe39ac3a46a6b39d536dd8d985ae5888ca15","fd4b266abf91af9662c289af67b5a951817e6e05"]));
 ok("sole direct import",eq(imp(s),["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTerminal"]));
 const own=inspectLeanSource(s),names=["phase40_fourteen_prefix","phase41_ten_reverse_guard","phase40_zero_nine_impossible","aligned_zero_one_head_restrictions","returning_phase40_head_exclusions"];
 ok("five headers",Object.keys(own.declarations).length===5);
 ok("five exact audits",eq(own.audits,names.map(n=>"UniformCapLeftTailDynamics.PhaseFortyHeadExclusion."+n)));
 for(const n of names)ok("own complete header "+n,eq(own.declarations["UniformCapLeftTailDynamics.PhaseFortyHeadExclusion."+n],i.contracts.own_headers["UniformCapLeftTailDynamics.PhaseFortyHeadExclusion."+n]));
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])ok("fixed option "+opt,s.includes("set_option "+opt));
 ok("no proof holes or execution escape",!/\b(sorry|admit|native_decide|evalTactic|run_tac)\b|^axiom\s|^unsafe\s|^#eval\b/m.test(s));
 ok("no private alias",!/^private\s/m.test(s));
 ok("accepted549 core hash",sha256(i.accepted_core_text)==="f1bae2dd79712b6414865064ef3a74d7c3b75026caf285acc82b0ad11da8f728");
 ok("accepted549 unique exact count",c.accepted_count===549&&c.pairs.length===549&&by.size===549);
 ok("fourteen full support sources",Object.keys(i.support_sources).length===14);
 for(const [m,x] of Object.entries(i.support_sources)){
  ok(m+" SHA256",sha256(x.text)===x.sha256);
  ok(m+" bytes",utf8(x.text).length===x.utf8_bytes);
  ok(m+" accepted tuple",eq(x.accepted_tuple,by.get(m)));
  ok(m+" accepted source",x.sha256===by.get(m).source_sha256);
  ok(m+" exact imports",eq(imp(x.text),by.get(m).imports));
  ok(m+" Git source locator",/^[0-9a-f]{40}$/.test(x.git_blob));
  ok(m+" accepted closure membership",i.closure.includes(m));
  ok(m+" object identity metadata only",/^[0-9a-f]{64}$/.test(by.get(m).object_sha256));
 }
 ok("199 accepted closure modules",i.closure.length===199&&new Set(i.closure).size===199);
 ok("external toolchain imports explicit",eq(i.external_imports,["Init","Lean.PrivateName","Std"]));
 ok("six full supplier headers",i.contracts.supplier_headers.length===6);
 for(const x of i.contracts.supplier_headers){ok("supplier header source "+x.name,sha256(i.support_sources[x.module].text)===x.source_sha256);ok("supplier header bytes "+x.name,i.support_sources[x.module].text.includes(x.text));}
 ok("twenty full definitions",i.contracts.definitions.length===20);
 for(const x of i.contracts.definitions){const t=x.module==="own"?s:i.support_sources[x.module].text;ok("definition source "+x.name,sha256(t)===x.source_sha256);ok("definition text "+x.name,t.includes(x.text));}
 ok("76 published frame literals",i.frames.literal_row_count===76);
 const f40={lowIn:1,highIn:1,move:0,lowHead0:[0],highLeft0:[7],highRight0:[],prefix0:true,suffix0:true,lowHead1:[1],highLeft1:[8],highRight1:[],prefix1:true,suffix1:true,targetLeft:[],targetRight:[2]};
 const f41={lowIn:1,highIn:0,move:0,lowHead0:[2],highLeft0:[],highRight0:[2],prefix0:false,suffix0:true,lowHead1:[3],highLeft1:[],highRight1:[2],prefix1:true,suffix1:true,targetLeft:[],targetRight:[4]};
 for(const [n,f] of [[40,f40],[41,f41]])for(const [k,v] of Object.entries(f))ok("literal frame"+n+"."+k,eq(i.frames["frame"+n].fields[k],v));
 const defs=Object.fromEntries(i.contracts.definitions.map(x=>[x.name,x.text]));
 ok("uniform exact cycle",defs.uniformValue==="def uniformValue (t r : Nat) : Nat := [2,4,8,16,14,10].getD ((t+r)%6) 2");
 ok("uniform actual carry",defs.uniformCarry==="def uniformCarry (t r : Nat) : Nat := if 9 < uniformValue t r then 1 else 0");
 ok("uniform exact digit",defs.uniformDigit==="def uniformDigit (t r : Nat) : Nat := uniformValue t r - 9*uniformCarry t r");
 for(const row of i.frames.actual_steps){const u=i.frames.uniform_cycle[row.phase%6],c=u>9?1:0;ok("actual phase"+row.phase+" collar",u===row.source_collar);ok("actual phase"+row.phase+" carry",c===row.high_inlet);ok("actual phase"+row.phase+" digit",u-9*c===row.uniform_digit);ok("actual phase"+row.phase+" target",i.frames.uniform_cycle[(row.phase+1)%6]===row.target_collar);}
 const slices=[
 "phase40Prefix D=Z++[10]",
 "exitCarry (A++[10,10]).reverse 1=exitCarry A.reverse 1",
 "phase40Prefix D++[10,10]=(Z++[10])++[10,10]",
 "exact List.append_cancel_right he",
 "simp [phase40Prefix,digits,exitCarry,List.getLastD_concat] at hh",
 "(d+1)%10+(7+(d+exitCarry T.reverse 1)/10)",
 "rcases hd with rfl|rfl <;> omega",
 "(a+exitCarry S.reverse 1)/10=1",
 "D.headD 0=a%10+(a+exitCarry S.reverse 1)%10",
 "have hkeep := hprior",
 "have he40 := h 40 (by decide)",
 "have he41 := h 41 (by decide)",
 "exact ⟨hkeep.1,hkeep.2,hQ40,hQ41,hm,he41,hr,hz,hn,hpQ⟩"];
 for(const x of slices)ok("reviewed proof slice "+x,s.includes(x));
 ok("same supplier called once",(s.match(/:= returning_phase37_forty_terminal_trace Q h/g)||[]).length===1);
 ok("both earlier complete traces retained",s.includes("PhaseThirtyOneThirtyEightTrace Q ∧\n      PhaseThirtySevenFortyTerminalTrace Q ∧ FortyHeadTrace Q"));
 ok("same original aligned word",s.includes("aligned_zero_one_head_restrictions L (Q 40) hL hLr h40 hz hn"));
 return {schema:"p196-phase40-head-exclusion-source-review-checks/v1",status:"PASS",execution:"PURE_CLOUD_TEXT_HASH_JSON_ONLY",checks:out,check_count:out.length,native_proof_calls:0,compiler_calls:0,object_reads:0,archive_calls:0};
}
