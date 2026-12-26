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




function validateNewComplete(i){
 const out=[];function ok(name,pass){out.push({name,pass:!!pass});if(!pass)throw Error(name);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),s=i.source,p=i.parent_source;
 const own=inspectLeanSource(s),parent=inspectLeanSource(p),core=JSON.parse(i.accepted_core_text),by=new Map(core.pairs.map(x=>[x.module,x]));
 ok("source SHA256",sha256(s)==="2b73fead3e2ad3df0fc840aaea400f5d75317b6705c981d39a4d4cbcd048ddda");
 ok("source19710 UTF8 bytes",utf8(s).length===19710);
 ok("one direct import",eq(own.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyHeadExclusion"]));
 const names=["phase41_ten_aligned","phase42_two_prefix","phase43_four_aligned","phase44_eight_prefix","phase45_sixteen_consumed","returning_phase41_fortyfive_complete"];
 ok("six public headers",Object.keys(own.declarations).length===6);
 ok("six in-module audits",eq(own.audits,names.map(n=>"UniformCapLeftTailDynamics.PhaseFortyOneFortyFiveComplete."+n)));
 for(const n of names){const key="UniformCapLeftTailDynamics.PhaseFortyOneFortyFiveComplete."+n;ok("full own header "+n,eq(own.declarations[key],i.contracts.own_headers[key]));}
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])ok("fixed option "+opt,s.includes("set_option "+opt));
 ok("no proof holes or code execution escape",!/\b(sorry|admit|native_decide|evalTactic|run_tac)\b|^axiom\s|^unsafe\s|^#eval\b/m.test(s));
 ok("no new private API alias",!/^private\s/m.test(s));
 ok("unchanged55c parent",sha256(p)==="55c350912c783269ed9e63c01f4543adffdbfaab8a59d3873408a85559159bf7");
 const pr=JSON.parse(i.parent_review_text),nr=JSON.parse(i.parent_original_result_text);
 ok("full parent peer pin",sha256(i.parent_review_text)==="10d8c51ac3ec4bd5dce0699c2cd943f8eada55951a3a02cdeb58a50103c8e48f");
 ok("parent peer PASS249",pr.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API"&&pr.validation.check_count===249);
 ok("parent original exactsource",nr.source_sha256===sha256(p));
 ok("parent original module",nr.module===own.imports[0]);
 ok("parent original PASS metadata",nr.status==="PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_FIVE_IN_MODULE_AXIOM_AUDITS");
 ok("parent original context549",nr.accepted_context.count===549&&nr.accepted_context.accepted_core_sha256===sha256(i.accepted_core_text));
 ok("parent original receipt identity",nr.receipt_sha256==="4c85db11acef394c80fb207f8db8b8351e10e7fb0632719d6339455f87915f1c");
 ok("parent original object identity metadata",nr.object_sha256==="8d7f04234e8811d37d43c221ba1d2019422721d7d1738f59544e593b741fb33c");
 ok("parent five original audits",eq(Object.keys(nr.axioms),parent.audits));
 ok("parent original accepted reuses",nr.accepted_context.accepted_compilations===0&&nr.accepted_context.accepted_replays===0);
 ok("accepted549 core pin",sha256(i.accepted_core_text)==="f1bae2dd79712b6414865064ef3a74d7c3b75026caf285acc82b0ad11da8f728");
 ok("accepted549 count",core.accepted_count===549&&core.pairs.length===549&&by.size===549);
 ok("fourteen exact accepted source snapshots",Object.keys(i.support_sources).length===14);
 for(const[m,x]of Object.entries(i.support_sources)){
  ok(m+" source",sha256(x.text)===x.sha256&&x.sha256===by.get(m).source_sha256);
  ok(m+" bytes",utf8(x.text).length===x.utf8_bytes);
  ok(m+" full tuple",eq(x.accepted_tuple,by.get(m)));
  ok(m+" imports",eq([...x.text.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),by.get(m).imports));
 }
 function body(m){return m==="own"?s:m===own.imports[0]?p:i.support_sources[m].text;}
 ok("eight full supplier headers",i.contracts.supplier_headers.length===8);
 for(const x of i.contracts.supplier_headers){ok("API source "+x.name,sha256(body(x.module))===x.source_sha256);ok("API exact header "+x.name,body(x.module).includes(x.text));}
 ok("24 complete definitions",i.contracts.definitions.length===24);
 for(const x of i.contracts.definitions){ok("definition pin "+x.name,sha256(body(x.module))===x.source_sha256);ok("definition exact text "+x.name,body(x.module).includes(x.text));}

 ok("five actual frames",i.frames.rows.length===5&&i.frames.literal_row_count===76);
 const expected=[[41,10,1,1,2,1,false,true],[42,2,0,2,4,0,true,true],[43,4,0,4,8,0,true,false],[44,8,0,8,16,1,true,true],[45,16,1,7,14,0,true,false]];
 for(let j=0;j<expected.length;j++){
  const[t,u,c,d,v,l,p0,p1]=expected[j],x=i.frames.rows[j];
  ok("frame"+t+" uniform collar",x.phase===t&&x.source_collar===u&&x.target_collar===v);
  ok("frame"+t+" actual carry/digit",x.uniform_high_inlet===c&&x.uniform_digit===d);
  ok("frame"+t+" actual inlets",x.left_frame.lowIn===l&&x.left_frame.highIn===c);
  ok("frame"+t+" actual guards",x.left_frame.prefix0===p0&&x.left_frame.prefix1===p1);
  ok("frame"+t+" full Accept header",s.includes("(h : Accept (leftFrame (tableFrame "+t+") "+c+" "+d+" "+v+")\n      ("+(t%2===0?"D":"A")+"++["+u+","+u+"]) (Z++["+v+","+v+"]))"));
  ok("frame"+t+" sameQ physical edge",s.includes("have he"+t+" := h "+t+" (by decide)"));
  ok("frame"+t+" physical source/target collars",s.includes("(Q "+t+"++["+u+","+u+"]) (Q "+(t+1)+"++["+v+","+v+"])"));
 }
 const defs=Object.fromEntries(i.contracts.definitions.map(x=>[x.name,x.text]));
 ok("all five edges retained",(defs.ActualFortyOneFortyFiveEdges.match(/Accept /g)||[]).length===5);
 ok("one actual U witness",defs.FortyOneFortyFiveTrace.includes("∃ U : List Nat,"));
 ok("18 new word fields",(defs.FortyOneFortyFiveTrace.match(/∧/g)||[]).length===18);
 const oldres=i.contracts.parent_physical_header.split(":\n    ")[1].replace(/\s*:=\s*$/,"");
 const newh=own.declarations["UniformCapLeftTailDynamics.PhaseFortyOneFortyFiveComplete.returning_phase41_fortyfive_complete"].header;
 ok("three prior complete predicates literal",newh.includes(oldres+" ∧"));
 ok("one prior physical supplier",(s.match(/:= returning_phase40_head_exclusions Q h/g)||[]).length===1);
 ok("saved phase45 map before witness destruct",s.indexOf("have h45map := h45result.1")<s.indexOf("obtain ⟨U,hUword"));
 ok("same prior constructor",s.includes("exact ⟨hprior.1,hprior.2.1,hprior.2.2,hnew⟩"));
 for(const x of ["[13+exitCarry A 0]=16::Z","[13+exitCarry U 0]","have hUne : U≠[]","simp [exitCarry] at hu0","phase42Prefix D=Z++[4]","phase44Prefix D=Z++[16]","exitCarry A 1=1 ∧ exitCarry A.reverse 1=1","exitCarry A 0=0 ∧ exitCarry A.reverse 0=0"])ok("complete word/port slice "+x,s.includes(x));
 ok("no invented fixed phase45 terminal",!defs.FortyOneFortyFiveTrace.includes("aligned U 0 1++[14]"));
 return{schema:"p196-phase41-45-author-text-validation/v1",status:"PASS_TEXT_HASH_INTERFACE_ONLY",check_count:out.length,checks:out,native_compiler_calls:0,proof_replays:0,object_reads:0,scalar_enumeration:0};
}
