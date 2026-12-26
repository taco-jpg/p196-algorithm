// Data-only full-source, literal-frame and metadata checks. No compiler or proof execution.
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




function validatePhase4650(i){
 const out=[];function ok(name,b){out.push({name,pass:!!b});if(!b)throw new Error(name);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const s=i.source,p=i.parent_source,own=inspectLeanSource(s),parent=inspectLeanSource(p);
 const core=JSON.parse(i.accepted_core_text),by=new Map(core.pairs.map(x=>[x.module,x]));
 ok("exact own source",sha256(s)==="693b58a67afbfed0226be654d5f8034d1ab31a73b077e7cfd5d743099624ada4"&&utf8(s).length===16267);
 ok("one accepted direct import",eq(own.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyFiveComplete"]));
 const ns="UniformCapLeftTailDynamics.PhaseFortySixFiftyComplete.";
 const names=["phase46_fourteen_prefix","phase47_ten_aligned","phase48_two_prefix","phase49_four_aligned","phase50_eight_prefix","returning_phase46_fifty_complete"];
 ok("six exact declarations",eq(Object.keys(own.declarations),names.map(x=>ns+x)));
 ok("six exact in-module audit requests",eq(own.audits,names.map(x=>ns+x)));
 for(const n of names)ok("full header "+n,eq(own.declarations[ns+n],i.contracts.own_headers[ns+n]));
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])ok("fixed option "+opt,s.includes("set_option "+opt));
 ok("no holes or code escape",!/\b(sorry|admit|native_decide|evalTactic|run_tac)\b|^axiom\s|^unsafe\s|^#eval\b/m.test(s));
 ok("no private name reconstruction",!/^private\s|private%/m.test(s));
 ok("unchanged accepted2b73",sha256(p)==="2b73fead3e2ad3df0fc840aaea400f5d75317b6705c981d39a4d4cbcd048ddda"&&utf8(p).length===19710);
 ok("exact555 core",sha256(i.accepted_core_text)==="9cd920ef6a99eae9fe63da3c2ecb2d840a327b06aaf6ca071111cfafcf3013c2");
 ok("555 ordered unique tuples",core.accepted_count===555&&core.pairs.length===555&&by.size===555);
 const ar=JSON.parse(i.acceptance_review_text),nr=JSON.parse(i.parent_original_result_text),receipt=JSON.parse(i.parent_receipt_text),pr=JSON.parse(i.parent_review_text);
 ok("acceptance peer exact",sha256(i.acceptance_review_text)==="afd0dec9df0635416a48ed0b7221cfb6fcd56ce6b00d3bfd04f0fe3a975725b7");
 ok("acceptance evidence only269",ar.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&ar.checks_passed===269&&ar.accepted_count===555&&ar.proof_calls===0);
 ok("actual execution554 distinct from555",ar.actual_execution_accepted_count===554&&nr.accepted_context.count===554);
 ok("Root full source peer pin",sha256(i.parent_review_text)==="a68cc861690fee88b3fad097c261514e65674b635d46bedb046d5ff891c03b43");
 ok("Root full source peer PASS",pr.status==="PASS_FULL_SOURCE_MATHEMATICS_AND_API"&&pr.source_sha256===sha256(p));
 ok("parent original result pin",sha256(i.parent_original_result_text)==="2eec9f24c37c36987ac17e1b843b597065fa20f7c4fb01ef8d833793daed663a");
 ok("parent original receipt pin",sha256(i.parent_receipt_text)==="48bd7f65c9640c2239681b3c9b1c94cb54d4603a65e4ed7136e5058ae41ac3d7");
 ok("parent actual source/object tuple",receipt.source_sha256===sha256(p)&&receipt.olean_sha256===by.get(own.imports[0]).object_sha256&&nr.object_sha256===receipt.olean_sha256);
 ok("parent actual original pass",receipt.passed===true&&receipt.source_unchanged===true&&receipt.axiom_audit_passed===true);
 ok("parent compile and replay successful",receipt.steps.length===2&&receipt.steps[0].name==="compile"&&receipt.steps[1].name==="official_kernel_replay"&&receipt.steps.every(x=>x.exit_code===0));
 ok("six parent in-module audits",eq(Object.keys(receipt.axioms),parent.audits));
 for(const [n,a]of Object.entries(receipt.axioms))ok("standard parent axioms "+n,a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
 ok("sixteen full support snapshots",Object.keys(i.support_sources).length===16);
 for(const[m,x]of Object.entries(i.support_sources)){
  ok(m+" source pin",sha256(x.text)===x.sha256&&x.sha256===by.get(m)?.source_sha256);
  ok(m+" UTF8 bytes",utf8(x.text).length===x.utf8_bytes);
  ok(m+" exact tuple",eq(x.accepted_tuple,by.get(m)));
  ok(m+" exact imports",eq([...x.text.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),by.get(m).imports));
 }
 function body(m){return m==="own"?s:i.support_sources[m].text;}
 ok("five used complete supplier headers",i.contracts.supplier_headers.length===5);
 for(const a of i.contracts.supplier_headers){ok("API source "+a.name,sha256(body(a.module))===a.source_sha256);ok("API full header "+a.name,body(a.module).includes(a.text));}
 ok("27 full current definitions",i.contracts.definitions.length===27);
 for(const a of i.contracts.definitions){ok("definition source "+a.name,sha256(body(a.module))===a.source_sha256);ok("definition full text "+a.name,body(a.module).includes(a.text));}
 const frameText=body("P196.N76WidthFourExclusion.WidthFourFrames");
 ok("frame table exact",sha256(frameText)===i.frames.table_sha256&&i.frames.literal_row_count===76);
 function parseRow(t){const o={};for(const m of t.matchAll(/(\w+)\s*:=\s*(\[[^\]]*\]|true|false|\d+)/g)){const v=m[2];o[m[1]]=v.startsWith("[")?JSON.parse(v):v==="true"?true:v==="false"?false:Number(v);}return o;}
 const table=frameText.slice(frameText.indexOf("def frames : List Frame := [")+28);
 const literals=[...table.matchAll(/\{ lowIn :=[\s\S]*?\}/g)].slice(0,76).map(x=>x[0]);
 ok("literal table76 exact rows",literals.length===76);
 const expected=[[46,14,1,5,10,1,6],[47,10,1,1,2,1,null],[48,2,0,2,4,1,1],[49,4,0,4,8,1,null],[50,8,0,8,16,0,1]];
 for(let j=0;j<expected.length;j++){
  const[t,u,c,d,v,l,pad]=expected[j],x=i.frames.rows[j];
  ok("frame"+t+" literal",x.literal===literals[t]&&eq(parseRow(literals[t]),x.fields));
  ok("frame"+t+" collars",x.phase===t&&x.source_collar===u&&x.target_collar===v);
  ok("frame"+t+" actual inlets/digit",x.uniform_high_inlet===c&&x.uniform_digit===d&&x.left_frame.lowIn===l&&x.left_frame.highIn===c);
  const modified={...x.fields,highIn:c,lowHead0:[d],lowHead1:[d],highRight0:Array(x.fields.highRight0.length).fill(d),highRight1:Array(x.fields.highRight1.length).fill(d),suffix0:true,suffix1:true,targetRight:Array(x.fields.targetRight.length).fill(v)};
  ok("frame"+t+" exact leftFrame fields",eq(x.left_frame,modified));
  if(pad!==null)ok("frame"+t+" actual scalar pad",eq(x.left_frame.highLeft0,[pad])&&eq(x.left_frame.highLeft1,[pad+1]));
  ok("frame"+t+" full raw Accept",s.includes("(h : Accept (leftFrame (tableFrame "+t+") "+c+" "+d+" "+v+")\n      ("+(t%2===0?"D":"A")+"++["+u+","+u+"]) (Z++["+v+","+v+"]))"));
  ok("frame"+t+" actual h edge",s.includes("have he"+t+" := h "+t+" (by decide)"));
  ok("frame"+t+" complete physical words",s.includes("(Q "+t+"++["+u+","+u+"]) (Q "+(t+1)+"++["+v+","+v+"])"));
 }
 ok("literal modified frame47 equals41",eq(i.frames.rows[1].left_frame,i.frames.frame41_reference.left_frame));
 ok("phase47 is accepted reuse",s.includes("exact phase41_ten_aligned A Z (by simpa only [hf] using h)"));
 for(const[t,inlet]of [[46,1],[48,1],[50,0]]){
  const a=s.indexOf("theorem phase"+t+"_"),end=s.indexOf("\ntheorem ",a+1),tpart=s.slice(a,end<0?s.length:end);
  ok("phase"+t+" matching low carry bound",tpart.includes("have hc : exitCarry D "+inlet+"≤1 := exit_bound D "+inlet+" (by decide) hD"));
  ok("phase"+t+" full prefix cancellation",tpart.includes("exact List.append_cancel_right he"));
 }
 ok("phase49 matching low carry bound",s.includes("have hc : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA"));
 ok("phase49 actual reverse guard",s.includes("have hr : exitCarry A.reverse 0=0 := by"));
 ok("phase49 terminal forces forward1 outlet0",s.includes("have hf : exitCarry A 1=0 := by"));
 const defs=Object.fromEntries(i.contracts.definitions.map(x=>[x.name,x.text]));
 ok("five complete edge statements retained",(defs.ActualFortySixFiftyEdges.match(/Accept /g)||[]).length===5);
 ok("single chosen U",(defs.FortySixFiftyTrace.match(/∃ U : List Nat/g)||[]).length===1);
 ok("twenty new trace fields",(defs.FortySixFiftyTrace.match(/∧/g)||[]).length===20);
 const oldres=i.contracts.parent_physical_header.split(":\n    ")[1].replace(/\s*:=\s*$/,"");
 ok("all four prior predicates literal prefix",own.declarations[ns+"returning_phase46_fifty_complete"].header.includes(oldres+" ∧"));
 ok("one prior supplier call",(s.match(/:= returning_phase41_fortyfive_complete Q h/g)||[]).length===1);
 ok("saved actual prior witness",s.indexOf("have h45saved := hprior.2.2.2")<s.indexOf("obtain ⟨hOldEdges,U"));
 ok("same U six original fields",s.includes("h45word,hU,hUne,hUr,h45r,h46word,h46,h47,h48,h49,h50,"));
 ok("same complete prior constructor",s.includes("exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2,hnew⟩"));
 for(const z of ["phase46Prefix (Q 46)=Q 47++[10]","phase48Prefix (Q 48)=Q 49++[4]","phase50Prefix (Q 50)=Q 51++[16]","exitCarry (Q 47) 1=1 ∧ exitCarry (Q 47).reverse 1=1","exitCarry (Q 49) 1=0 ∧ exitCarry (Q 49).reverse 0=0","aligned U 0 1++[13+exitCarry U 0]"])ok("retained actual word/port "+z,s.includes(z));
 ok("no fixed14 replacing variable terminal",!defs.FortySixFiftyTrace.includes("aligned U 0 1++[14]"));
 ok("no First228 or closing50 interface used",!/LiteralFirst228|Phase46PairExclusions|Phase50ThreePairSources/.test(s));
 return{schema:"p196-phase46-50-author-text-validation/v1",status:"PASS_TEXT_HASH_INTERFACE_ONLY",check_count:out.length,checks:out,native_compiler_calls:0,proof_replays:0,object_reads:0,archive_calls:0,scalar_enumeration:0};
}
