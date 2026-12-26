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

function validatePhase5153(input) {
  const rows=[];
  function check(id,ok,detail){rows.push({id,status:ok?"PASS":"FAIL",detail:detail??null});}
  function stable(v){if(Array.isArray(v))return "["+v.map(stable).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";return JSON.stringify(v);}
  const eq=(a,b)=>stable(a)===stable(b);
  const docs=input.documents,bind=input.publication_binding,actual=input.actual_commit;
  const source=docs["RootEightPhaseFiftyOneFiftyThreeComplete.lean"];
  const manifest=JSON.parse(docs["manifest.json"]);
  const core=JSON.parse(docs["accepted_context/core601.json"]);
  const coreReview=JSON.parse(docs["accepted_context/review601.json"]);
  const deps=JSON.parse(docs["dependency_bindings.json"]);
  const apis=JSON.parse(docs["api_contracts.json"]);
  const headers=JSON.parse(docs["complete_headers.json"]);
  const definitions=JSON.parse(docs["complete_definitions.json"]);
  const registry=JSON.parse(docs["endpoint_registry.json"]);
  const preservation=JSON.parse(docs["prior_result_preservation.json"]);
  const inspection=inspectLeanSource(source);
  check("source.sha256",sha256(source)==="f2e7970fc9a4bdee9ba216dcf43470f93e42abe0ff031fdfd47c6fe1330b2c60");
  check("source.git_blob",gitBlobOfText(source,utf8)==="8602fd608657e34cd7ed11306a26afcce36fc8bf");
  check("source.bytes",utf8(source).length===17619);
  check("packet.file_count",Object.keys(docs).length===32&&bind.entries.length===32&&bind.file_count===32);
  check("packet.total_bytes",Object.values(docs).reduce((n,s)=>n+utf8(s).length,0)===538766&&bind.total_bytes===538766);
  const actualBy=new Map(actual.files.map(x=>[x.filename,x]));
  check("publication.commit",actual.sha==="96b6002f8b3fdabd736fabb8454f14bb8dfd8430"&&actual.sha===bind.commit);
  check("publication.tree",actual.commit.tree.sha==="0ad350076c7d80eb163dace8a86f71b20e5de598"&&actual.commit.tree.sha===bind.tree);
  check("publication.sole_parent",eq(actual.parents.map(x=>x.sha),["64721b9ab3541d1c27ada12f9355e30cdc649be7"])&&eq(bind.parents,actual.parents.map(x=>x.sha)));
  check("publication.complete_added_delta",actual.files.length===32&&actual.stats.deletions===0&&actual.files.every(x=>x.status==="added"));
  check("publication.exact_paths",eq(actual.files.map(x=>x.filename).sort(),bind.entries.map(x=>x.path).sort()));
  for(const row of bind.entries) {
    const t=docs[row.relative_path],a=actualBy.get(row.path);
    check("file.sha256:"+row.relative_path,typeof t==="string"&&sha256(t)===row.sha256);
    check("file.bytes:"+row.relative_path,typeof t==="string"&&utf8(t).length===row.bytes);
    check("file.git_blob:"+row.relative_path,typeof t==="string"&&gitBlobOfText(t,utf8)===row.git_blob);
    check("file.actual_commit:"+row.relative_path,!!a&&a.sha===row.git_blob&&a.status==="added");
    check("file.prefix:"+row.relative_path,row.path===bind.prefix+"/"+row.relative_path);
  }
  check("manifest.count",manifest.entries.length===31);
  check("manifest.exact_paths",eq(manifest.entries.map(x=>x.path).sort(),Object.keys(docs).filter(x=>x!=="manifest.json").sort()));
  for(const row of manifest.entries)check("manifest.row:"+row.path,sha256(docs[row.path])===row.sha256&&utf8(docs[row.path]).length===row.bytes);
  check("core.exact_authority",sha256(docs["accepted_context/core601.json"])===deps.authority_sha256&&deps.authority_sha256==="20b7afc99831881e0974bd5fd0b35c97ec4f163e80b3bdbc0fc3a3c777b5b014");
  check("core.count",core.accepted_count===601&&core.pairs.length===601);
  check("core.unique_modules",new Set(core.pairs.map(x=>x.module)).size===601);
  check("core.original_review",coreReview.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&coreReview.accepted_count===601&&coreReview.outputs["core601.json"].sha256===sha256(docs["accepted_context/core601.json"]));
  const byModule=new Map(core.pairs.map((x,i)=>[x.module,{row:x,index:i}]));
  check("suppliers.count",deps.suppliers.length===13);
  for(const p of deps.suppliers) {
    const t=docs[p.source_path],pinned=byModule.get(p.module),pi=inspectLeanSource(t);
    check("supplier.sha256:"+p.module,sha256(t)===p.source_sha256&&p.source_sha256===p.accepted_tuple.source_sha256);
    check("supplier.bytes:"+p.module,utf8(t).length===p.source_bytes);
    check("supplier.tuple:"+p.module,!!pinned&&eq(pinned.row,p.accepted_tuple));
    check("supplier.index:"+p.module,!!pinned&&pinned.index===p.accepted_order_index);
    check("supplier.imports:"+p.module,eq(pi.imports,p.accepted_tuple.imports));
    check("supplier.authority:"+p.module,p.authority==="accepted_context/core601.json"&&p.authority_sha256===deps.authority_sha256&&p.status==="ACCEPTED_IN_RECOVERED_EXACT601");
    check("supplier.blob:"+p.module,p.source_git_blob===null||p.source_git_blob===gitBlobOfText(t,utf8));
  }
  const seen=new Set(),missing=[];
  function visit(m){if(!m.startsWith("P196."))return;if(seen.has(m))return;seen.add(m);const p=byModule.get(m);if(!p){missing.push(m);return;}p.row.imports.forEach(visit);}
  inspection.imports.forEach(visit);
  check("imports.full_reachability",missing.length===0&&seen.size===244,{count:seen.size,missing});
  check("imports.all_suppliers_reachable",deps.suppliers.every(p=>seen.has(p.module)));
  check("imports.no_pending_dependency",inspection.imports.every(m=>byModule.has(m)));
  check("apis.count",apis.length===27);
  for(const a of apis){
    const t=docs["support/"+a.module.replaceAll(".","/")+".lean"];
    check("api.complete_text:"+a.module+"."+a.name,typeof t==="string"&&t.includes(a.full_text));
    check("api.source_sha:"+a.module+"."+a.name,typeof t==="string"&&sha256(t)===a.source_sha256);
    check("api.source_blob:"+a.module+"."+a.name,a.source_git_blob===null||gitBlobOfText(t,utf8)===a.source_git_blob);
  }

  check("headers.count",Object.keys(inspection.declarations).length===7&&Object.keys(headers.headers).length===7);
  for(const [name,row] of Object.entries(inspection.declarations))check("header.exact:"+name,row.header===headers.headers[name]);
  check("registry.module",registry.module===manifest.source_module&&registry.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneFiftyThreeComplete");
  check("registry.source",registry.source_sha256===sha256(source)&&registry.source_bytes===utf8(source).length);
  check("registry.imports",eq(registry.imports,inspection.imports)&&eq(inspection.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyHeadExclusion"]));
  check("registry.audits",eq(registry.endpoints,inspection.audits)&&inspection.audits.length===4);
  check("registry.native_pending",registry.status==="SOURCE_ONLY_NATIVE_PENDING"&&registry.own_compiler_calls===0&&registry.own_checker_calls===0&&!byModule.has(registry.module));
  check("definitions.count",definitions.length===4);
  for(const def of definitions)check("definition.complete:"+def.name,source.includes(def.full_text));
  const fields=JSON.parse(docs["literal_frames.json"]);
  const framesApi=apis.find(x=>x.name==="frames");
  const frameRows=[...framesApi.full_text.matchAll(/^\s*(\{ lowIn.*\})(?:,)?\s*$/gm)].map(x=>x[1]);
  check("frames.complete_count",frameRows.length===76&&fields.frame_count===76);
  check("frames.defining_source",framesApi.source_sha256===fields.source_sha256&&framesApi.source_sha256==="7842663ed80001f9fa893720c91d851ad7e74b308aa07426fdc82b92bcdcb4bc");
  for(const row of fields.rows)check("frame.exact:"+row.index,frameRows[row.index]===row.text);
  const expected=[
    {phase:51,low:0,highLeft0:"[]",highLeft1:"[]",highRight:"[2]",targetLeft:"[]",targetRight:"[4]",prefix0:"true",prefix1:"false",u:16,c:1,d:7,v:14},
    {phase:52,low:1,highLeft0:"[2]",highLeft1:"[3]",highRight:"[]",targetLeft:"[]",targetRight:"[5]",prefix0:"true",prefix1:"true",u:14,c:1,d:5,v:10},
    {phase:53,low:0,highLeft0:"[]",highLeft1:"[]",highRight:"[5]",targetLeft:"[18]",targetRight:"[]",prefix0:"true",prefix1:"false",u:10,c:1,d:1,v:2}
  ];
  for(const p of expected){
    const row=frameRows[p.phase];
    for(const [field,value] of [["lowIn",p.low],["highLeft0",p.highLeft0],["highLeft1",p.highLeft1],["highRight0",p.highRight],["targetLeft",p.targetLeft],["targetRight",p.targetRight],["prefix0",p.prefix0],["prefix1",p.prefix1]])check("frame.field:"+p.phase+"."+field,row.includes(field+" := "+value));
    const uniformValues=[2,4,8,16,14,10],u=uniformValues[p.phase%6],c=u>9?1:0,v=uniformValues[(p.phase+1)%6];
    check("frame.uniform_collar:"+p.phase,u===p.u&&c===p.c&&u-9*c===p.d&&v===p.v);
  }
  check("phase53.literal_consumed18",source.includes("have hTL : (tableFrame 53).targetLeft=[18] := rfl")&&!source.includes("(tableFrame 53).targetLeft=[16]"));
  const physical=inspection.declarations["UniformCapLeftTailDynamics.PhaseFiftyOneFiftyThreeComplete.returning_phase51_fiftythree_complete"].header;
  check("prior.literal_prefix",physical.includes("Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FiftyOneFiftyThreeTrace Q :=")&&preservation.literal_prior_prefix&&preservation.same_original_Q&&!preservation.old_result_reproved);
  check("prior.exact_supplier",preservation.supplier_source_sha256==="f83c32d6ede430354e9a89edc96200103f3abe242e1b30dd7015c73508d66992"&&preservation.supplier_endpoint==="returning_phase50_head_exclusions");
  check("physical.same_Q_edges",source.includes("have he51 := hkeep.2.1")&&source.includes("have he52 := h 52 (by decide)")&&source.includes("have he53 := h 53 (by decide)"));
  check("physical.priors_retained",source.includes("refine ⟨hkeep.1,hkeep.2,?_⟩"));
  check("physical.exact_suffix",source.includes("Q 53=9::S ∧ bounded S ∧ S≠[]")&&source.includes("Q 54=N152CarrySeparation.NeutralRunInverse.aligned S 0 1++"));
  check("phase51.complete_cancel",source.includes("[13+exitCarry A 0,14,14]")&&source.includes("(Z++[14])++[14,14]")&&source.includes("simp only [List.getLastD_concat] at hlast"));
  check("phase52.complete_terminal",source.includes("phase52Prefix D=Z++[10]")&&source.includes("(Z++[10])++[10,10]"));
  check("phase53.variable_terminal",source.includes("[1+exitCarry S 0]")&&source.includes("(18::Z)++[2,2]"));
  check("phase53.empty_cases",source.includes("simpa only [List.reverse_nil,exitCarry] using hAr")&&source.includes("simpa only [hnil,List.reverse_nil,exitCarry] using hs0"));
  check("phase53.reflexive_witness",source.includes("congrArg (fun n : Nat => n::S) ha9"));
  check("scalar.quotient_normalization",source.includes("have hq : (d+r)/10=0 := Nat.div_eq_of_lt (by omega)")&&source.includes("have hq : (d+r)/10=1 := by omega"));
  check("rows.actual_tail_port",source.includes("FiftyOneHeadRows (A.headD 0) (exitCarry A.tail.reverse 1) (D.headD 0)")&&source.includes("(a=3 ∧ c=0 ∧ d=6) ∨ (a=7 ∧ c=1 ∧ d=15)"));
  const acceptedText=deps.suppliers.map(p=>docs[p.source_path]).join("\n");
  for(const name of ["List.zipWith_append","List.getLastD_concat"])check("stdlib.accepted_call_site:"+name,source.includes(name)&&acceptedText.includes(name));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check("source.option:"+option,source.includes(option));
  const code=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("source.no_untrusted_proof_primitives",!/\b(sorry|admit|native_decide|run_tac|implemented_by|unsafe)\b/.test(code)&&!/^\s*axiom\s/m.test(code));
  check("source.no_invalid_reduce_rewrite",!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/s.test(code));
  check("source.no_by_contra",!/\bby_contra\b/.test(code));
  const findings=input.mathematical_review;
  check("review.all_seven_bodies",findings.findings.length===7&&findings.findings.every(x=>x.status==="PASS"));
  check("review.no_corrections",findings.source_corrections.length===0&&findings.unresolved_source_objections.length===0);
  check("review.native_pending",findings.native_status==="PENDING_ROOT_OWNED_FIRST_EXECUTION");
  const failures=rows.filter(x=>x.status!=="PASS");
  return {schema:"p196-phase51-53-independent-data-validation/v1",status:failures.length?"FAIL":"PASS",execution_context:"CLOUD_V8_DATA_ONLY",checks:rows,check_count:rows.length,failures,summary:{author_files:32,total_bytes:538766,supplier_sources:13,project_contracts:27,accepted_authority_count:601,reachable_accepted_modules:seen.size,new_bodies:7,definitions:4,endpoints:4},runtime:{compiler_calls:0,checker_calls:0,accepted_replays:0,object_reads:0,archive_calls:0,source_execution:0}};
}
return validatePhase5153(input);
