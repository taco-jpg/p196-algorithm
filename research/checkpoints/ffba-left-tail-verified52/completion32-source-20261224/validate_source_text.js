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




function validateCompletion32SourcePacket(packet) {
  const checks=[];
  const check=(name,passed,detail)=>{checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})});};
  const read=path=>{if(typeof packet[path]!=="string")throw Error("Missing text: "+path);return packet[path];};
  const obj=path=>JSON.parse(read(path));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const m=obj("manifest.json"),r=obj("registry.json").Completion32;
  const core=obj("context/accepted461_core.json"),context=obj("context/completion31_original_bindings.json");
  const gate=obj("lineage/original31/gate_receipt.json");
  const prior=obj("history/completion31/manifest.json");
  const priorRows=new Map(prior.targets.map(x=>[x.module,x]));
  const priorStatements=new Map(obj("history/completion31/endpoint_statements.json").map(x=>[x.name,x]));
  const accepted=new Map(core.pairs.map(x=>[x.module,x]));
  const selected=new Map(m.targets.map((x,i)=>[x.module,{...x,index:i}]));
  const gateRows=new Map(gate.targets.map(x=>[x.module,x]));
  const statements=obj("endpoint_statements.json"),byEp=new Map(statements.map(x=>[x.name,x]));
  const coverage=obj("module_review_coverage.json"),byCoverage=new Map(coverage.map(x=>[x.module,x]));
  check("Exact accepted461 core",sha256(read("context/accepted461_core.json"))==="b9b6f42f571d3e979fa1b1615b8c49ffaf5502055b5ae1cda837623e68ad6ab5");
  check("Exact original31 context",sha256(read("context/completion31_original_bindings.json"))==="3e7dd41c330c7049c4fb6e2d33b72605edd0112effe3745184a1f5e1f7cd028f");
  check("Exact original31 gate",sha256(read("lineage/original31/gate_receipt.json"))==="8685b49d1f146cd4f8387cc67acde2982e83f0eef4b2ba0604151be79a75ec8c");
  check("Exact Root original31 review",sha256(read("lineage/original31/root_original_review.json"))==="e430bbc9af307a54e0329323f4c4fe39af4128485b3b00a52ae7e3bce2453823");
  check("461 unique accepted tuples",core.pairs.length===461&&accepted.size===461);
  const passed=gate.targets.filter(x=>x.status==="PASSED");
  check("Original31 partition",passed.length===17&&gate.failed_modules.length===6&&gate.blocked_modules.length===22&&passed.reduce((n,x)=>n+x.endpoints.length,0)===28);
  check("Ordered accepted increment",eq(core.pairs.slice(444).map(x=>[x.module,x.source_sha256,x.object_sha256]),passed.map(x=>[x.module,x.source_sha256,x.object_sha256])));
  check("Whole original31 gate remains failed",context.whole_original_gate_passed===false);
  check("33 selected modules",m.targets.length===33&&selected.size===33&&eq(r.modules,m.targets.map(x=>x.module)));
  check("63 endpoint audits",r.endpoints.length===63&&new Set(r.endpoints).size===63&&statements.length===63&&eq(r.endpoints,m.targets.flatMap(x=>x.endpoints)));
  check("All accepted modules excluded",m.targets.every(x=>!accepted.has(x.module)));
  let sourceBytes=0,unchanged=0,repaired=0,preventive=0,added=0,oldHeaders=0;
  const directNames=new Set(),importedSelected=new Set();
  for(const t of m.targets) {
    const s=read(t.source_path),p=inspectLeanSource(s),old=priorRows.get(t.module),g=gateRows.get(t.module);
    sourceBytes+=utf8(s).length;
    check(t.module+" exact source pin",sha256(s)===t.source_sha256&&utf8(s).length===t.source_utf8_bytes);
    check(t.module+" exact imports and audit order",eq(p.imports,t.imports)&&eq(p.audits,t.endpoints));
    check(t.module+" exact target path",t.target_source_path===t.module.replaceAll(".","/")+".lean"&&t.source_path==="source_text/"+t.target_source_path+".txt");
    check(t.module+" no local proof placeholders",!/\b(sorry|admit)\s*(?:\n|$)/m.test(s)&&!/\bunsafe\s+(theorem|def)\b/.test(s));
    for(const im of p.imports) {
      const v=selected.get(im);
      if(v){importedSelected.add(im);check(t.module+" selected import order "+im,v.index<selected.get(t.module).index);}
      else if(accepted.has(im))directNames.add(im);
      else check(t.module+" approved toolchain import "+im,m.external_toolchain_imports.includes(im));
    }
    const c=byCoverage.get(t.module);
    check(t.module+" source review coverage",!!c&&c.source_sha256===t.source_sha256&&c.reviews.length>0);
    if(c)for(const rv of c.reviews)check(t.module+" review pin "+rv.path,sha256(read(rv.path))===rv.sha256);
    for(const ep of p.audits) {
      const d=p.declarations[ep],e=byEp.get(ep);
      const h=d?.header.replace(/\s*:=\s*$/,"");
      check(ep+" complete current header",!!d&&!!e&&e.module===t.module&&e.source_sha256===t.source_sha256&&e.header===h&&e.header_sha256===sha256(h)&&r.endpoint_modules[ep]===t.module);
      if(old){const before=priorStatements.get(ep);check(ep+" original31 audited header preserved",!!before&&before.header===h);oldHeaders++;}
    }
    const scope=t.provenance.scope;
    if(scope==="unchanged_completion31_blocked_source") {
      unchanged++;check(t.module+" exact original blocked bytes",g?.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"&&old.source_sha256===t.source_sha256&&g.source_sha256===t.source_sha256);
    } else if(scope==="repaired_actual_completion31_failure") {
      repaired++;
      const base="lineage/original31/"+t.module.split(".").pop()+"/";
      const before=read(base+"source.before.lean.txt"),receipt=obj(base+"receipt.json"),record=obj(base+"gate_record.json"),log=read(base+"compile.log"),bp=inspectLeanSource(before);
      check(t.module+" exact original failed source",g?.status==="FAILED_NOT_ACCEPTED"&&sha256(before)===g.source_sha256&&sha256(before)===old.source_sha256&&receipt.source_sha256===g.source_sha256);
      check(t.module+" exact original receipt and compile log",sha256(read(base+"receipt.json"))===g.builder_receipt_sha256&&receipt.steps.find(x=>x.name==="compile").log_sha256===sha256(log)&&receipt.passed===false);
      check(t.module+" original gate record preserved",eq(g,record));
      check(t.module+" all prior declarations and options unchanged",Object.entries(bp.declarations).every(([n,d])=>p.declarations[n]?.header===d.header)&&eq(bp.imports,p.imports)&&eq((before.match(/^set_option.*$/gm)||[]),(s.match(/^set_option.*$/gm)||[])));
    } else if(scope==="preventive_completion31_blocked_successor") {
      preventive++;
      const before=read("history/preventive/"+t.module.split(".").pop()+"/history/source.before.lean"),bp=inspectLeanSource(before);
      check(t.module+" preventive original blocked status",g?.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"&&sha256(before)===g.source_sha256&&t.provenance.own_compile_failure_claimed===false);
      check(t.module+" preventive complete headers and imports unchanged",Object.entries(bp.declarations).every(([n,d])=>p.declarations[n]?.header===d.header)&&eq(bp.imports,p.imports));
    } else {
      added++;check(t.module+" reviewed new module was not requested in31",scope.startsWith("new_reviewed")&&!gateRows.has(t.module));
    }
  }
  const roots=m.targets.filter(x=>!importedSelected.has(x.module)).map(x=>x.module);
  const direct=m.accepted_direct_dependencies;
  check("Exact 25 accepted direct tuples",direct.length===25&&directNames.size===25&&direct.every(x=>directNames.has(x.module)&&eq(x,accepted.get(x.module))));
  check("Exact four terminal registry roots",roots.length===4&&eq(roots,m.selection_revision.registry_roots));
  check("Selected source UTF8 bytes",sourceBytes===257422);
  check("Selection partition",repaired===6&&unchanged===21&&preventive===1&&added===5);
  check("Original pending targets selected once",m.targets.filter(x=>gateRows.has(x.module)).length===28&&gate.targets.filter(x=>x.status!=="PASSED").every(x=>selected.has(x.module)));
  check("52 original pending audited headers preserved",oldHeaders===52);
  check("Current strengthened B10 source",selected.get("P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoSevenPhaseSeven")?.source_sha256==="36ae5c1675f7f66dcee64facfcf76b1b45233f70f3dbc6ddec0bf56b13fe46bb");
  check("Current repaired SevenEight dependency",selected.get("P196.UniformCapLeftTailDynamics.RootEightPhaseSevenEightComplete")?.source_sha256==="95f0e8e9961cd17eb01d7a23a88494275442382402975dd63f8eb6246440a1c5");
  check("Current preventive Forty consumer",selected.get("P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTerminal")?.source_sha256==="778551cd06b86855505a36ef1edb21b241f41c0f918e6be19fe9940d8b4bf5b2");
  const failures=checks.filter(x=>!x.passed);
  return {schema:"p196-completion32-source-text-validation/v1",status:failures.length?"FAIL_CLOUD_TEXT_DATA_ONLY":"PASS_CLOUD_TEXT_DATA_ONLY",execution_context:"CLOUD_V8_TEXT_ONLY_NATIVE_ENVIRONMENT_OFFLINE",check_count:checks.length,failures,checks,modules:m.targets.length,endpoints:r.endpoints.length,source_utf8_bytes:sourceBytes,accepted_pairs:core.pairs.length,registry_roots:roots,direct_accepted_dependencies:direct.length,repaired_original_failures:repaired,unchanged_original_blocks:unchanged,preventive_original_blocks:preventive,new_reviewed_modules:added,compiler_calls:0,checker_calls:0,numeric_queries:0,intake_calls:0,accepted_object_reads:0,all_selected_native_gates:"PENDING",p196_decided:false};
}
