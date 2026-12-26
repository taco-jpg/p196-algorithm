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

function validatePhase49Filter(input){
 const checks=[];function ck(id,ok,detail){checks.push({id,status:ok?"PASS":"FAIL",detail:detail??null});}
 const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
 const eq=(a,b)=>stable(a)===stable(b),docs=input.documents;
 const source=docs["RootEightPhaseFortyNineFiftyTwoHeadRows.lean"],I=inspectLeanSource(source);
 const deps=JSON.parse(docs["dependency_bindings.json"]),core=JSON.parse(docs["accepted_context/core601.json"]),coreBy=new Map(core.pairs.map((x,i)=>[x.module,{row:x,index:i}]));
 const apis=JSON.parse(docs["api_contracts.json"]),headers=JSON.parse(docs["complete_headers.json"]).headers,defs=JSON.parse(docs["complete_definitions.json"]),reg=JSON.parse(docs["endpoint_registry.json"]),prior=JSON.parse(docs["prior_result_preservation.json"]);
 ck("source.sha256",sha256(source)==="01c841fc6b50c5b6a17a24620e2ccfcc4d394ffa1f3392ed85a1d68e29e48895");
 ck("source.git",gitBlobOfText(source,utf8)==="ded65a96c31e8fcee2c3bf1df6708bdf6121cf2d");
 ck("source.bytes",utf8(source).length===8231);
 ck("documents.count",Object.keys(docs).length===30&&input.expected.length===30);
 for(const p of input.expected){
   const t=docs[p.path];ck("document.sha:"+p.path,typeof t==="string"&&sha256(t)===p.sha256);
   ck("document.blob:"+p.path,typeof t==="string"&&gitBlobOfText(t,utf8)===p.git_blob);
   ck("document.bytes:"+p.path,typeof t==="string"&&utf8(t).length===p.bytes);
 }
 ck("core.exact",sha256(docs["accepted_context/core601.json"])==="20b7afc99831881e0974bd5fd0b35c97ec4f163e80b3bdbc0fc3a3c777b5b014"&&deps.accepted_authority.sha256===sha256(docs["accepted_context/core601.json"]));
 ck("core.count",core.accepted_count===601&&core.pairs.length===601&&coreBy.size===601);
 ck("suppliers.count",deps.suppliers.length===14&&deps.suppliers.filter(p=>p.accepted_tuple).length===13);
 for(const p of deps.suppliers){
   const t=docs[p.source_path];ck("supplier.sha:"+p.module,sha256(t)===p.source_sha256);
   ck("supplier.git:"+p.module,gitBlobOfText(t,utf8)===p.git_blob);
   ck("supplier.bytes:"+p.module,utf8(t).length===p.bytes);
   if(p.accepted_tuple){
     const a=coreBy.get(p.module);ck("supplier.accepted_tuple:"+p.module,!!a&&eq(a.row,p.accepted_tuple));
     ck("supplier.accepted_order:"+p.module,!!a&&a.index===p.accepted_order_index);
     ck("supplier.imports:"+p.module,eq(inspectLeanSource(t).imports,p.accepted_tuple.imports));
   }else{
     ck("supplier.pending_exact",p.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneFiftyThreeComplete"&&p.source_sha256==="f2e7970fc9a4bdee9ba216dcf43470f93e42abe0ff031fdfd47c6fe1330b2c60"&&p.status==="SOURCE_ONLY_NATIVE_PENDING_ROOT_OWNED"&&!coreBy.has(p.module));
   }
 }

 const pendingBy=new Map(deps.suppliers.filter(p=>!p.accepted_tuple).map(p=>[p.module,p]));
 const seen=new Set(),missing=[];
 function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;seen.add(m);if(coreBy.has(m)){coreBy.get(m).row.imports.forEach(visit);return;}const p=pendingBy.get(m);if(p){inspectLeanSource(docs[p.source_path]).imports.forEach(visit);return;}missing.push(m);}
 I.imports.forEach(visit);
 ck("imports.complete_closure",missing.length===0&&seen.size===245,{count:seen.size,missing});
 ck("imports.accepted_subset",Array.from(seen).filter(m=>coreBy.has(m)).length===244);
 ck("imports.pending_subset",eq(Array.from(seen).filter(m=>!coreBy.has(m)),["P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneFiftyThreeComplete"]));
 ck("imports.all_suppliers_reachable",deps.suppliers.every(p=>seen.has(p.module)));
 ck("apis.count",apis.length===32);
 for(const a of apis){
   const t=docs["support/"+a.module.replaceAll(".","/")+".lean"];
   ck("api.complete:"+a.module+"."+a.name,typeof t==="string"&&t.includes(a.full_text));
   ck("api.sha:"+a.module+"."+a.name,typeof t==="string"&&sha256(t)===a.source_sha256);
   ck("api.git:"+a.module+"."+a.name,a.source_git_blob===null||gitBlobOfText(t,utf8)===a.source_git_blob);
 }
 const peer=JSON.parse(docs["dependency_reviews/phase51_fiftythree_tail_review.json"]);
 ck("dependency.peer_exact",sha256(docs["dependency_reviews/phase51_fiftythree_tail_review.json"])==="35379d99b2813e3f95768ce14ea9ccf1e383d62979a722dd65fd3378f1eec3a3");
 ck("dependency.peer_source",peer.source.sha256==="f2e7970fc9a4bdee9ba216dcf43470f93e42abe0ff031fdfd47c6fe1330b2c60"&&peer.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API"&&peer.native_status==="SOURCE_ONLY_NATIVE_PENDING_ROOT_OWNED");
 const sb=JSON.parse(docs["dependency_publication/phase51_fiftythree_source_binding.json"]),pb=JSON.parse(docs["dependency_publication/phase51_fiftythree_peer_binding.json"]);
 ck("dependency.source_commit",sb.commit==="96b6002f8b3fdabd736fabb8454f14bb8dfd8430"&&sb.entries.some(p=>p.git_blob==="8602fd608657e34cd7ed11306a26afcce36fc8bf"));
 ck("dependency.peer_commit",pb.commit==="79597ffd5c6660ae9d148d17444da592bd43e768"&&pb.review_git_blob==="ba1d5087d5271a499bfc1c56fdfc6149a836be81");
 ck("headers.count",Object.keys(I.declarations).length===3&&Object.keys(headers).length===3);
 for(const [n,p] of Object.entries(I.declarations))ck("header:"+n,p.header===headers[n]);
 ck("definitions.count",defs.length===3);
 for(const x of defs)ck("definition:"+x.name,source.includes(x.full_text));
 ck("registry.module",reg.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineFiftyTwoHeadRows"&&!coreBy.has(reg.module));
 ck("registry.source",reg.source_sha256===sha256(source)&&reg.source_bytes===utf8(source).length);
 ck("registry.imports",eq(I.imports,reg.imports)&&eq(I.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneFiftyThreeComplete"]));
 ck("registry.audits",eq(I.audits,reg.endpoints)&&I.audits.length===2);
 ck("registry.pending",reg.status==="SOURCE_ONLY_NATIVE_PENDING_ROOT_OWNED"&&reg.pending_dependency_sha256==="f2e7970fc9a4bdee9ba216dcf43470f93e42abe0ff031fdfd47c6fe1330b2c60");

 const norm=s=>s.replace(/\s+/g," ").trim(),result=h=>h.split(" :\n").at(-1).replace(/ :=$/,"").trim();
 const pending=docs["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFiftyOneFiftyThreeComplete.lean"];
 const oldHeader=inspectLeanSource(pending).declarations["UniformCapLeftTailDynamics.PhaseFiftyOneFiftyThreeComplete.returning_phase51_fiftythree_complete"].header;
 const newHeader=I.declarations["UniformCapLeftTailDynamics.PhaseFortyNineFiftyTwoHeadRows.returning_phase49_fiftytwo_head_rows"].header;
 ck("prior.exact_headers",prior.supplier_header===oldHeader&&prior.current_header===newHeader);
 ck("prior.complete_result_prefix",norm(result(newHeader)).startsWith(norm(result(oldHeader))+" ∧ ")&&prior.normalized_prefix_exact);
 ck("prior.saved_constructor",source.includes("refine ⟨hkeep.1,hkeep.2.1,hkeep.2.2,?_⟩"));
 ck("words.full_terminal16",defs.find(x=>x.name==="FortyNineFiftyTwoWords").full_text.includes("phase50Prefix D=E++[16]"));
 ck("words.full_alignment",source.includes("D=N152CarrySeparation.NeutralRunInverse.aligned A 1 0")&&source.includes("X=N152CarrySeparation.NeutralRunInverse.aligned T ((a+1)/10) 0"));
 ck("words.actual_outlets",source.includes("(a+exitCarry T.reverse 0)/10=0")&&source.includes("c=b%10+1+(b+exitCarry X.reverse 0)/10"));
 ck("words.nil_A_guard",source.includes("have hbad : (1:Nat)=0 := hAf"));
 ck("words.nil_D_guard",source.includes("| nil => cases hDshape"));
 ck("words.nil_E_guard",source.includes("change (0:Nat)=3 ∨ 0=7 at hcset"));
 ck("words.tail_bounds",source.includes("bounded T ∧ bounded X ∧ bounded Y"));
 ck("words.explicit_reverse_membership",(source.match(/List\.mem_reverse\.mp hx/g)||[]).length===2);
 ck("words.cases_witnesses",source.includes("rfl,rfl,rfl,hT,hX,hY,hXword,hquot,hb,hc,hq,hu"));
 ck("scalar.actual_rows",eq(JSON.parse(docs["mathematical_contract.json"]).actual_rows.necessary_rows,[[0,1,2,3,0,6],[2,1,6,7,1,15],[5,0,11,3,0,6],[7,0,15,7,1,15]]));
 ck("scalar.no_realizability_claim",JSON.parse(docs["mathematical_contract.json"]).actual_rows.realizability_claim===false);
 ck("scalar.small_quotient",source.includes("have hbu : (b+u)/10=0 := Nat.div_eq_of_lt (by omega)"));
 ck("scalar.large_quotient",source.includes("have hbu : (b+u)/10=1 := by omega")&&source.includes("have hbm : b%10=b-10 := by omega"));
 ck("physical.same_Q_call",source.includes("phase49_phase50_actual_rows (Q 49) (Q 50) (Q 51) (Q 52)"));
 ck("physical.actual_maps",source.includes("h49 h50 h51 h49f h49r h50word h50map hrows"));
 for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])ck("option:"+o,source.includes("set_option "+o));
 const code=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("source.no_untrusted_primitives",!/\b(sorry|admit|native_decide|run_tac|unsafe|implemented_by)\b/.test(code)&&!/^\s*axiom\s/m.test(code));
 ck("source.no_by_contra",!/\bby_contra\b/.test(code));
 ck("source.no_reduce_rw",!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Div|Mod|Add)/s.test(code));
 const failures=checks.filter(x=>x.status==="FAIL");
 return{schema:"p196-phase49-52-author-data-validation/v1",status:failures.length?"FAIL":"PASS",execution_context:"CLOUD_V8_DATA_ONLY",check_count:checks.length,checks,failures,summary:{input_files:30,new_bodies:3,new_definitions:3,endpoints:2,full_supplier_sources:14,accepted_supplier_sources:13,pending_suppliers:1,full_api_contracts:32,accepted_reachable_modules:244,pending_reachable_modules:1},runtime:{compiler_calls:0,checker_calls:0,accepted_replays:0,object_reads:0,archive_reads:0,source_execution:0}};
}
return validatePhase49Filter(input);
