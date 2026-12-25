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
function validateTwelveOnePeer(input,H){
  const checks=[];const ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const {docs,binding,commit,tree,ancestors,reads}=input;
  const source=docs["RootEightThirteenTwelveSixteenTwelveOne.lean"];
  const parent=docs["support/RootEightThirteenTwelveSixteenTwelveZero.lean"];
  const manifest=JSON.parse(docs["manifest.json"]);
  const deps=JSON.parse(docs["dependency_bindings.json"]);
  const headerRecord=JSON.parse(docs["complete_headers.json"]);
  const info=H.inspectLeanSource(source),oldInfo=H.inspectLeanSource(parent);
  const core=JSON.parse(docs["evidence/accepted514_core.json"]);
  ck("source.sha256",H.sha256(source)==="9de1ed8694889ddb100329ec72ff69e7fc5d7e1c4c1668d6d5415c78abd2f2a4");
  ck("source.git_blob",H.gitBlobOfText(source,H.utf8)==="f03a835f847f8906d7de886c7521171224736c7f");
  ck("source.utf8_bytes",H.utf8(source).length===34218);
  ck("author.actual_commit",commit.sha==="a96d4c7d63945a5b615ad25e4458b9c9746fb5e1");
  ck("author.actual_tree",commit.tree.sha==="3bdfcb2fbfedfeb9957e8a27e8cf3259879d04b0");
  ck("author.ordered_parents",eq(commit.parents.map(x=>x.sha),["b97fb4d8679c1589669796001eb6b253f2cafc66","acb7ef51ef8a8579abdc9127da965b0171a89ae7"]));
  ck("author.binding_parents",eq(binding.parent_list,commit.parents.map(x=>x.sha)));
  const chain=binding.actual_ancestor_chain;
  for(let i=0;i<chain.length-1;i++){
    const at=ancestors[chain[i].path];
    const next=chain[i+1],name=next.path.split("/").pop();
    ck("author.actual_path."+next.path,at?.tree?.sha===chain[i].sha&&at.tree.tree.some(x=>x.path===name&&x.type==="tree"&&x.sha===next.sha));
  }
  ck("author.subtree",tree.sha===binding.source_subtree&&tree.sha==="174bcc8f144155df20f0746e80d4c17995a2071a"&&!tree.truncated);
  const leaves=tree.tree.filter(x=>x.type==="blob");
  ck("author.file_count",leaves.length===45&&Object.keys(docs).length===45&&binding.actual_tree_file_readbacks.length===45);
  ck("author.bytes",Object.values(docs).reduce((n,s)=>n+H.utf8(s).length,0)===717162);
  for(const row of binding.actual_tree_file_readbacks){
    const s=docs[row.relative_path],t=leaves.find(x=>x.path===row.relative_path);
    ck("author.content."+row.relative_path,typeof s==="string"&&H.sha256(s)===row.source_sha256&&H.utf8(s).length===row.utf8_bytes&&H.gitBlobOfText(s,H.utf8)===row.git_blob_sha);
    ck("author.tree."+row.relative_path,t?.sha===row.git_blob_sha&&t?.size===row.utf8_bytes&&t?.mode==="100644");
    ck("author.fresh_read."+row.relative_path,reads.some(x=>x.path===row.relative_path&&x.full_exact_readback&&x.sha256===row.source_sha256&&x.git_blob===row.git_blob_sha));
  }
  for(const row of manifest.files){ck("manifest."+row.path,H.sha256(docs[row.path])===row.sha256&&H.utf8(docs[row.path]).length===row.utf8_bytes);}
  ck("manifest.excluded_only_self",manifest.file_count_excluding_manifest===44&&manifest.files.length===44&&!manifest.files.some(x=>x.path==="manifest.json"));
  ck("manifest.source",manifest.source_sha256===H.sha256(source)&&manifest.source_git_blob===H.gitBlobOfText(source,H.utf8)&&manifest.source_utf8_bytes===34218);
  ck("source.import",eq(info.imports,["P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveZero"]));
  ck("source.header_count",Object.keys(info.declarations).length===11);
  ck("source.audits",eq(info.audits,manifest.endpoints)&&info.audits.length===2);
  ck("source.all_headers",eq(Object.fromEntries(Object.entries(info.declarations).map(([k,v])=>[k,v.header])),headerRecord.all_headers));
  const pName="UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_zero";
  const nName="UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_one";
  const ph=oldInfo.declarations[pName].header,nh=info.declarations[nName].header;
  ck("same_words.full_header_prefix",nh.replace("returning_phase10_twelve_one_sixteen_twelve_one","returning_phase10_twelve_one_sixteen_twelve_zero").startsWith(ph.replace(/\s*:=\s*$/,"")));
  const finalTuple=s=>{const p=s.lastIndexOf("exact ⟨");const q=s.indexOf("⟩",p);return s.slice(p+7,q).split(",").map(x=>x.trim()).filter(Boolean);};
  const oldTuple=finalTuple(parent),newTuple=finalTuple(source),mapped=oldTuple.map(x=>x==="htwelve"?"htwelve0":x);
  ck("same_words.parent74",oldTuple.length===74);
  ck("same_words.current75",newTuple.length===75);
  ck("same_words.all74_retained",eq(newTuple.slice(0,74),mapped));
  ck("same_words.append_only_htwelve1",newTuple[74]==="htwelve1");
  ck("same_words.author_tuple_metadata",eq(oldTuple,headerRecord.original_parent_witness_names)&&eq(newTuple,headerRecord.current_witness_names)&&eq(mapped,headerRecord.parent_witness_names));
  const oldBind=source.match(/obtain ⟨(hold,[\s\S]*?,htwelve0)⟩ :=\s*returning_phase10_twelve_one_sixteen_twelve_zero/);
  ck("same_words.actual_parent_consumption",!!oldBind&&eq(oldBind[1].split(",").map(x=>x.trim()),mapped));
  ck("same_words.identical_conditional",source.includes("have htwelve1 : "+headerRecord.append_only_conditional+" := by"));
  ck("controls.no_admissions",!/\b(sorry|admit|axiom|native_decide|run_tac)\b/.test(source));
  ck("controls.no_by_contra",!/\bby_contra\b/.test(source));
  ck("controls.no_simproc_rewrite",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/s.test(source));
  for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"]) ck("controls."+opt,source.includes(opt));
  ck("controls.accounting_namespace",source.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
  ck("context.exact_core",H.sha256(docs["evidence/accepted514_core.json"])==="236f495760932041cca56ded7dfa1f475aa963470c937578cbaa5646d8ef485a"&&core.pairs.length===514);
  ck("context.accepted_api_count",deps.exact_accepted_api_tuples.length===15);
  for(const t of deps.exact_accepted_api_tuples){
    const found=core.pairs.find(x=>x.module===t.module);
    ck("accepted.tuple."+t.module,!!found&&found.source_sha256===t.source_sha256&&found.object_sha256===t.object_sha256&&eq(found.imports,t.imports));
    const short=t.module.split(".").pop(),s=docs["support/"+short+".lean"];
    ck("accepted.source_api."+short,!!s&&H.sha256(s)===t.source_sha256&&eq(H.inspectLeanSource(s).imports,t.imports));
  }
  const nine=H.inspectLeanSource(docs["support/RootEightThirteenTwelveSixteenNineExclusion.lean"]);
  ck("dependencies.private_api_count",deps.private_parent_api_bindings.length===8);
  for(const a of deps.private_parent_api_bindings){
    ck("dependencies.private_api."+a.name,nine.declarations[a.name]?.header===a.header&&a.source_sha256===H.sha256(docs["support/RootEightThirteenTwelveSixteenNineExclusion.lean"]));
  }
  const following=docs["support/RootEightThirteenTwelveSixteenFollowingCarry.lean"];
  const used=[...new Set(source.match(/\bffba_sixteen_following_[A-Za-z0-9_]+\b/g)??[])].sort();
  ck("dependencies.six_consumed_macros",used.length===6);
  for(const token of used) ck("dependencies.macro."+token,following.includes('macro "'+token+'" : term =>')&&following.includes("`UniformCapLeftTailDynamics.ThirteenTwelveSixteenNineExclusion."+token.replace("ffba_sixteen_following_","")));
  const r=JSON.parse(docs["adopted_reviews/current_carry_successors_root_review.json"]);
  ck("dependencies.current_review",H.sha256(docs["adopted_reviews/current_carry_successors_root_review.json"])==="4a169c16e593513d0ba5e90ba6dd3cf63c9c21df8222f273f84698ee7cbc1e8d"&&r.status==="PASS_STATIC_SOURCE_MATHEMATICS_API_AND_EXACT_DELTA");
  for(const rev of deps.current_dependency_revisions){
    const s=docs["support/"+rev.module.split(".").pop()+".lean"];
    ck("dependencies.current_revision."+rev.module,H.sha256(s)===rev.source_sha256&&H.gitBlobOfText(s,H.utf8)===rev.git_blob_sha&&r.modules.some(x=>x.source_sha256===rev.source_sha256));
  }
  ck("dependencies.current_next_fronts",H.sha256(docs["support/RootEightPhaseSevenNextFronts.lean"])==="9a7356fc435f68528fb5a0b65a282493bffcd4259b8c13d8afa2f749d909df95"&&H.sha256(docs["adopted_reviews/current_next_fronts_root_review.json"])==="bb155e09ef6d062afbc816b44df32994f2260274919d973bf42cdef60f79456d");
  ck("boundary.full_A_terminal",source.includes("A2++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned H 1 1"));
  ck("boundary.full_phase14_terminal",source.includes("phase14Prefix (Q 14)=(11::B)++[16]"));
  ck("boundary.original_reverse_inlet",source.includes("exitCarry A2.reverse ((z+1)/10)"));
  ck("boundary.nil_A2_literal",source.includes("have hword : residualImage [] 6 z=[11]"));
  ck("boundary.true_forward_port",source.includes("have hPf : exitCarry P 0=1"));
  ck("boundary.dependent_cons_rfl",source.includes("exact ⟨f,H,rfl,hf⟩"));
  ck("boundary.folded_carry_before_expansion",source.includes("have hq : (11+exitCarry (j::Z).reverse 0)/10=1")&&source.includes("simpa only [List.reverse_cons,exit_append,exitCarry] using hq"));
  ck("boundary.same_trace_to_same_B",source.includes("Q h V B hold A D T W z hz hA hT hW h13bound hd10 hd12 hone"));
  const corrected=JSON.parse(docs["history/validator_correction.json"]);
  ck("history.author_regex_correction_only",corrected.source_changed===false&&corrected.execution_occurred===false&&corrected.current_result.passed===197&&corrected.original_result.failed_check==="existing_term_macro:ffba_sixteen_following_phase");
  return {schema:"p196-independent-text-api-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,summary:{passed:checks.filter(x=>x.pass).length,total:checks.length,source_count:1,endpoints:2,headers:11,author_files:45,author_utf8_bytes:717162,parent_fields:74,current_fields:75,accepted_api_tuples:15},execution:{context:"CLOUD_V8_TEXT_DATA_ONLY",native:0,python:0,lean:0,compiler:0,checker:0,intake:0,object_reads:0,accepted_replays:0,numerical_enumerations:0}};
}
