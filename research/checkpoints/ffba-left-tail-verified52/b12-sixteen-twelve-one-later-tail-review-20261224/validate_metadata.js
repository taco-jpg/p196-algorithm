// Data-only source and metadata validation; no Lean or mathematical search execution.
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
function validateTwelveOneLaterPeer(input,H){
 const checks=[];const ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const {docs,binding,commit,tree,ancestors,reads}=input;
 const source=docs["RootEightThirteenTwelveSixteenTwelveOneLater.lean"];
 const parent=docs["support/RootEightThirteenTwelveSixteenTwelveOne.lean"];
 const manifest=JSON.parse(docs["manifest.json"]),deps=JSON.parse(docs["dependency_bindings.json"]);
 const header=JSON.parse(docs["complete_headers.json"]),core=JSON.parse(docs["evidence/accepted514_core.json"]);
 const info=H.inspectLeanSource(source),prior=H.inspectLeanSource(parent);
 ck("source.sha256",H.sha256(source)==="21ca5fb41699527ce171b35a673754b9cecf6244a785005c6f91b1459db025d2");
 ck("source.git_blob",H.gitBlobOfText(source,H.utf8)==="71ae4363b1d6d129df7af06cf7afd5e5b0618af0");
 ck("source.utf8_bytes",H.utf8(source).length===13869);
 ck("publication.commit",commit.sha===binding.commit&&commit.sha==="26a5e573c0e8f073404ffa6a404ec0563aae6b32");
 ck("publication.tree",commit.tree.sha===binding.tree&&binding.tree==="7b8a7c4e5f209745a52d33005ede9477fe06d37c");
 ck("publication.sole_parent",eq(commit.parents.map(x=>x.sha),["f2ca475df045c3154ef65c249712bf748ce76583"])&&eq(binding.parents,commit.parents.map(x=>x.sha)));
 ck("publication.ancestor_count",ancestors.length===4);
 for(const [n,r] of ancestors.entries())ck("publication.ancestor."+n,r.all_other_siblings_exact&&r.current_entry.type==="tree");
 ck("publication.subtree",tree.sha===binding.source_subtree&&tree.sha==="f9704f8c9b19add2bb751abff4a65daa6fe022a7"&&tree.truncated===false);
 const leaves=tree.tree.filter(x=>x.type==="blob");
 ck("packet.file_count",leaves.length===27&&Object.keys(docs).length===27&&binding.actual_tree_file_readbacks.length===27);
 ck("packet.total_bytes",Object.values(docs).reduce((n,t)=>n+H.utf8(t).length,0)===529761);
 for(const r of binding.actual_tree_file_readbacks){
  const t=docs[r.relative_path],e=leaves.find(x=>x.path===r.relative_path),fresh=reads[r.relative_path];
  ck("packet.content."+r.relative_path,typeof t==="string"&&H.sha256(t)===r.source_sha256&&H.utf8(t).length===r.utf8_bytes&&H.gitBlobOfText(t,H.utf8)===r.git_blob_sha);
  ck("packet.actual_tree."+r.relative_path,e?.sha===r.git_blob_sha&&e?.size===r.utf8_bytes&&e?.mode==="100644");
  ck("packet.fresh_read."+r.relative_path,fresh?.readback==="FRESH_FULL_CONTENT_EXACT"&&fresh?.git_blob_sha===r.git_blob_sha&&fresh?.sha256===r.source_sha256&&fresh?.utf8_bytes===r.utf8_bytes);
 }
 ck("manifest.inventory_count",manifest.files_excluding_manifest.length===26&&manifest.file_count_including_manifest===27);
 for(const r of manifest.files_excluding_manifest)ck("manifest."+r.path,H.sha256(docs[r.path])===r.sha256&&H.utf8(docs[r.path]).length===r.utf8_bytes);
 ck("manifest.source",manifest.source_sha256===H.sha256(source)&&manifest.source_git_blob===H.gitBlobOfText(source,H.utf8)&&manifest.source_utf8_bytes===13869);
 ck("source.imports",eq(info.imports,["P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveOne","P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSixPhysical"]));
 ck("source.audit_names",eq(info.audits,manifest.endpoints)&&info.audits.length===2);
 ck("source.header_count",Object.keys(info.declarations).length===5&&manifest.header_count===5);
 ck("source.full_headers",eq(Object.fromEntries(Object.entries(info.declarations).map(([n,r])=>[n,r.header])),header.all_headers));
 const pname="UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_one";
 const nname=pname+"_later";
 const ph=prior.declarations[pname].header,nh=info.declarations[nname].header;
 ck("transport.literal_full_parent_header",nh.replace("returning_phase10_twelve_one_sixteen_twelve_one_later","returning_phase10_twelve_one_sixteen_twelve_one").startsWith(ph.replace(/\s*:=\s*$/,"")));
 const tuple=t=>{const i=t.lastIndexOf("exact ⟨"),j=t.indexOf("⟩",i);return t.slice(i+7,j).split(",").map(x=>x.trim()).filter(Boolean);};
 const pt=tuple(parent),nt=tuple(source);
 ck("transport.75_to_76",pt.length===75&&nt.length===76&&eq(nt.slice(0,75),pt)&&nt[75]==="hlater1");
 ck("transport.tuple_metadata",eq(pt,header.parent_witness_names)&&eq(nt,header.current_witness_names)&&header.parent_entry_count===75&&header.current_entry_count===76);
 const obtain=source.match(/obtain ⟨(hold,[\s\S]*?,htwelve1)⟩ :=\s*returning_phase10_twelve_one_sixteen_twelve_one\s+Q h R z hz hrow10 V B htrace/);
 ck("transport.same_original_parent_once",!!obtain&&eq(obtain[1].split(",").map(x=>x.trim()),pt)&&(source.match(/:=\s*returning_phase10_twelve_one_sixteen_twelve_one\s+/g)||[]).length===1);
 ck("transport.same_B_at_consumer",source.includes("V B hold hB10 hBzero"));
 ck("transport.actual_P_word",source.includes("Q h (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1) h12"));
 ck("transport.B0_occurrence_only_obtain",(source.match(/\bB0\b/g)||[]).length===1&&source.includes("obtain ⟨B0,htrace0"));
 ck("transport.B0_not_substituted",!/\b(?:subst|rw)\b[^\n]*B0/.test(source));
 ck("transport.Q_only_support_used",source.includes("Q h P hrow12 h6")&&source.includes("rcases hnew.2 with ⟨h10,_⟩|⟨h14,_,_⟩ <;> omega"));
 ck("accepted.core_pin",H.sha256(docs["evidence/accepted514_core.json"])==="236f495760932041cca56ded7dfa1f475aa963470c937578cbaa5646d8ef485a");
 ck("accepted.core_count",core.pairs.length===514&&deps.accepted_api_boundary.count===514);
 ck("accepted.tuple_count",deps.exact_accepted_api_tuples.length===8);
 for(const r of deps.exact_accepted_api_tuples){
  const orig=core.pairs.find(x=>x.module===r.module);
  ck("accepted.tuple."+r.module,eq(orig,r));
  const snap=deps.source_snapshots.find(x=>x.module===r.module);
  ck("accepted.snapshot."+r.module,!!snap&&H.sha256(docs[snap.path])===r.source_sha256&&eq(H.inspectLeanSource(docs[snap.path]).imports,r.imports));
 }
 ck("dependencies.direct_imports",eq(deps.direct_imports.map(x=>x.module),info.imports));
 for(const r of deps.source_snapshots)ck("dependencies.snapshot."+r.path,H.sha256(docs[r.path])===r.source_sha256&&H.utf8(docs[r.path]).length===r.utf8_bytes);
 for(const [name,r] of Object.entries(deps.api_headers))ck("dependencies.header."+name,H.sha256(docs[r.path])===r.source_sha256&&H.inspectLeanSource(docs[r.path]).declarations[name]?.header===r.header);
 ck("reviews.parent_exact",H.sha256(docs["adopted_reviews/twelve_one_tail_review.json"])==="0c4c907f6a681bd7f06cb48668ed16c01d4ea271d3f0fee62b81d3289af76f14");
 ck("reviews.current_carries_exact",H.sha256(docs["adopted_reviews/current_carry_successors_root_review.json"])==="4a169c16e593513d0ba5e90ba6dd3cf63c9c21df8222f273f84698ee7cbc1e8d");
 ck("reviews.parent_source_exact",H.sha256(parent)==="9de1ed8694889ddb100329ec72ff69e7fc5d7e1c4c1668d6d5415c78abd2f2a4");
 const rows=docs["support/RootEightPhaseFifteenTwelveOneSecond.lean"];
 for(const row of ["(10,0,1,7,0,5)","(5,0,11,9,1,9,6)","(5,1,12,10,0,0,6)","(5,1,12,10,1,1,7)"])ck("accepted.literal_row."+row,rows.includes(row));
 const edges=docs["support/RootEightPhaseTwentyThreeSixEdges.lean"];
 ck("support.actual_Q21_10_or_14",edges.includes("abbrev PhaseTwentyOneSixSecondState (A D : List Nat) : Prop :=")&&edges.includes("A.tail.headD 0=10 ∧ exitCarry A.tail.tail.reverse 1=0")&&edges.includes("A.tail.headD 0=14 ∧ exitCarry A.tail.tail.reverse 1=1"));
 ck("proof.source_state_filter",source.includes("(hx : x=10) (hc : c=0) : r=1 ∧ e=7 ∧ g=0 ∧ a=5"));
 ck("proof.later_state_rejects_only_following_zero",source.includes("⟨_,_,_,h9,_,_,h6⟩")&&source.includes("exact ⟨hc,hw,hs,Or.inl ⟨hh,hv,hp⟩⟩")&&source.includes("exact ⟨hc,hw,hs,Or.inr ⟨hh,hv,hp⟩⟩"));
 ck("proof.exact_actual_port_projections",source.includes("hlater.2.2.2.1 hB10 hBzero")&&source.includes("hlater.2.2.2.2.1 hports.2.2.2"));
 ck("proof.reverse_bound_uses_actual_zero_inlet",source.includes("exit_bound Y.reverse 0 (by decide)")&&source.includes("(x+exitCarry Y.reverse 0)/10=1")&&source.includes("simpa only [List.reverse_cons,exit_append,exitCarry] using hr"));
 ck("proof.nil_suffix_guard",source.includes("have hbad : (0:Nat)=1")&&source.includes("simpa only [List.reverse_nil,exitCarry] using hr"));
 ck("proof.Q19_short_boundaries",source.includes("simp only [hword,List.tail_nil,List.not_mem_nil] at hx")&&source.includes("simp only [hword,List.tail_cons,List.tail_nil,List.not_mem_nil] at hx"));
 ck("proof.explicit_same_tail_membership",source.includes("apply hQ19 x\n        rw [hword]\n        exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hmem)"));
 ck("proof.lower_bound_actual_tail",source.includes("(Q 19).tail.tail htail hlate.1"));
 ck("source.options_preserved",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(t=>source.includes(t)));
 ck("source.no_sorry_admit_axiom",!/\b(?:sorry|admit|axiom)\b/.test(source));
 ck("source.no_known_tactic_defects",!/\bby_contra\b/.test(source)&&!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/.test(source));
 const hist=JSON.parse(docs["history/initial_validation.json"]),cur=JSON.parse(docs["author_validation.json"]),cor=JSON.parse(docs["history/validator_correction.json"]);
 ck("history.author_initial94of95",hist.check_count===95&&hist.passed===94&&hist.failed.length===1);
 ck("history.author_current95",cur.check_count===95&&cur.passed===95&&cur.failed.length===0);
 ck("history.source_unchanged",cor.status==="UNEXECUTED_SOURCE_UNCHANGED"&&cor.source_sha256===H.sha256(source)&&cor.native_execution===0);

 const additional=input.additional_sources;
 for(const [base,module,sha,blob,bytes] of [
 ["RootEightPhaseEighteenPhysical.lean","P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPhysical","66b1bba08e909d61e02b31f7926cd831656156ff5a09f45a527dc0d2c8722e1d","55ecaaec35488d4732a40c73fae6c987053d7f4a",4715],
 ["RootEightPhaseNineteenHeadPhysical.lean","P196.UniformCapLeftTailDynamics.RootEightPhaseNineteenHeadPhysical","c623af356601571fe307cc7612e847f41748170db3ef7a51bc3a8f39e8617235","6cdefb73a2407b73148b48528ad6a023631eee3d",2941]
 ]){
  const t=additional[base],r=core.pairs.find(x=>x.module===module);
  ck("additional.source."+base,H.sha256(t)===sha&&H.utf8(t).length===bytes&&H.gitBlobOfText(t,H.utf8)===blob);
  ck("additional.accepted."+base,r?.source_sha256===sha&&eq(r.imports,H.inspectLeanSource(t).imports));
 }
 ck("trace.phase15_third_is_phase19",docs["support/RootEightPhaseFifteenNineteenHeadPhysical.lean"].includes("PhaseFourteenEnds Q V ∧ PhaseSixteenEighteenTrace Q B ∧\n    PhaseNineteenHeadTrace Q U ∧"));
 ck("trace.phase19_first_is_phase18",additional["RootEightPhaseNineteenHeadPhysical.lean"].includes("abbrev PhaseNineteenHeadTrace (Q : Nat → List Nat) (U : List Nat) : Prop :=\n  PhaseEighteenTwentyTrace Q U ∧"));
 ck("trace.phase18_third_bounds_actual_Q19",additional["RootEightPhaseEighteenPhysical.lean"].includes("bounded U ∧ Q 18=U ∧ bounded (Q 19) ∧"));
 ck("trace.exact_three_destructurings",source.includes("rcases htrace15 with ⟨_,_,h19,_⟩\n  rcases h19 with ⟨h18,_,_⟩\n  rcases h18 with ⟨_,_,hQ19,_⟩"));
 return{schema:"p196-independent-text-api-validation/v1",status:checks.every(r=>r.pass)?"PASS":"FAIL",checks,summary:{passed:checks.filter(r=>r.pass).length,total:checks.length,source_count:1,endpoint_count:2,headers:5,author_files:27,author_utf8_bytes:529761,parent_fields:75,current_fields:76,accepted_tuples:8,review_only_accepted_snapshots:2},execution:{context:"CLOUD_V8_TEXT_DATA_ONLY",native:0,python:0,lean:0,compiler:0,checker:0,intake:0,object_reads:0,accepted_replays:0,numerical_enumerations:0}};
}
