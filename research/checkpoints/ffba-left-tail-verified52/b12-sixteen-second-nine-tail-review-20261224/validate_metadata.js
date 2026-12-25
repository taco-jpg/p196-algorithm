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
function validateLateF16(docs,authorManifest,authorBinding,core509) {
 const checks=[];
 const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw new Error(name)};
 const source=docs["RootEightThirteenTwelveSixteenNineExclusion.lean"];
 const original=docs["history/5ef2_initial_source.lean"];
 const intermediate=docs["history/413c_before_dependent_witness_fix.lean"];
 const changes=JSON.parse(docs["history/corrections.json"]);
 const deps=JSON.parse(docs["dependency_bindings.json"]);
 const iface=inspectLeanSource(source), prior=inspectLeanSource(intermediate), first=inspectLeanSource(original);
 const headers=x=>Object.fromEntries(Object.entries(x.declarations).map(([k,v])=>[k,v.header]));
 check("source50a1",sha256(source)==="50a1aff38b9129871269f803c4b2ae9adfb2ed1c611291084807626ce7979ff2");
 check("source_bytes",utf8(source).length===25269);
 check("headers16",Object.keys(iface.declarations).length===16);
 check("two_audits",iface.audits.length===2);
 check("all_original_headers_exact",JSON.stringify(headers(iface))===JSON.stringify(headers(first)));
 check("intermediate_headers_exact",JSON.stringify(headers(iface))===JSON.stringify(headers(prior)));
 check("all_imports_exact",JSON.stringify(iface.imports)===JSON.stringify(first.imports));
 check("all_audits_exact",JSON.stringify(iface.audits)===JSON.stringify(first.audits));
 const opts=s=>s.match(/^set_option .+$/gm);
 check("all_options_exact",JSON.stringify(opts(source))===JSON.stringify(opts(original)));
 check("no_proof_shortcuts",!/\b(?:sorry|admit|native_decide)\b/.test(source)&&!/^\s*axiom\b/m.test(source));
 check("no_new_induction_or_census",!/\b(?:induction|interval_cases|fin_cases)\b/.test(source));
 let reconstructed=original;
 for(const r of changes.short_list_replacements)reconstructed=reconstructed.replace(r.before,r.after);
 check("all_seven_short_list_deltas_exact",reconstructed===intermediate&&changes.short_list_replacements.length===7);
 reconstructed=reconstructed.replace(changes.dependent_cons_replacement.before,changes.dependent_cons_replacement.after);
 check("dependent_cons_delta_exact",reconstructed===source);
 let recovered=source.replace(changes.dependent_cons_replacement.after,changes.dependent_cons_replacement.before);
 for(const r of [...changes.short_list_replacements].reverse())recovered=recovered.replace(r.after,r.before);
 check("full_inverse_recovers_initial",recovered===original);
 check("history_no_compiler_failure",changes.observed_compiler_failure===false);
 check("corrected_reflexive_witness",source.includes("exact ⟨f,H,rfl,hf⟩")&&!source.includes("exact ⟨f,H,hword,hf⟩"));
 check("no_rewrite_of_simp_procedure",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/s.test(source));
 check("no_unavailable_contradiction_tactic",!/\bby_contra\b/.test(source));
 check("author36_files",Object.keys(docs).length===36&&authorManifest.file_count_including_manifest===36);
 for(const row of authorManifest.files)check("file_"+row.path,typeof docs[row.path]==="string"&&sha256(docs[row.path])===row.sha256&&utf8(docs[row.path]).length===row.utf8_bytes);
 for(const row of authorBinding.actual_tree_file_readbacks)check("blob_"+row.relative_path,gitBlobOfText(docs[row.relative_path],utf8)===row.git_blob);
 const projection=r=>[r.module,r.source_sha256,r.object_sha256,r.imports];
 const core501=JSON.parse(docs["evidence/accepted501_core.json"]);
 check("exact501_prefix_of509",core501.pairs.length===501&&JSON.stringify(core501.pairs.map(projection))===JSON.stringify(core509.pairs.slice(0,501).map(projection)));
 check("accepted_api_count15",deps.exact_accepted_api_tuples.length===15);
 for(const pair of deps.exact_accepted_api_tuples)check("accepted_"+pair.module,JSON.stringify(projection(pair))===JSON.stringify(projection(core509.pairs.find(r=>r.module===pair.module))));
 check("all19_source_snapshots",deps.source_snapshots.length===19);
 for(const r of deps.source_snapshots)check("api_source_"+r.module,sha256(docs[r.path])===r.sha256&&utf8(docs[r.path]).length===r.utf8_bytes);
 check("direct_imports_bound",JSON.stringify(iface.imports)===JSON.stringify(deps.direct_imports.map(r=>r.module)));
 check("four_adopted_reviews",deps.adopted_reviews.length===4);
 for(const r of deps.adopted_reviews)check("review_"+r.path,sha256(docs[r.path])===r.sha256&&/^PASS_/.test(JSON.parse(docs[r.path]).status));
 const parent=docs["support/RootEightThirteenTwelveSixteenNextHead.lean"];
 const pi=inspectLeanSource(parent);
 const oldName="UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_next_head";
 const newName="UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_second_ne_nine";
 const oldHeader=pi.declarations[oldName].header, newHeader=iface.declarations[newName].header;
 const oldTail=oldHeader.slice(oldHeader.indexOf("\n    (Q"));
 const newTail=newHeader.slice(newHeader.indexOf("\n    (Q"));
 check("entire_parent_statement_literal_prefix",newTail===oldTail.replace(/ :=$/," ∧\n          (F.headD 0=16 → D.tail.headD 0≠9) :="));
 function tuple(text,name) {
   const start=text.indexOf("theorem "+name),next=text.indexOf("\ntheorem ",start+1);
   const body=text.slice(start,next<0?text.length:next),at=body.lastIndexOf("exact ⟨hold,");
   return body.slice(at+"exact ⟨".length,body.indexOf("⟩",at)).split(",").map(x=>x.trim());
 }
 const a=tuple(parent,"returning_phase10_twelve_one_sixteen_next_head");
 const b=tuple(source,"returning_phase10_twelve_one_sixteen_second_ne_nine");
 check("71_to72_fields",a.length===71&&b.length===72);
 check("same_ordered_constructor_prefix",JSON.stringify(a)===JSON.stringify(b.slice(0,-1))&&b.at(-1)==="hnot");
 const trace=docs["support/RootEightPhaseTenTwelveOneTwoFour.lean"];
 check("same_Q_V_B_trace",trace.includes("Q 13=V ∧")&&trace.includes("PhaseFifteenNineteenHeadTrace Q V B ∧")&&trace.includes("PhaseFifteenTwelveOneSecondTrace Q B ∧")&&trace.includes("PhaseFifteenHeadTwoThirdTrace Q B ∧"));
 check("bounded_same_B_first_field",docs["support/RootEightPhaseSixteenPhysical.lean"].includes("bounded B ∧ B≠[] ∧ Q 15=11::B ∧"));
 check("full_terminal16_trace",docs["support/RootEightPhaseFourteenEnds.lean"].includes("phase14Prefix (N152CarrySeparation.NeutralRunInverse.aligned V 0 0)=\n      Q 15++[16]"));
 check("exact_second_state_coordinate",docs["support/RootEightPhaseFifteenTwelveOneSecondPhysical.lean"].includes("TwelveOneSourceSecondState (B.tail.headD 0)\n      (exitCarry B.tail.tail.reverse 1)"));
 check("exact_third_state_coordinate",docs["support/RootEightPhaseFifteenHeadTwoThirdPhysical.lean"].includes("(exitCarry (Q 13).tail.tail.tail.reverse 0) ((Q 14).tail.tail.headD 0)"));
 check("source_nine_unique_carry_one",docs["support/RootEightPhaseFifteenTwelveOneSecond.lean"].includes("[(9,1,0,6,0,3),(10,0,1,7,0,5),(14,1,10,7,0,5)"));
 check("source_third_five_carry_zero_nine",docs["support/RootEightPhaseFourteenHeadTwoThird.lean"].includes("(x=5 ∧ c=0 ∧ r=10 ∧ q=1 ∧ b=9)"));
 check("late_ten_ports_actual_row",docs["support/RootEightThirteenTwelveLateHeadCorrelations.lean"].includes("(d=10 ∧ c=1 ∧ a=2 ∧ t=10 ∧ n=0 ∧ w=1 ∧ q=5)"));
 check("empty_inlet_one_retained",docs["support/TraceExit.lean"].includes("| [], c => c"));
 check("full_A_terminal_preserved",source.includes("A2++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned H 1 1"));
 check("actual_D_reverse_tail_supplied",source.includes("have hDrr : exitCarry D.tail.tail.reverse 1=1")&&source.includes("h16data.2.2.2.2.2 hd9"));
 check("actual_residual_reverse_inlet",source.includes("exitCarry A2.reverse ((z+1)/10)≤1")&&source.includes("T=residualImage (2::0::A2) 8 z"));
 check("full_phase12_Q13_map",source.includes("T W (Q 13) hT hW hlate10.1 hT2 hlate10.2.1 rfl h13"));
 check("full_phase14_Q14_B_map",source.includes("phase14Prefix (Q 14)=(11::B)++[16]"));
 check("same_B_carry_zero_one_contradiction",source.includes("(hzero.2.symm.trans hone)")&&source.includes("hlater.2.2.2.1 hB9"));
 check("all_own_native_pending",authorManifest.native_execution===false&&authorManifest.proof_execution===false&&authorManifest.ref_action===false);
 return {schema:"p196-late-f16-independent-source-review-validation/v1",status:"PASS_STATIC_SOURCE_MATHEMATICS_AND_API_BINDINGS",execution_context:"CLOUD_V8_TEXT_HASH_ONLY",checks_passed:checks.length,checks,compiler_calls:0,checker_calls:0,numeric_queries:0,intake_calls:0,archive_reads:0,object_reads:0,native_calls:0};
}
