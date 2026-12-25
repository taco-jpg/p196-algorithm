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




function validateHighRows(docs, params) {
  const checks=[];
  function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
  const source=docs["RootEightOpeningSixteenHighPhaseFourRows.lean"];
  const parent=docs["support/RootEightOpeningSixteenHighPhaseFour.lean"];
  const current=inspectLeanSource(source),old=inspectLeanSource(parent);
  check("source_exact_sha",sha256(source)===params.source.sha256);
  check("source_exact_bytes",utf8(source).length===params.source.utf8_bytes);
  for(const row of params.support) {
    check("support_hash_"+row.path,sha256(docs[row.path])===row.sha256);
    check("support_bytes_"+row.path,utf8(docs[row.path]).length===row.utf8_bytes);
  }
  for(const pair of params.acceptedPairs) {
    const path="support/"+pair.module.split(".").pop()+".lean";
    if(docs[path])check("accepted_source_"+pair.module,sha256(docs[path])===pair.source_sha256);
  }
  check("three_direct_imports",current.imports.length===3);
  check("direct_imports_exact",JSON.stringify(current.imports)===JSON.stringify(params.imports));
  check("three_public_audits",current.audits.length===3);
  check("all_audits_have_complete_declarations",current.audits.every(x=>current.declarations[x]?.header.endsWith(":=")));
  check("five_total_theorems",Object.keys(current.declarations).length===5);
  const oldHeader=old.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_high_phase4"].header.slice(0,-3).trimEnd();
  const newHeader=current.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_high_phase4_rows"].header;
  const oldRenamed=oldHeader.replace("theorem returning_phase10_twelve_one_sixteen_high_phase4","theorem returning_phase10_twelve_one_sixteen_high_phase4_rows");
  check("entire_old_physical_header_prefix_exact",newHeader.startsWith(oldRenamed+" ∧"));
  const oldTuple=parent.slice(parent.lastIndexOf("  exact ⟨")+8,parent.indexOf("\n\n#print",parent.lastIndexOf("  exact ⟨")));
  const newTuple=source.slice(source.lastIndexOf("  exact ⟨")+8,source.indexOf("\n\n#print",source.lastIndexOf("  exact ⟨")));
  check("old_tuple_159",oldTuple.slice(1,-1).split(",").length===159);
  check("new_tuple_160",newTuple.slice(1,-1).split(",").length===160);
  check("all_old_constructor_entries_exact",newTuple===oldTuple.slice(0,-1)+",hhigh_rows⟩");
  check("original_producer_obtained_once",source.split("returning_phase10_twelve_one_sixteen_high_phase4\n").length===2);
  check("same_high_witness_obtained",source.includes("hLimage,hNf,hNr,hrows,hpeel⟩ := hhigh_peel h16"));
  const innerOld=parent.slice(parent.indexOf("abbrev NineHeadTailPeel"),parent.indexOf("\nabbrev HighPhaseFourPeel")).trimEnd();
  const innerNew=source.slice(source.indexOf("abbrev NineHeadTailPeelRows"),source.indexOf("\nabbrev HighPhaseFourSevenRows")).trimEnd();
  check("inner_complete_original_fields_retained",innerNew.startsWith(innerOld.replace("abbrev NineHeadTailPeel ","abbrev NineHeadTailPeelRows ")+" ∧"));
  check("actual_tail_carry_coordinate",innerNew.endsWith("(exitCarry D3.tail.reverse 1)"));
  check("full_phase2_terminal16",source.includes("(hmap : phase2Residual E e=(2::D)++[16])"));
  check("neutral_nine_true_low_inlet1",source.includes("let W := List.zipWith (·+·) (digits T 1++[p])\n        (9::(digits T.reverse 0).reverse)"));
  check("source_reverse_actual_zero",source.includes("have hTr : exitCarry T.reverse 0=0 := hrzero"));
  check("whole_reversal_to_existing_shifted_nine",source.includes("have hid : W.reverse=ShiftedNinePrefix.word T.reverse p"));
  check("accepted_transport_called_once",source.split("ShiftedNinePrefix.source_zero_target_one").length===2);
  check("existing_equal_length_reversal_reused",source.includes("PhaseSevenFourteenReverse.reverse_zip_add"));
  check("full_word_source_nil_boundary",source.includes("List.getLastD_concat] at hh"));
  check("full_terminal_target_bound",source.includes("have htail : W=D++[16]")&&source.includes("have hx16 : x=16"));
  check("target_terminal_carry_preserved",source.includes("rw [←hid,htail,List.reverse_append,exit_append] at hout"));
  check("head_two_reverse_tail_one",source.includes("(htwo : d=2 → r=1)"));
  check("accepted_preimage_four_calls",[4,5,6,7].every(d=>source.includes("ffba_opening_phase4_preimage c s "+d+" hc hs")));
  check("seven_literal_rows",source.slice(source.indexOf("abbrev SevenHighRows"),source.indexOf("abbrev NineHeadTailPeelRows")).split(" ∧ r=").length===8);
  check("removed_zero_row_absent",!source.slice(source.indexOf("abbrev SevenHighRows"),source.indexOf("abbrev NineHeadTailPeelRows")).includes("c=4"));
  check("remaining_head_five_row_present",source.includes("(n=5 ∧ c=13 ∧ d=6 ∧ r=1)"));
  check("no_fresh_census_or_induction",!/\b(?:induction|native_decide|fin_cases|interval_cases)\b/.test(source));
  check("no_escape_or_unsupported_tactic",!/\b(?:sorry|admit|axiom|by_contra)\b/.test(source));
  check("no_reduce_procedure_in_rw",!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/.test(source));
  check("no_gate_or_eval_command",!/^#(?:eval|check)\b/m.test(source));
  check("accounting_namespace_opened",source.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
  check("resource_limits_unchanged",source.includes("maxHeartbeats 4000000")&&source.includes("maxRecDepth 10000"));
  return {schema:"p196-f16-high-seven-rows-author-validation/v1",status:"PASS_DATA_AND_INTERFACE_PRESERVATION_ONLY",execution_context:"CLOUD_V8_TEXT_HASH_ONLY",checks_passed:checks.length,checks,source_sha256:sha256(source),native_proof:"PENDING",independent_review:"PENDING",compiler_calls:0,checker_calls:0,intake_calls:0,numeric_queries:0,accepted_replays:0};
}

if(typeof module!=="undefined")module.exports={validateHighRows};
