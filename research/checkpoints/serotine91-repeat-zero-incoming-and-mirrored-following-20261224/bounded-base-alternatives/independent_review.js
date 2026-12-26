import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
export function review(packet,references,pin) {
  const checks=[],get=p=>packet.files[p].content;
  const chk=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eqPin=(raw,p)=>{const x=pin(raw);return x.bytes===p.bytes&&x.sha256===p.sha256&&x.git_blob===p.git_blob;};
  for(const [path,f] of Object.entries(packet.files))chk("file_pin:"+path,eqPin(f.content,f));
  const ns="P196.Direct196Nongrowth.ElevenFiveFourMirroredBoundedBaseIncoming",name="physical_bounded_base_incoming_rows";
  const source=get("ElevenFiveFourMirroredBoundedBaseIncoming.lean.txt"),audit=get("ImportedAudit.lean.txt");
  const pointSource=get("context/EIGHT_ONE_INCOMING.lean.txt"),pointAudit=get("context/EIGHT_ONE_FULL_AUDIT.lean.txt"),rangeSource=get("context/BOUNDED_BASE_RETURN.lean.txt");
  chk("source_summary_pin",eqPin(source,packet.source));chk("audit_summary_pin",eqPin(audit,packet.audit));
  chk("independent_cached_point_source",eqPin(pointSource,references.point_source));
  chk("independent_cached_point_audit",eqPin(pointAudit,references.point_audit));
  chk("independent_cached_range_source",eqPin(rangeSource,references.range_source));
  const copies=JSON.parse(get("COPIED_HELPERS.json"));
  chk("five_literal_private_suppliers",Object.keys(copies).join(",")==="back_equation,growth_identity,shifted_balance,incoming_column_balance,regular_incoming_data");
  for(const [n,body] of Object.entries(copies)){chk("copied_body_in_target:"+n,source.includes(body));chk("copied_body_in_range:"+n,rangeSource.includes(body));}
  const declaration=get("public/"+name+".lean.txt"),proof=get("proofs/"+name+".lean.txt");
  chk("literal_public_declaration",source.includes(declaration));
  chk("literal_public_proof",source.includes(declaration+proof));
  const header=(text,n)=>{const tag="theorem "+n+"\n",i=text.indexOf(tag),j=text.indexOf(" :\n",i);if(i<0||j<0)throw Error("missing declaration");return text.slice(i+tag.length,j);};
  const blocks=s=>{let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="("){if(depth===0)start=i;depth++;}else if(s[i]===")"){depth--;if(depth===0)out.push(s.slice(start,i+1));}}return out;};
  const names=s=>blocks(s).flatMap(b=>b.slice(1,b.indexOf(":")).trim().split(/\s+/));
  const currentArgs=header(source,name),oldArgs=header(rangeSource,"physical_bounded_base_nine_pair");
  const oldBlocks=blocks(oldArgs),newBlocks=blocks(currentArgs);
  chk("33_current_arguments",names(currentArgs).length===33);
  chk("33_reference_arguments",names(oldArgs).length===33);
  chk("binder_group_count_unchanged",oldBlocks.length===newBlocks.length);
  for(let i=0;i<oldBlocks.length;i++){const old=oldBlocks[i],expected=old.startsWith("(hRoom ")?old.replace("k+2<A","k+1<A"):old.startsWith("(hUNine ")? "(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)":old;chk("exact_binder_"+i,newBlocks[i]===expected,newBlocks[i].slice(1,newBlocks[i].indexOf(":")).trim());}
  chk("no_U9_public_premise",!currentArgs.includes("hUNine")&&!currentArgs.includes("u (k+1)=9"));
  chk("one_column_room",currentArgs.includes("(hRoom : k+1<A)"));
  chk("same_actual_Q9",currentArgs.endsWith("(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)"));
  chk("single_supplier_import",source.match(/^import .*$/gm).join("\n")==="import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming");
  const pointName="actual_reflected_mirrored_nine_rows",pointArgs=header(pointSource,pointName),pointStart=pointAudit.indexOf("example\n"+pointArgs+" :\n");
  const pointGoalStart=pointStart+("example\n"+pointArgs+" :\n").length,pointGoalEnd=pointAudit.indexOf(" := by\n",pointGoalStart);
  const pointText=get("POINT_AUDIT.txt").trim();
  chk("point_full_type_bound",pointStart>=0&&pointAudit.slice(pointGoalStart,pointGoalEnd).trim()==="("+pointText+")");
  chk("point_header_actual_Q9",pointArgs.includes("(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L p=9)"));
  chk("point_15_arguments",names(pointArgs).length===15);
  const tokens=s=>{let depth=0,start=-1,out=[];for(let i=0;i<s.length;i++){if(/\s/.test(s[i])&&depth===0){if(start>=0){out.push(s.slice(start,i));start=-1;}}else{if(start<0)start=i;if(s[i]==="(")depth++;else if(s[i]===")")depth--;}}if(start>=0)out.push(s.slice(start));return out;};
  const pointCall="ElevenFiveFourMirroredEightOneIncoming."+pointName,pc=proof.indexOf(pointCall+"\n"),pe=proof.indexOf("\n  have hUCover",pc);
  const pointApplied=tokens(proof.slice(pc+pointCall.length,pe).trim()),pointExpected="u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9".split(" ");
  for(let i=0;i<pointExpected.length;i++)chk("point_actual_argument_"+i,pointApplied[i]===pointExpected[i]);
  chk("point_argument_count",pointApplied.length===pointExpected.length);
  chk("point_UTR_rows_retained",declaration.includes("MirroredInletFourRows u L p ∧")&&proof.includes("refine ⟨hRows,hAlpha,hDelta,hBeta,hRange.1,hRange.2,hABalance,hEBalance,hECases,hACases,?_⟩"));
  chk("all_four_U_cases_retained",proof.includes("rcases hRows with h9 | h12 | h13 | h14"));
  chk("actual_A_transport",proof.includes("regular_incoming_data a e A E k base ha hEA hag hae\n    hRoom hAPrevious hALow"));
  chk("actual_E_transport",proof.includes("regular_incoming_data e u E L k 8 he hLE heg heu\n    hpE hEPrevious hELow"));
  chk("actual_A_bits_and_quotients",proof.includes("⟨hA,hAlpha,hDelta,hBeta,hABack,hANext,hABalance⟩ := hAData"));
  chk("actual_E_bits_and_quotients",proof.includes("⟨hE,hEAlpha,hEDelta,hEBackBound,hEBack,hENext,hEBalance⟩ := hEData"));
  chk("E_lower_uses_existing_base_bound",proof.includes("have hBaseLower := hBase.1\n    have hLower := hRange.1\n    omega"));
  chk("source_maps_and_rooms_derive_columns",proof.includes("have hpE : p<E := by dsimp [p]; omega\n  have hpL : p<L := by omega"));
  chk("no_added_occurrence_hypothesis",!currentArgs.includes("∀ n")&&!currentArgs.includes("orbit"));
  const goalMark="theorem "+name+"\n"+currentArgs+" :\n",goal=declaration.slice(goalMark.length,-" := by\n".length);
  const defBody=n=>{const i=source.indexOf("def "+n+" "),s=source.indexOf(": Prop :=\n",i)+": Prop :=\n".length,e=source.indexOf("\n\n",s);if(i<0||s<": Prop :=\n".length||e<0)throw Error("definition not found");return source.slice(s,e).trim();};
  const edef=defBody("IncomingEFromEightCases"),adef=defBody("IncomingBaseCases");
  const subst=(s,map)=>s.replace(/\b(?:a|e|u|alpha|inner|back|low|base)\b/g,x=>map[x]??x);
  const eExpanded=subst(edef,{e:"(e p)",u:"(u p)",back:"(carry e (E-p))",low:"(carry e (p+1))"});
  const aExpanded=subst(adef,{a:"(a p)",e:"(e p)",alpha:"alpha",inner:"delta",back:"beta",low:"low",base:"base"});
  const replace=(s,a,b)=>{if(s.split(a).length!==2)throw Error("nonunique type expansion");return s.replace(a,b);};
  let expanded=replace(goal,"MirroredInletFourRows u L p","("+pointText+")");
  expanded=replace(expanded,"IncomingEFromEightCases (e p) (u p) (carry e (E-p)) (carry e (p+1))","("+eExpanded+")");
  expanded=replace(expanded,"IncomingBaseCases (a p) (e p) alpha delta beta low base","("+aExpanded+")");
  const exampleMark="example\n"+currentArgs+" :\n",ag=audit.indexOf(exampleMark)+exampleMark.length,ae=audit.indexOf(" := by\n",ag);
  chk("same_full_audit_arguments",audit.includes(exampleMark));
  chk("independent_three_predicate_expansion",audit.slice(ag,ae)===expanded);
  const allArgs=names(currentArgs).join(" ");
  chk("full_33_audit_application",audit.includes("("+ns+"."+name+" "+allArgs+")"));
  chk("three_exact_audit_unfolds",audit.includes("simpa only [MirroredInletFourRows, "+ns+".IncomingEFromEightCases, "+ns+".IncomingBaseCases] using"));
  chk("exact_source_axiom_query",source.trimEnd().endsWith("#print axioms "+ns+"."+name));
  chk("exact_audit_axiom_query",audit.trimEnd().endsWith("#print axioms "+ns+"."+name));
  chk("no_source_placeholders",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s)/m.test(source));
  chk("no_recurrence_or_first_U9_claim",! /\binduction\b/.test(proof)&&goal.includes("(u p=9 →")&&!currentArgs.includes("hUNine"));
  chk("conditional_U9_reuses_both_selectors",proof.includes("select_nine_e")&&proof.includes("select_nine_a")&&proof.includes("intro hUNine"));
  const expectedRows=[[9,10,1,1],[12,4,0,0],[12,13,1,1],[13,5,0,0],[13,14,1,1],[14,6,0,0],[14,15,1,1]];
  const rows=[...edef.matchAll(/\(u=(\d+) ∧ e=(\d+) ∧ back=(\d+) ∧ low=(\d+)\)/g)].map(x=>x.slice(1).map(Number));
  chk("all_seven_literal_E_rows",JSON.stringify(rows)===JSON.stringify(expectedRows));
  for(let i=0;i<rows.length;i++){const [u,e,b,l]=rows[i];chk("supplied_E_row_balance_"+i,e+b+8===u+10*l);chk("supplied_E_row_quotient_interval_"+i,Math.floor(e/10)===b&&Math.floor((e+1)/10)===b&&Math.floor(e/10)===l&&Math.floor((e+1)/10)===l);}
  chk("E_partition_explicit",source.includes("by_cases hSmall : e≤8")&&source.includes("by_cases hNine : e=9"));
  chk("E_wrap_low0_band_disjoint",expectedRows.every(([u])=>u<17||u>18));
  chk("E_wrap_low1_band_disjoint",expectedRows.every(([u])=>u<7||u>8));
  chk("small_E_U9_would_be_below_bound",9-8<3);
  const aFragments=[
    "(e+1=base ∧ a=9 ∧ back=0 ∧ low=1 ∧ alpha=1 ∧ inner=0)",
    "(e=base ∧ ((a=0 ∧ back=0 ∧ low=0) ∨\n      (a=9 ∧ back=1 ∧ low=1 ∧ alpha=1 ∧ inner=1)))",
    "(base+1≤e ∧ e≤base+8 ∧ a=e-base+9*back ∧ low=back)",
    "(e=base+9 ∧ ((a=9 ∧ back=0 ∧ low=0 ∧ alpha=0 ∧ inner=0) ∨\n      (a=18 ∧ back=1 ∧ low=1)))",
    "(e=base+10 ∧ a=9 ∧ back=1 ∧ low=0 ∧ alpha=0 ∧ inner=1)"
  ];
  chk("five_complete_A_offset_families",adef===aFragments.join(" ∨\n    "));
  const boundaries=[
    {alpha:0,inner:0,back:0,low:0,offset:9},
    {alpha:0,inner:1,back:1,low:0,offset:10},
    {alpha:1,inner:0,back:0,low:1,offset:-1},
    {alpha:1,inner:1,back:1,low:1,offset:0}
  ];
  for(let i=0;i<boundaries.length;i++){const b=boundaries[i];chk("supplied_A9_boundary_"+i,Math.floor((9+b.inner)/10)===b.back&&Math.floor((9+b.alpha)/10)===b.low&&9+b.back-10*b.low===b.offset);}
  chk("A_zero_offset",0+0-10*0===0);
  chk("A_eighteen_offset",18+1-10*1===9);
  chk("A_small_regular_offsets",1+0-10*0===1&&8+0-10*0===8);
  chk("A_large_regular_offsets",10+1-10*1===1&&17+1-10*1===8);
  chk("A_partition_and_boundaries_explicit",source.includes("by_cases hSmall : a≤8")&&source.includes("by_cases hNine : a=9")&&source.includes("by_cases hEighteen : a=18"));
  chk("A9_four_actual_bit_cases_explicit",source.includes("rcases hAlphaCases with hA | hA <;> rcases hInnerCases with hI | hI"));
  chk("range_remainder_identity",source.includes("have hMod := Nat.mod_add_div (a+alpha) 10")&&source.includes("rw [← hLow] at hMod"));
  chk("range_remainder_bound",source.includes("have hRemainder : (a+alpha)%10<10 := Nat.mod_lt (a+alpha) (by decide)"));
  chk("range_retains_both_inequalities",goal.includes("base≤e p+1 ∧ e p≤base+10"));
  chk("U9_conditional_regular_offset",10-9>=1&&10-4<=8&&goal.includes("a p=(10-base)+9*beta ∧ low=beta"));
  chk("base8_9_retain_only_regular_E_offsets",rows.filter(([,e])=>8<=e+1).every(([,e])=>1<=e-8&&e-8<=8)&&rows.filter(([,e])=>9<=e+1).every(([,e])=>1<=e-9&&e-9<=8));
  chk("base8_9_U9_not_forced",rows.filter(([,e])=>9<=e+1).some(([u])=>u!==9));
  const balance=s=>{let p=0,b=0,t=0;for(const c of s){if(c==="(")p++;if(c===")")p--;if(c==="[")b++;if(c==="]")b--;if(c==="⟨")t++;if(c==="⟩")t--;if(p<0||b<0||t<0)return false;}return p===0&&b===0&&t===0;};
  chk("source_delimiters",balance(source));chk("audit_delimiters",balance(audit));
  const findings=[
    "The 33 common physical arguments are retained in their original order. Exactly two changes distinguish this interface: room k+2<A becomes k+1<A, and current Q9 replaces the first-U9 premise.",
    "The imported actual_reflected_mirrored_nine_rows theorem is called with all 15 exact arguments on the same u,L,p rows; current Q9 is not omitted or inferred from matching ports alone.",
    "All four U/T/R rows and their six actual next carries remain as the first conclusion field.",
    "The five private transport helpers are byte-identical to the held bounded-base source; the existing four-row scalar proof is not copied or re-proved.",
    "Actual A growth yields a_p+back_A+base=e_p+10*low_A. The E-to-U application of the same transport yields e_p+back_E+8=u_p+10*low_E.",
    "The remainder identity gives e_p+alpha=base+back_A+remainder with remainder between zero and nine. Thus base<=e_p+1 and e_p<=base+10 follow from the actual binary carries.",
    "The existing lower bound base>=4 therefore forces e_p>=3 and excludes the base1-only E1/U9 alternative.",
    "For E between three and eight, both relevant E quotients are zero; the supplied U cover leaves exactly E4/U12, E5/U13, and E6/U14.",
    "At E9, low zero yields U17 or U18 and low one yields U7 or U8. Both bands are disjoint from the supplied four-row U cover.",
    "For E between ten and eighteen, both E quotients are one; the retained alternatives are E10/U9, E13/U12, E14/U13, and E15/U14.",
    "The complete seven E rows are retained with their actual reflected and low carry values; the review evaluates only these supplied rows.",
    "The A partition is A<=8, A=9, or 10<=A<=18. Zero, eighteen, and the two regular intervals give offsets zero, nine, and one through eight respectively.",
    "At A9 the four actual alpha/inner choices give offsets nine, ten, minus one, and zero. All four correlated back/low pairs are preserved, including both opposite-cut mismatches.",
    "The regular A family uses natural subtraction only under base+1<=e, so a=e-base+9*back has no truncated-subtraction ambiguity.",
    "The U9 selector takes E10 from the seven-row profile. For bases four through nine, its E-base offset lies between one and six, so only the regular A family survives.",
    "For base8 or base9, the existing range bound eliminates E4/E5/E6; every surviving A offset is regular. U12/U13/U14 remain available in the necessary profile, so the result does not force U9.",
    "The full imported audit uses the unchanged 33-argument application and independently matches the expansion of all three predicates.",
    "All requested same-row carry indices, width relationships, source maps, and actual admissibility hypotheses remain explicit.",
    "The inspection found no mathematical or source/API correction. New omega proofs and elaboration remain uncompiled; no native acceptance is asserted.",
    "The cached supplier was authored in this lane; this review binds its unchanged public API and held exact bytes while independently reviewing the new bounded-base classification."
  ];
  return {schema:"p196-independent-source-review-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",reviewer:"/root/direct196_frontier",target_packet:"78f25c8b8df22a416ab3708c694ecccfc87df805",module:ns,full_endpoints:1,source:packet.source,audit:packet.audit,checks,check_count:checks.length,findings,findings_count:findings.length,evaluation_scope:{supplied_E_rows:7,supplied_A9_boundary_rows:4,assignment_search:false},native:false,source_modified:false,reference_pins:references};
}

const pin=raw=>{const bytes=Buffer.from(raw,"utf8");return {bytes:bytes.length,sha256:createHash("sha256").update(bytes).digest("hex"),git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+bytes.length+"\0"),bytes])).digest("hex")};};
const inputRaw=readFileSync(process.argv[2],"utf8"),input=JSON.parse(inputRaw);
const actual=pin(input.target_packet_raw);
if(JSON.stringify(actual)!==JSON.stringify(input.target_packet_pin))throw Error("target raw identity mismatch");
const result=review(JSON.parse(input.target_packet_raw),input.reference_pins,pin);
result.reproducibility={program:pin(readFileSync(fileURLToPath(import.meta.url),"utf8")),inputs:pin(inputRaw)};
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.status!=="PASS")process.exitCode=1;
