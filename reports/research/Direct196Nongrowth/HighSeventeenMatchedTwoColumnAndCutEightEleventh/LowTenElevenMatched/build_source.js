function build(I){
const H=new Function(I.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return {decl};")(),pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const before="/-! SOURCE_ONLY_UNCOMPILED. Incomplete author packaging checkpoint; actual adjacent carries, no DATA premise. -/";
const after="/-! SOURCE_ONLY_UNCOMPILED. Full28 actual adjacent carry theorem for the lower10/11 matched exit. Both wrap boundaries are retained; five reviewed private helpers are literal copies. No future guard, DATA premise, tail or actual witness is added. -/";
if(I.draft.raw.split(before).length!==2)throw Error("draft comment");
const source=I.draft.raw.replace(before,after),d=P.decl(source,"theorem "+I.endpoint);
if(d.names.length!==28||d.domain!==I.domain.trim()||d.result!==I.result.trim()||d.body!==I.proof.trim())throw Error("full28 binding");
const settings="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization";
const audit="import "+I.module+"\n\n"+settings+"\nnamespace "+I.module+"Audit\n\nexample :\n    ∀ "+I.domain+",\n    "+I.result+" := by\n  intro "+d.names.join(" ")+"\n  exact "+I.module+"."+I.endpoint+" "+d.names.join(" ")+"\n\n#print axioms "+I.module+"."+I.endpoint+"\nend "+I.module+"Audit\n";
const ad=P.decl(audit,"example");
const metadata={schema:"p196-ten-eleven-low-matched-endpoints-v1",status:I.status,module:I.module,source:pin(source),audit:pin(audit),endpoints:[{name:I.endpoint,fully_qualified_name:I.module+"."+I.endpoint,arity:28,arguments:d.names,complete_type:"∀ "+d.domain+", "+d.result,expanded_audit_type:ad.result}],imports:["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.OlderHighAdjacentBounds"],helper_origin:I.sources.donor.pin,helper_names:I.helper_names,helper_authority:I.helper_authority,proof_fragments:Object.fromEntries(Object.entries(I.proof_fragments).map(([k,v])=>[k,pin(v)])),data_pins:Object.fromEntries(Object.entries(I.data).map(([k,v])=>[k,v.pin])),native:0};
const note=[
"Full1 / 28 explicit inputs; source-only, uncompiled.",
"Actual M growth followed by four nongrowing maps preserves all widths and actual low/back carries.",
"Column8 gives4<=K8<=7; matched growth gives M8=K8-3+9backM8 and lowM9=backM8. The existing growing cap gives K9<=14; the actual next balance gives K8<=K9+4.",
"F7=10 leaves the exact K8=4 small row/F8=1/F9<=3, or K8=5 with6<=F8<=17.",
"F7=11 leaves K8=6 with2<=F8<=13, or K/J/C/B/F8=7/14/9/18/18, K/J/C/B9=4/9/9/18,F9=17or18,M8=4or13,M9=0or9.",
"Both reflected K/J9=1 force K9=J9=9,C9=0,B9<=1 and exactly three retained eighth profiles. No such bit is assumed globally.",
"The earlier tentative exclusion of F7=11/F8=18 was false. Its20 local counterexamples and complete original code/input/report remain retained; no theorem used that false conjecture.",
"The prior new local DATA checked304 eighth states and4948 adjacent states. The formal proof does not invoke the table. All six existing future Q7/S7 pairs remain in the separate necessary-set intersection.",
"The author source review reads saved witness records only; no old projection producer or prior census is rerun.",
"Five private helpers are literal reviewed source copies; the public growing-next bound is reused. No source-only dependency is promoted to native acceptance.",
"Draft3df7 and current source differ only in the packaging comment; types/proof/audit intent are unchanged.",
"No actual196 occurrence, whole-branch contradiction, selected-index transport or actual24 attachment is asserted.",
].join("\n")+"\n";
return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",note}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}
return build;