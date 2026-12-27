"use strict";
/* DATA-only author checker. This program never invokes Lean or external tools. */
function build(input) {
  const H = new Function(input.hash_helper + ";return {utf8,sha256,gitBlob};")();
  const P = new Function(input.parser + ";return {decl,compact,prop,project,spine,afterArrows,outer,trimComments};")();
  const pin = s => ({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const results = [];
  function check(id,ok,detail) {
    results.push({id,pass:!!ok,detail:detail === undefined ? null : detail});
    if (!ok) throw Error(id + ": " + JSON.stringify(detail));
  }
  const C=input.construction, S=input.source, A=input.audit;
  const contexts=Object.fromEntries(input.contexts.map(x=>[x.path,x]));
  for(const x of input.contexts)check("context-pin:"+x.path,same(pin(x.text),x.pin),x.pin);
  const f=contexts["contexts/Foundation.lean.txt"].text;
  const po=contexts["contexts/PrefixObstruction.lean.txt"].text;
  const ap=contexts["contexts/ActualPrefix.lean.txt"].text;
  const combined=contexts["contexts/Combined.lean.txt"].text;
  const first=contexts["contexts/First.lean.txt"].text;
  check("source-reconstruction",S===C.prelude+C.helpers+C.type24+C.proof24+C.type6+C.proof6+C.suffix);
  check("source-pin",same(pin(S),input.source_pins.source));
  check("audit-pin",same(pin(A),input.source_pins.audit));
  check("metadata-pin",same(pin(JSON.stringify(input.metadata,null,2)+"\n"),input.source_pins.metadata));
  const old24=P.decl(combined,"theorem actual196_current_six_width_and_older_split");
  const old6=P.decl(combined,"theorem actual196_current_six_older_split");
  const first24=P.decl(first,"theorem actual196_first_older_sixth_refinement");
  const d24=P.decl(S,"theorem actual196_current_six_width_seventeen");
  const d6=P.decl(S,"theorem actual196_current_six_width_seventeen_direct");
  const au24=P.decl(A,"example"),au6=P.decl(A,"example",au24.start+7);
  for(const [label,dec,auditDec,old,count]of[
    ["full24",d24,au24,old24,24],["direct6",d6,au6,old6,6]]) {
    check(label+"-arity",dec.names.length===count,dec.names);
    check(label+"-unchanged-domain",dec.domain===old.domain);
    check(label+"-audit-domain",dec.domain===auditDec.domain);
    check(label+"-audit-result",dec.result===auditDec.result);
    check(label+"-metadata-args",same(dec.names,input.metadata.endpoints[label==="full24"?0:1].arguments));
    check(label+"-metadata-fulltype",dec.header===input.metadata.endpoints[label==="full24"?0:1].full_type);
  }
  check("same-first-supplier-domain",d24.domain===first24.domain);
  check("full24-only-conclusion-guards",P.compact(d24.result)==="r=6→columnSumdL5=14→17≤L");
  check("direct6-unconditional-bound-within-domain",P.compact(d6.result)==="17≤L");
  check("no-extra-age-or-older-family-domain",!/(?:25≤t|t≥25|wordPrefix\(columnSumcC\)|J=12)/.test(P.compact(d24.domain)));
  check("two-public-declarations",(S.match(/^theorem /gm)||[]).length===2);
  check("two-complete-audit-examples",(A.match(/^example/gm)||[]).length===2);
  check("two-source-axiom-queries",(S.match(/^#print axioms /gm)||[]).length===2);
  check("two-audit-axiom-queries",(A.match(/^#print axioms /gm)||[]).length===2);
  check("literal-audit-type24",C.auditType24===C.type24.replace(/^theorem \w+/,"example"));
  check("literal-audit-type6",C.auditType6===C.type6.replace(/^theorem \w+/,"example"));
  const imports=[...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  check("exact-two-imports",same(imports,input.metadata.imports),imports);
  check("audit-import-new-module",A.startsWith("import "+C.module+"\n"));
  for(const [key,value]of Object.entries(input.metadata.retained_public_options)){
    const line="set_option "+key+" "+String(value);
    check("source-option:"+key,S.includes(line));
    check("audit-option:"+key,A.includes(line));
  }
  const code=P.trimComments(S+"\n"+A);
  check("no-holes-or-new-axioms",!/(?:\bsorry\b|\badmit\b|^axiom\b|^unsafe\b|native_decide|#eval)/m.test(code));
  check("no-resource-widening",!/(?:set_option maxHeartbeats (?:0|[5-9]\d{6,})|linter\..*false)/.test(code));
  check("no-function-extensionality",!/(?:funext|fun_ext)/.test(code));
  check("no-broad-normalization",!/(?:simp_all|simp\s*\[|by_contra)/.test(code));
  check("source-only-status",input.metadata.status==="SOURCE_ONLY_UNCOMPILED"&&input.metadata.native===0&&input.metadata.lean_execution===false&&input.metadata.axioms_observed===null);
  check("not-part-of-frozen-native-cohort",input.metadata.frozen_native_cohort.includes("outside"));
  const helperMarker="private theorem canonical_next_columns";
  const hstart=first.indexOf(helperMarker),hend=first.indexOf("\nprivate ",hstart+1);
  const literalHelper=first.slice(hstart,hend).trimEnd()+"\n";
  check("canonical-helper-literal-provenance",C.copiedCanonicalHelper===literalHelper);
  check("canonical-helper-once",S.split(C.copiedCanonicalHelper).length===2);
  const oldDirectPrefix=old6.body.slice(old6.body.indexOf("obtain"),old6.body.indexOf("  have hAll :="));
  check("direct-existing-canonical-prefix-literal",C.directPrefix.trim()===oldDirectPrefix.trim());
  check("five-existing-canonical-constructions",(C.directPrefix.match(/canonical_exists/g)||[]).length===5);
  check("all-six-current-prefix-values",(C.directPrefix.match(/congrArg \(fun w : Word => w\[/g)||[]).length===6);
  const root=P.prop(old24.result),fork=P.project(root,[1,1]);
  const inheritedHistory=P.spine(P.project(fork,[1,1]));
  check("L-equals-C-plus-three",P.compact(inheritedHistory[2].raw)==="L=C+3");
  const selected=P.afterArrows(P.project(root,[2]),["r=6","columnSum d L 5=14"]);
  const selectedFields=P.spine(selected);
  check("existing-L16-lower",P.compact(selectedFields[0].raw)==="16≤L");
  check("retained-first-third-split",P.compact(selectedFields[1].raw)==="wordPrefix(columnSumcC)5=[4,11,15,10,11]∨wordPrefix(columnSumcC)5=[4,14,2,16,8]");
  check("retained-third-L17",P.compact(selectedFields[2].raw)==="wordPrefix(columnSumcC)5=[4,14,2,16,8]→17≤L");
  const jExists=P.project(fork,[2,2]);
  check("same-jJ-existential",jExists.kind==="exists"&&P.compact(jExists.binders)==="(j:Nat→Nat)(J:Nat)");
  check("same-j-canonical",P.compact(jExists.body.left.raw)==="Canonical(orbit196(t-6))jJ");
  const branches=jExists.body.right;
  check("same-first-record",P.compact(branches.left.raw)===P.compact(input.inherited_first_record));
  const firstFields=P.spine(branches.left);
  check("first-record-C-J",P.compact(firstFields[4].raw)==="C=J+1");
  check("first-record-J-growth",P.compact(firstFields[7].raw)==="carry(columnSumjJ)J=1");
  const fr=P.afterArrows(P.project(P.prop(first24.result),[2]),["r=6","columnSum d L 5=14"]);
  check("first-supplier-same-jJ",fr.kind==="forall"&&P.compact(fr.binders)==="(j:Nat→Nat)(J:Nat)");
  const detail=P.afterArrows(fr.body,["Canonical (orbit 196 (t-6)) j J",input.inherited_first_record]);
  const joined=P.project(detail,[2,2,1]),jc=P.project(detail,[2,2,2,2]);
  check("whole-J-core-retained",P.compact(jc.raw)===P.compact(P.prop(input.inherited_J_result).raw));
  check("H5-eleven-joined",P.compact(P.spine(joined.left)[1].raw)==="columnSumcC5=11");
  check("H5-thirteen-joined",P.compact(P.spine(joined.right)[1].raw)==="columnSumcC5=13");
  const three=P.project(jc,[2,2,2,1]);
  const small=P.spine(three.left),wrap=P.spine(three.right.left),large=P.spine(three.right.right);
  for(const [label,node,expected]of[
    ["small-H5",small[1],"(columnSum c C) 5=(columnSum j J) 5+9"],
    ["small-low",small[2],"carry (columnSum j J) 6=0"],
    ["wrap-H5",wrap[2],"(columnSum c C) 5=9"],
    ["large-H5",large[3],"(columnSum c C) 5=(columnSum j J) 5"],
    ["large-low",large[4],"carry (columnSum j J) 6=1"]])
    check("projected-"+label,P.compact(node.raw)===P.compact(expected));
  const requiredSpans=[
    "have hFork := hCombined.1.1",
    "obtain ⟨j, J, hj, hBranches⟩ := hFork.2.2",
    "hFirstAll.2 hrSix hD5 j J hj hFirst",
    "rw [hC13, hJ12] at hJCore",
    "rw [hC13] at hc13 hPrefix13",
    "rw [hL16] at hd16 hCurrentFive",
    "rw [hJ12] at hj12 hJG12",
    "have hJ12 : J = 12 := by omega",
    "have ht25 : 25 ≤ t := by omega",
    "twelve_growth_center j hJG12",
    "rfl h5"
  ];
  for(const span of requiredSpans)check("source-span:"+span,S.includes(span));
  for(const [name,count,body]of[
    ["step_eq_word_value",6,f],["folded_emission_overflow",5,f],
    ["columnSum_symmetric",4,f],["numeric196_width_bounds",1,f],
    ["orbit_add",3,f],["orbit_from_step",2,f],["canonical_exists",2,f],
    ["orbit_positive",3,f],["canonical_columns_agree",7,po]]){
    const api=P.decl(body,"theorem "+name);
    check("accepted-api-arity:"+name,api.names.length===count,{arguments:api.names,header:api.header});
  }
  const emission=P.decl(f,"theorem folded_emission_overflow");
  check("growth-center-L-minus-i",P.compact(emission.result)==="nextColumnsqLi=(qi+carryqi)%10+extendedqL(L-i)");
  const stepWord=P.decl(f,"theorem step_eq_word_value");
  check("word-value-is-first-step",P.compact(stepWord.result)==="Lychrel196.stepn=valueqL");
  const orbitShift=P.decl(f,"theorem orbit_from_step");
  check("orbit-shift-orientation",P.compact(orbitShift.result)==="orbit(stepn)k=orbitn(k+1)");
  check("wordPrefix-definition-retained",ap.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
  const mirrorIndices=[...Array(13)].map((_,i)=>12-i);
  for(let i=0;i<13;i++)check("fixed-reflection-index:"+i,mirrorIndices[i]>=0&&mirrorIndices[i]<13&&mirrorIndices[mirrorIndices[i]]===i);
  check("twelve-center-reflection",12-1-6===5&&12-6===6);
  const centerCases=[
    {H5:11,J5:2,low:0,H6:4,branch:"small"},
    {H5:11,J5:11,low:1,H6:4,branch:"large"},
    {H5:13,J5:4,low:0,H6:8,branch:"small"},
    {H5:13,J5:13,low:1,H6:8,branch:"large"}
  ];
  for(const c of centerCases){
    check("center-row:"+c.H5+":"+c.J5,c.H6===2*((c.J5+c.low)%10));
    check("producer-row:"+c.H5+":"+c.J5,c.branch==="small"?c.H5===c.J5+9&&c.low===0:c.H5===c.J5&&c.low===1);
  }
  check("wrap-nine-incompatible",![11,13].includes(9));
  check("width-C13-J12-arithmetic",16===13+3&&13===12+1&&16===12+4);
  check("minimum-age-from-width",2*16-7===25&&25>=6);
  const foldedTokens=S.match(/private def foldedWord[\s\S]*?\(\[([^\]]+)\] : List Nat\)/)[1].split(",").map(x=>x.trim());
  const toValue=a=>a.reduce((n,d,i)=>n+BigInt(d)*10n**BigInt(i),0n);
  const decimalReverse=n=>BigInt(n.toString().split("").reverse().join(""));
  function arithmeticStep(n){
    let q=n,d=[];while(q>0n){d.push(q%10n);q/=10n;}
    let digits=[],carry=0n;
    for(let i=0;i<d.length;i++){const z=d[i]+d[d.length-1-i]+carry;digits.push(z%10n);carry=z/10n;}
    if(carry)digits.push(carry);
    return digits.reduce((v,x,i)=>v+x*10n**BigInt(i),0n);
  }
  const numeric=[];
  for(const row of input.fixed_rows){
    const fifth=row.name==="eleven"?11:13,center=row.name==="eleven"?4:8;
    const sourceWord=foldedTokens.map(x=>x==="fifth"?fifth:x==="center"?center:Number(x));
    check("fixed-folded-source:"+row.name,same(sourceWord,row.folded));
    check("folded-length:"+row.name,row.folded.length===13);
    check("folded-prefix:"+row.name,same(row.folded.slice(0,5),[4,11,15,10,11]));
    check("folded-symmetry:"+row.name,row.folded.every((x,i)=>x===row.folded[12-i]));
    check("folded-bounds:"+row.name,row.folded.every(x=>0<=x&&x<=18));
    check("folded-center:"+row.name,row.folded[5]===fifth&&row.folded[6]===center);
    const firstValue=toValue(row.folded);
    check("first-step-word-value:"+row.name,firstValue.toString()===row.start);
    let n=firstValue;const steps=[];
    for(let i=0;i<4;i++){
      const ordinary=n+decimalReverse(n),manual=arithmeticStep(n);
      check("reverse-add-two-routes:"+row.name+":"+i,ordinary===manual);
      check("saved-four-step:"+row.name+":"+i,ordinary.toString()===row.steps[i]);
      steps.push(ordinary.toString());n=ordinary;
    }
    const digitName=row.name==="eleven"?"finalElevenDigits":"finalThirteenDigits";
    const digitMatch=S.match(new RegExp("private def "+digitName+"[\\s\\S]*?\\(\\[([^\\]]+)\\] : List Nat\\)"));
    check("final-digits-definition:"+row.name,!!digitMatch);
    const digits=digitMatch[1].split(",").map(Number);
    check("literal-final-digits:"+row.name,same(digits,row.digits));
    check("canonical-width:"+row.name,digits.length===16&&n.toString().length===16);
    for(let i=0;i<16;i++)check("bounded-canonical-digit:"+row.name+":"+i,Number.isInteger(digits[i])&&digits[i]>=0&&digits[i]<=9);
    check("canonical-leading:"+row.name,digits[15]>0);
    check("canonical-value:"+row.name,toValue(digits)===n);
    const currentSix=[...Array(6)].map((_,i)=>digits[i]+digits[15-i]);
    check("same-first-five:"+row.name,same(currentSix.slice(0,5),[1,7,15,11,6]));
    check("current-fifth:"+row.name,currentSix[5]===row.D5);
    check("current-fifth-not-fourteen:"+row.name,row.D5!==14);
    check("numeric-call-bound:"+row.name,S.includes(digitName+" "+row.start+" "+row.steps[3]+" "+row.D5));
    numeric.push({case:row.name,folded_word:row.folded,first_ordinary_step_value:firstValue.toString(),four_further_steps:steps,final_digits:digits,final_current_six:currentSix,forbidden_current_six:[1,7,15,11,6,14],matches_required_six:false});
  }
  check("numeric-two-cases-only",numeric.length===2);
  check("indexed-representation-only",S.includes("∀ i, i < 13 → columnSum c 13 i = foldedWord fifth center i"));
  check("finite-canonical-digit-proofs",(S.match(/∀ i : Fin 16,/g)||[]).length===2);
  check("prefix-clock-proved-internally",S.includes("folded_emission_overflow (columnSum j 12) 12 6 (by decide) hGrow"));
  check("five-step-time-transport",S.includes("(orbit_from_step (orbit 196 (t-5)) 4).symm")&&S.includes("orbit_add 196 (t-5) 5"));
  const peerC=JSON.parse(contexts["contexts/CombinedPeer.json"].text);
  const peerF=JSON.parse(contexts["contexts/FirstPeer.json"].text);
  check("combined-peer-238",Array.isArray(peerC.checks)&&peerC.checks.length===238&&peerC.passed===238&&peerC.failed===0);
  check("first-peer-253",peerF.checks===253&&peerF.passed===253&&peerF.failed===0);
  const findings=[
    "The full24 caller domain is byte-identical to the reviewed combined supplier; r=6 and current D5=14 remain conclusion-side guards.",
    "The direct6 caller constructs the same five canonical predecessors internally from positive orbit values; it adds no age, older-family, palindrome or chosen-history premise.",
    "The combined source supplies L>=16 and first/third alternatives; its whole third implication handles that branch without a new third-family argument.",
    "Under L=16, the retained L=C+3 and first C=J+1 facts fix C=13 and J=12.",
    "The same actual j/J witness from OlderForks is passed to the existing first-sixth supplier; no replacement witness or new scalar census is used.",
    "The complete first result retains H5=11 or13 and the small/wrap/large J5 carry alternatives. The wrap H5=9 contradicts both retained values.",
    "The actual growing J12 center uses reflection J6=J5 and reflected output index12-6=6. It gives H6=2*((J5+carryJ6)%10), with both terms at the same actual column.",
    "The four retained producer possibilities collapse to exactly two H5/H6 pairs:11/4 and13/8. This is a finite consequence of an existing complete table, not a new arbitrary-width classification.",
    "The full H13 folded word is reconstructed at each of thirteen explicit bounded indices using symmetry; no equality of infinite function tails is asserted.",
    "step_eq_word_value identifies the first ordinary next integer with the folded-word value. It does not identify that value with the original H integer.",
    "Both fixed words were checked with independent decimal-string reversal and positional digit/carry addition for exactly four further numeric steps.",
    "The resulting current first-six columns are[1,7,15,11,6,5] and[1,7,15,11,6,13], each contradicting only the required final14.",
    "Final canonical decimal witnesses have sixteen bounded digits, a nonzero lead and exact numeric value. The Lean source uses bounded Fin16 decide for the digit inequalities.",
    "The accepted numeric width upper bound yields t>=25 internally. This discharges both the t-6 successor identity and the exact five-step t-5 to t alignment.",
    "canonical_columns_agree transfers the computed fifth column to the same actual current d; it does not substitute a different orbit or current witness.",
    "Both public examples retain complete literal types. There are no new public definitions or hidden record predicates requiring audit expansion.",
    "The canonical_next_columns private helper is copied literally from the reviewed first actual source and its source-only provenance is retained.",
    "The two new direct imports remain source-only suppliers. This DATA program does not confer Lean acceptance on them or the new module.",
    "The short proof does not execute or rely on the separate228 whole-word enumeration, the earlier rank2 graph, or an actual occurrence of either hypothetical word.",
    "No native compiler, replay, axiom audit, provider original, host process, ref mutation or existing frozen-cohort change is performed by this checker."
  ];
  const report={
    schema:"p196-current-six-width-seventeen-author-report.v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY",
    source:pin(S),audit:pin(A),module:C.module,full_endpoint_count:2,public_argument_counts:[24,6],
    full_endpoints:input.metadata.endpoints,
    context_pins:input.contexts.map(x=>({path:x.path,status:x.status,pin:x.pin})),
    checks:results.length,passed:results.filter(x=>x.pass).length,failed:results.filter(x=>!x.pass).length,results,
    findings_count:findings.length,findings,center_cases:centerCases,numeric,
    executions:{cloud_javascript:true,host:false,lean_compile:false,checker_replay:false,native_axiom_audit:false},
    conclusion:"Two complete width-seventeen source endpoints and literal full2 audit are frozen for independent review and future native verification; no new theorem acceptance is claimed."
  };
  return {
    "ActualElevenCurrentSixWidthSeventeen.lean.txt":S,
    "ImportedAudit.lean.txt":A,
    "ENDPOINTS.json":JSON.stringify(input.metadata,null,2)+"\n",
    "AUTHOR_REPORT.json":JSON.stringify(report,null,2)+"\n",
    "NUMERIC_DATA.json":JSON.stringify({schema:"p196-two-folded-width-sixteen-words.v1",center_cases:centerCases,rows:numeric,search_performed:false,total_future_steps_from_H:5,scope:"Fixed necessary-word consequences only; no actual occurrence or model search."},null,2)+"\n"
  };
}
if(typeof module!=="undefined")module.exports={build};
