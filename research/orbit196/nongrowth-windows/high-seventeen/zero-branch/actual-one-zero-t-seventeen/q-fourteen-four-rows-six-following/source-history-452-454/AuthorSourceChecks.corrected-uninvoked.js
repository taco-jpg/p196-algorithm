function checkActualQ14FourRowsSix433(I,U) {
const checks=[], req=(name,ok,evidence)=>{checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});};
const norm=s=>s.replace(/\s+/g," ").trim(), compact=s=>s.replace(/\s+/g,"");
const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
const eqrec=(a,b)=>a&&b&&["bytes","computed_git_blob","sha256"].every(k=>a[k]===b[k]);
const finish=(status,error)=>({schema:"p196-currentgaps-actual13-q14-four-row-six-source-checks-v1",status,
 source:I.selected.source,audit:I.selected.audit,checks,check_count:checks.length,
 passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),error:error||null,
 scope:"New additive actual13 source comparison only; no Lean/native evaluation.",
 operations:{native:0,ancestor_gate_replays:0,actual_readers:0,decoders:0,finite_search:0,fixtures:0,provider_originals:0,ref_mutations:0}});
try {
req("source-only",I.status==="SOURCE_ONLY_UNCOMPILED");
req("pool-count",Object.keys(I.pool).length===I.whole_body_count);
for(const [sha,x] of Object.entries(I.pool)){
 const a=id(x.body);
 req("body-git:"+sha,a.computed_git_blob===sha&&a.computed_git_blob===x.record.computed_git_blob);
 req("body-bytes:"+sha,a.bytes===x.record.bytes);
 req("body-sha256:"+sha,a.sha256===x.record.sha256);
 if(x.upstream_record)req("additive-upstream-record:"+sha,eqrec(a,x.upstream_record));
}
for(const [r,sha] of Object.entries(I.roles))req("complete-role:"+r,!!I.pool[sha]);
const body=r=>I.pool[I.roles[r]].body;
const P=Function(body("declaration_parser")+";return declaration;")();
const R=Function(body("raw_parser")+";return parseDH16Declaration;")();
const L=Function(body("lexical")+";return q14ThreeLexical437;")()();
const map=JSON.parse(body("operand_map")),s=body("source"),a=body("audit");
const d=P(s,I.endpoint),parent=P(body("parent_source"),map.parent.endpoint);
const rawR=R(body("raw_r_source"),map.raw_calls[0].endpoint),rawS=R(body("raw_six_source"),map.raw_calls[1].endpoint);
const sliceBlock=(src,name)=>{
 const m=new RegExp("private (?:theorem|def) "+name+"\\b").exec(src);
 if(!m)throw Error("missing private block "+name);
 const t=src.slice(m.index),r=/\n(?:private (?:theorem|def)|theorem |\/--)/g;r.lastIndex=1;
 const e=r.exec(t);return t.slice(0,e?e.index:t.length).trimEnd()+"\n";
};
req("selected-source-record",eqrec(id(s),I.selected.source));
req("selected-audit-record",eqrec(id(a),I.selected.audit));
req("literal-original-header",d.header===parent.header&&d.header===I.expected_header);
req("seven-named-parameters",JSON.stringify(d.args)===JSON.stringify(["t","W","f","ht","hf","hRoom","hPrefix"]));
req("literal-full-result",d.result===I.expected_result.trim());
req("original13-prefix",d.result.startsWith(I.expected_original13_prefix)&&parent.result.startsWith(I.expected_original13_prefix));
const suffix=d.result.slice(I.expected_original13_prefix.length).trim();
const oldSuffix=parent.result.slice(I.expected_original13_prefix.length).trim(), resultParts=L.split(suffix,"∧");
req("new-result-two-conjuncts",resultParts.length===2);
req("whole-parent-first-conjunct",norm(L.strip(resultParts[0]))===norm(L.strip(oldSuffix))&&norm(L.strip(oldSuffix))===norm(L.strip(I.expected_parent_payload)));
req("three-selected-imports",JSON.stringify(s.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import "+map.parent.module,...map.raw_calls.map(x=>"import "+x.module)]));
req("one-public-endpoint",(s.match(/^theorem /gm)||[]).length===1);
req("nine-private-helpers",(s.match(/^private theorem /gm)||[]).length===9);
req("eight-copy-records",I.expected_copies.length===8&&map.copied_helpers.length===8);
for(const x of I.expected_copies){
 req("copy-new:"+x.name,sliceBlock(s,x.name)===x.body);
 req("copy-donor:"+x.name,sliceBlock(body("parent_source"),x.name)===x.body);
}
req("new-mirror-helper-literal",sliceBlock(s,"scalar_actual_guard_twenty_two")===I.expected_helper);
const mirror=P(s,"scalar_actual_guard_twenty_two");
req("one-Nat-mirror-helper",mirror.header==="(W : Nat) (hRoom : 18<W)");
req("mirror-helper-conclusion",compact(mirror.result)==="22<W+4∧W+4-1-22=W+4-23");
req("mirror-helper-omega",sliceBlock(s,"scalar_actual_guard_twenty_two").split(":= by")[1].trim()==="omega");
const frameStart=d.proof.indexOf("intro hPal"),frameEnd=d.proof.indexOf("  have hWholeActual :=");
req("frame-start-found",frameStart===0&&frameEnd>0);
req("literal-actual-frame",d.proof.slice(frameStart,frameEnd).trim()===I.expected_frame.trim());
req("frame-in-parent",parent.proof.includes(I.expected_frame.trim()));
req("frame-map-record",eqrec(id(map.copied_frame.body),map.copied_frame.record)&&map.copied_frame.body===I.expected_frame);
req("public-no-omega",!/\bomega\b/.test(d.proof));
req("public-no-unfold",!/\bunfold\b/.test(d.proof));
const fullParent=L.call(d.proof,map.parent.module+"."+map.parent.endpoint,"\n  refine ⟨hWholeActual");
req("parent-call-full15",JSON.stringify(fullParent)===JSON.stringify(map.parent.full15_arguments));
req("raw-headers-equal",rawR.header===rawS.header);
req("raw-R63",rawR.args.length===63);req("raw-S63",rawS.args.length===63);
req("expected-63-operands",I.expected_raw_arguments.length===63);
const ends=["\n  have hSix :=","\n  intro hDT hRT hQX"];
for(let k=0;k<2;k++){
 const m=map.raw_calls[k],raw=k?rawS:rawR,terms=L.call(d.proof,m.module+"."+m.endpoint,ends[k]);
 req("raw-call-count:"+k,terms.length===63);req("map-arity:"+k,m.arity===63&&m.operands.length===63);
 for(let j=0;j<63;j++){
  req("raw-name:"+k+":"+j,raw.args[j]===I.expected_raw_arguments[j].name);
  req("raw-operand:"+k+":"+j,norm(terms[j])===norm(I.expected_raw_arguments[j].term));
  req("raw-map:"+k+":"+j,JSON.stringify(m.operands[j])===JSON.stringify(I.expected_raw_arguments[j]));
 }
}
const inst=x=>x.replace(/\(i\+(\d+)\)/g,(_,n)=>String(10+Number(n)))
 .replace(/\bi\+(\d+)\b/g,(_,n)=>String(10+Number(n)))
 .replace(/\(L\+3\)/g,"N").replace(/\(L\+4\)/g,"(N+1)")
 .replace(/\bL\+3\b/g,"N").replace(/\bL\+4\b/g,"N+1")
 .replace(/\bL\b/g,"W").replace(/\bi\b/g,"10").replace(/\bf\b/g,"ff");
const rawRParts=L.split(rawR.result,"∧"),rawSParts=L.split(rawS.result,"∧");
req("raw-parent-and-return-R",rawRParts.length===2);req("raw-parent-and-return-S",rawSParts.length===2);
const rArrows=L.split(rawRParts[1],"→"),sArrows=L.split(rawSParts[1],"→");
req("raw-six-returned-R",rArrows.length===7);req("raw-seven-returned-S",sArrows.length===8);
req("literal-instantiated-four-row-result",compact(inst(L.strip(rArrows.at(-1))))===compact(L.strip(I.expected_r_profile)));
req("literal-instantiated-S6-result",compact(inst(L.strip(sArrows.at(-1))))===compact(L.strip(I.expected_six_profile)));
const newArrows=L.split(resultParts[1],"→");
req("five-new-branch-inlets",newArrows.length===6);
for(let j=0;j<5;j++)req("actual-branch-inlet:"+j,compact(L.strip(newArrows[j]))===compact(map.branch_conditions[j].type));
const branchPair=L.split(newArrows.at(-1),"∧");
req("four-row-plus-S6-consequence",branchPair.length===2);
req("whole-R-result-in-new-conclusion",compact(L.strip(branchPair[0]))===compact(L.strip(I.expected_r_profile)));
const s6Arrows=L.split(branchPair[1],"→");
req("S21-six-returned",s6Arrows.length===2&&compact(L.strip(s6Arrows[0]))==="s21=6");
const s6Groups=L.split(s6Arrows[1],"∧");
req("S6-guard-raw-selected",s6Groups.length===3);
req("new-guard22-result",compact(L.strip(s6Groups[0]))===compact(L.strip(map.guard22.body)));
req("whole-S6-result-retained",compact(L.strip(s6Groups[1]))===compact(L.strip(I.expected_six_profile)));
req("selected-SV-phase",compact(L.strip(s6Groups[2]))===compact(L.strip(I.expected_selected_phase)));
const sg=L.split(I.expected_six_profile,"∧");
req("fourteen-raw-output-groups",sg.length===14);req("nonstrict-M-room",compact(sg[0])==="22≤W");
req("predecessor-A21-eleven",compact(sg[1]).includes("a21=11"));
req("fixed-M-seven-values",compact(L.strip(sg[2]))==="d22=11∧u22=2∧r22=4∧q22=9∧s22=9∧e22=1∧a22=9");
req("remaining-E-reflected-bit",compact(sg[7]).includes("backCarrye(W+2)23≤1"));
req("raw-both-SV-alternatives",L.split(sg[10],"∨").length===2);
req("raw-seven-balances",L.split(sg[13],"∧").length===7);
const proofTokens=[
 "have hD1Actual := hWholeActual.1",
 "have hSecond := hD1Actual.1.1.2 hSHOne hSKZero hDT hRT hQX",
 "have hThird := hD1Actual.1.2 hSHOne hSKZero hDT hRT hQX",
 "have hRoom20 : 20<W := hSecond.2.1",
 "scalar_actual_guard_twenty_one W hRoom20","scalar_actual_guard_seventeen W hRoom18",
 "scalar_actual_guard_twenty_two W hRoom18","have hGuardM := hGuards 22 hGuardRoom22",
 "rw [hMirror22] at hGuardM",
 "hRNotNine.2 hDT hRT hGuardT hQX hGuardZ hGuardK",
 "hSix.2 hDT hRT hGuardT hQX hGuardZ hGuardK hKSix",
 "have hRetained := hSixProfile","hGuardVIff.mp hGuardM","hGuardIff.mp hGuardM",
 "Nat.noConfusion (hZero.2.1.symm.trans hSNext)",
 "⟨hVNine22,hOne.1,hOne.2.1,hOne.2.2.2.1, hOne.2.2.2.2.1,hOne.2.2.2.2.2⟩",
 "exact ⟨hGuardM,hRetained,hSelected⟩"];
for(let j=0;j<proofTokens.length;j++)req("literal-proof-join:"+j,compact(d.proof).includes(compact(proofTokens[j])));
req("no-strict22-room",!/\b22\s*<\s*W\b/.test(d.proof)&&!/\b22\s*<\s*W\b/.test(s6Arrows[1]));
req("no-new-guard23",!/\bhGuard(?:23|NextM)\b/.test(d.proof));
const actualGuard=R(body("actual_guard_source"),"actual_seven_step_guards_public");
req("same-all-column-export-domain",compact(actualGuard.result).includes("∀i,i<W+4→"));
req("same-all-column-export-mirror",compact(actualGuard.result).includes("W+4-1-i"));
req("same-palindrome-export-premise",compact(actualGuard.header).includes("hPal:Palindrome(orbit196(t+7))"));
const examples=[...a.matchAll(/^example\b/gm)].map(m=>m.index);
req("nine-full-audits",examples.length===9&&I.expected_audits.length===9);
req("audit-arities-13-through21",JSON.stringify(I.audit_arities)===JSON.stringify([13,14,15,16,17,18,19,20,21]));
for(let j=0;j<examples.length;j++){
 const end=j+1<examples.length?a.lastIndexOf("/--",examples[j+1]):a.indexOf("#print",examples[j]);
 const chunk=a.slice(examples[j],end).trim(),name="audit_"+j;
 const ad=P("theorem "+name+chunk.slice("example".length),name),expected=I.expected_audits[j];
 req("audit-header:"+expected.arity,ad.header===d.header);
 req("audit-complete-type:"+expected.arity,ad.result===expected.result.trim());
 req("audit-proof:"+expected.arity,ad.proof===expected.proof.trim());
 req("audit-original-intros:"+expected.arity,ad.proof.startsWith("intro hPal hF7 hF8 hF9 hF10 hF11"));
 req("audit-qualified-call:"+expected.arity,ad.proof.includes(I.module+"."+I.endpoint));
}
req("source-axiom-query",s.includes("#print axioms "+I.endpoint));
req("audit-axiom-query",a.includes("#print axioms "+I.module+"."+I.endpoint));
const stripComments=x=>{let out="",n=0;for(let j=0;j<x.length;j++){
 if(n){if(x.slice(j,j+2)==="/-"){n++;j++;}else if(x.slice(j,j+2)==="-/"){n--;j++;}continue;}
 if(x.slice(j,j+2)==="/-"){n++;j++;continue;}
 if(x.slice(j,j+2)==="--"){while(j<x.length&&x[j]!=="\n")j++;out+="\n";continue;}out+=x[j];
}return out;};
req("no-placeholder-or-unsafe-Lean",!/\b(sorry|admit|axiom|unsafe)\b/.test(stripComments(s)+"\n"+stripComments(a)));
req("source-async-false",s.includes("set_option Elab.async false"));
req("source-autoImplicit-false",s.includes("set_option autoImplicit false"));
req("audit-async-false",a.includes("set_option Elab.async false"));
req("audit-autoImplicit-false",a.includes("set_option autoImplicit false"));
function checkInverse(role,creation){
 const inv=JSON.parse(body(role)),bp=Object.fromEntries(inv.pool.map(x=>[x.record.computed_git_blob,x]));
 req(role+":two-pairs",inv.pairs.length===2&&inv.counts.pairs===2);
 req(role+":counts",inv.counts.stages===2&&inv.counts.positions===2);
 for(const x of inv.pool)req(role+":pool:"+x.record.computed_git_blob,eqrec(id(x.body),x.record));
 for(const pair of inv.pairs){
  let f=bp[pair.before].body;
  req(role+":"+pair.id+":before-body",pair.before===id(f).computed_git_blob);
  for(const st of pair.stages){
   req(role+":"+pair.id+":stage-before",id(f).computed_git_blob===st.before);
   for(const z of st.spans){
    req(role+":"+pair.id+":remove-match",f.slice(z.position,z.position+z.remove.length)===z.remove);
    f=f.slice(0,z.position)+z.insert+f.slice(z.position+z.remove.length);
   }
   req(role+":"+pair.id+":stage-after",id(f).computed_git_blob===st.after);
  }
  req(role+":"+pair.id+":forward",f===bp[pair.after].body);
  let r=f;
  for(const st of [...pair.stages].reverse())for(const z of [...st.spans].reverse()){
   req(role+":"+pair.id+":insert-match",r.slice(z.position,z.position+z.insert.length)===z.insert);
   r=r.slice(0,z.position)+z.remove+r.slice(z.position+z.insert.length);
  }
  req(role+":"+pair.id+":reverse",r===bp[pair.before].body);
  req(role+":"+pair.id+":selected",bp[pair.after].body===body(pair.id));
  if(creation)req(role+":"+pair.id+":restore-absence",pair.before_exists===false&&pair.after_exists===true&&pair.inverse.restore_absence===true&&r==="");
  else req(role+":"+pair.id+":whole-donor",r===body(pair.id==="source"?"parent_source":"parent_audit"));
 }
}
checkInverse("creation_inverse",true);checkInverse("donor_inverse",false);
const first=JSON.parse(body("first_complete"));
req("first-complete-selected-source",JSON.stringify(first).includes(I.selected.source.computed_git_blob));
req("first-complete-selected-audit",JSON.stringify(first).includes(I.selected.audit.computed_git_blob));
const history=JSON.parse(body("source_history"));
req("source-history-no-selected-edits",history.selected_source_corrections===0&&history.selected_audit_corrections===0);
req("preparation-record-shape-error-retained",history.preparation.some(x=>x.kind==="PREPARATION_IDENTITY_RECORD_SHAPE_ERROR"));
req("preparation-error-no-source-comparison",history.source_comparisons_at_history_freeze===0);
req("six-author-first-and-focused-retained",body("raw_six_comparison_history").includes("407")&&body("raw_six_comparison_history").includes("e66ea94480f7ebfe79f9f6fd50746ea04abdf5ae"));
req("manual-topic-count",I.manual_topics.length===16);
for(const x of I.manual_topics)req("manual-topic:"+x.topic,typeof x.assessment==="string"&&x.assessment.trim().length>0&&x.native_executed===false);
req("source-only-null-native",I.native_result===null&&I.object===null&&I.observed_axioms===null);
req("operations-zero",Object.values(I.operations).every(x=>x===0));
return finish(checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY");
} catch(e) {return finish("ERROR_SOURCE_COMPARISON",String(e&&e.stack||e));}
}
