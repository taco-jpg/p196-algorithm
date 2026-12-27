
function review(input){
 const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const P=new Function(input.parser+";return{compact,decl,prop,project,spine,afterArrows,outer};")();
 const paths=new Function(input.prefix_program+";return prefixPaths;")(),cp=P.compact;
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ev=x=>typeof x==="string"&&x.length>650?{text_pin:pin(x)}:Array.isArray(x)?x.map(ev):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,ev(v)])):x;
 const ok=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence:ev(evidence)})});
 const same=(name,a,b)=>ok(name,cp(a)===cp(b),{actual:pin(a),expected:pin(b)});
 const equal=(name,a,b)=>ok(name,eq(a,b),{actual:a,expected:b});
 for(const c of input.contexts)equal("retained context "+c.path,pin(c.text),c.pin);
 const ctx=Object.fromEntries(input.contexts.map(c=>[c.path,c.text]));
 const foundation=ctx["P196/Foundations/LychrelDigitSums.lean"],inv=ctx["P196/Agent104P620Witness/PrefixInverse.lean"],actPrefix=ctx["P196/Agent104P620Witness/ActualPrefix.lean"],branches=ctx["P196/Direct196Nongrowth/ElevenOlderIncomingBranches.lean"];
 equal("whole original d49 peer review",pin(input.parent.review_raw),input.parent.review_pin);
 const pr=JSON.parse(input.parent.review_raw);
 equal("parent independent checks",pr.checks_passed,88);equal("parent independent findings",pr.findings_count,9);
 ok("parent source-only status",input.parent.native_status.includes("NATIVE_PENDING"));
 const g=input.generic,a=input.actual,pg=input.parent.generic,pa=input.parent.actual;
 const gd=P.decl(g.source,"theorem first_older_rank_two_constraints"),ga=P.decl(g.audit,"example"),ad=P.decl(a.source,"theorem "+a.name),aa=P.decl(a.audit,"example"),pd=P.decl(pa.source,"theorem "+pa.name),pad=P.decl(pa.audit,"example");
 equal("new arities",[gd.names.length,ad.names.length],[5,24]);
 equal("generic arguments",gd.names,["q","W","ha","hW","hPrefix"]);
 equal("same actual arguments",ad.names,pd.names);
 same("unchanged actual domain",ad.domain,pd.domain);
 same("unchanged audit domain",aa.domain,pad.domain);
 equal("generic source reconstruction",g.source,g.prelude+g.helpers+g.type+g.proof+g.suffix);
 equal("actual source reconstruction",a.source,a.prelude+a.helpers+a.type+a.proof+a.suffix);
 for(const [k,o]of[["generic",g],["actual",a]]){
  equal(k+" source pin",pin(o.source),input.source_pins[k+"_source"]);
  equal(k+" audit pin",pin(o.audit),input.source_pins[k+"_audit"]);
  const md=input[k+"_metadata"],d=k==="generic"?gd:ad,u=k==="generic"?ga:aa;
  equal(k+" metadata source",md.source,pin(o.source));equal(k+" metadata audit",md.audit,pin(o.audit));
  equal(k+" metadata full type",md.endpoints[0].full_type,d.header);equal(k+" metadata full audit",md.endpoints[0].audit_full_type,u.header);
  equal(k+" one source theorem",(o.source.match(/^theorem\b/gm)||[]).length,1);equal(k+" one full audit",(o.audit.match(/^example\b/gm)||[]).length,1);
  ok(k+" no bypass",!/\b(?:sorry|admit|axiom|native_decide|unsafe|by_contra)\b|implemented_by|warningAsError\s+false/.test(o.source+"\n"+o.audit));
  ok(k+" unchanged strict options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(s=>o.source.includes(s)));
  ok(k+" audit namespace scope",o.audit.includes("open P196.Direct196Nongrowth")&&o.audit.includes("DecimalZeroGap"));
  ok(k+" full ordered audit call",cp(o.audit).includes(cp("exact "+o.module+"."+d.marker.replace("theorem ","")+" "+d.names.join(" "))));
 }
 equal("generic import",[...g.source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ElevenOlderIncomingBranches"]);
 equal("actual imports",[...a.source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ActualElevenFirstOlderPredecessor","P196.Direct196Nongrowth.FirstOlderRankTwoPredecessor"]);
 const expand=s=>s.replaceAll("firstEarlierPrefixes","("+g.targetsLit+" : List Word)").replaceAll("secondPredecessorPairs","("+g.pairsLit+" : List (Word × Word))");
 same("generic expanded audit domain",ga.domain,expand(gd.domain));same("generic expanded audit result",ga.result,expand(gd.result));
 const at=P.prop(ad.result),aat=P.prop(aa.result);
 equal("whole source parent inverse",P.outer(at.left.raw),P.outer(pd.result));
 equal("whole expanded audit parent inverse",P.outer(aat.left.raw),P.outer(pad.result));
 equal("SAME first branch antecedent",a.branch,pa.branch);equal("exact first branch bytes",H.utf8(a.branch).length,469);
 const marker="∃ (k : Nat → Nat) (K : Nat),",oldRecord=pa.added.slice(pa.added.indexOf(marker)+marker.length).trim();
 equal("entire old K record",a.oldKRecord,oldRecord);
 const fa=at.right;equal("SAME universal j/J",fa.kind,"forall");
 same("universal j/J binders",fa.binders,"(j : Nat → Nat) (J : Nat)");
 const ke=P.afterArrows(fa.body,["Canonical (orbit 196 (t-6)) j J",a.branch]);
 equal("retained K existential",ke.kind,"exists");same("SAME K binders",ke.binders,"(k : Nat → Nat) (K : Nat)");
 equal("whole K record first",P.outer(ke.body.left.raw),P.outer(a.oldKRecord));
 const pe=ke.body.right;equal("new p/P existential after retained K",pe.kind,"exists");same("p/P binders",pe.binders,"(p : Nat → Nat) (P : Nat)");
 const pf=P.spine(pe.body);equal("eight right-spine fields including final J triple",pf.length,8);
 const expFields=["Canonical (orbit 196 (t-8)) p P","nextWidth (columnSum p P) P=K","8≤P","∀ i, i<K → nextColumns (columnSum p P) P i=columnSum k K i"];
 expFields.forEach((s,i)=>same("actual p/P field "+i,pf[i].raw,s));
 const spec=gd.result.replaceAll("wordPrefix (nextColumns q W) 5","wordPrefix (columnSum k K) 5").replaceAll("wordPrefix (nextColumns q W) 6","wordPrefix (columnSum k K) 6").replaceAll("wordPrefix q 5","wordPrefix (columnSum p P) 5").replaceAll("q 0","columnSum p P 0").replaceAll("carry q W","carry (columnSum p P) P").replaceAll("secondPredecessorPairs","FirstOlderRankTwoPredecessor.secondPredecessorPairs");
 same("complete physical result retained",pf[4].raw,spec);same("complete J refinement",P.project(pe.body,[2,2,2,2,2]).raw,a.joined);
 const literal=a.added.replaceAll("FirstOlderNongrowingPredecessor.firstPredecessorPairs","("+pg.pairLiteral+" : List (Word × Word))").replaceAll("FirstOlderRankTwoPredecessor.secondPredecessorPairs","("+g.pairsLit+" : List (Word × Word))").replaceAll("ElevenOlderIncomingBranches.growthSources","("+pg.growthLiteral+" : List Word)");
 same("complete appended audit expansion",aat.right.raw,literal);
 ok("all new audit tables literal",!a.audit.includes("firstPredecessorPairs")&&!a.audit.includes("secondPredecessorPairs")&&!a.audit.includes("growthSources"));
 same("old L13 projection",P.project(P.prop(pd.result),[1,1,2,1]).raw,"13 ≤ L");
 same("old J9 projection",P.project(P.prop(a.branch),[2,2,2,1]).raw,"9 ≤ J");
 equal("twelve target projection exact",g.targets,pg.pairs.map(p=>p[1]));
 const banned=[[6,13,18,0,9],[6,13,18,0,14],[6,13,18,5,9]],mixed=[[6,13,13,10,14],[6,13,13,15,8]],allPairs=[],five=[];
 for(let i=0;i<g.targets.length;i++){
  const k=g.targets[i],r=paths(k);five.push(r);equal("saved five-prefix paths "+i,r,input.assessment.five[i].preimages);
  for(const p of r){
   allPairs.push([k,p.word]);
   ok("source exterior "+i+" "+p.word.join(","),[3,15].includes(p.word[0]));
   ok("exact exterior clock "+i+" "+p.word.join(","),p.clock===(p.word[0]===15?1:0));
   ok("all growing targets retained "+i+" "+p.word.join(","),p.clock!==1||mixed.some(x=>eq(x,k)));
   ok("three empty target exclusions "+i+" "+p.word.join(","),!banned.some(x=>eq(x,k)));
  }
 }
 equal("all eighteen ordered rows",g.pairs,allPairs);
 equal("three exact empty targets",g.targets.filter((k,i)=>five[i].length===0),banned);
 equal("nine surviving nodes",five.filter(x=>x.length).length,9);equal("eighteen paths",allPairs.length,18);
 equal("two mixed-clock targets",g.targets.filter((k,i)=>new Set(five[i].map(p=>p.clock)).size===2),mixed);
 equal("sixth-prefix empty inverse",paths([6,18,3,11,9,0]),[]);
 for(const [i,p]of pg.pairs.entries()){
  ok("checked target "+i,g.targets.some(k=>eq(k,p[1])));
  if(!banned.some(k=>eq(k,p[1]))){
   ok("first excluded J "+i,!eq(p[0],[13,7,17,2,9]));
   ok("second excluded J "+i,!eq(p[0],[13,7,17,11,18]));
   ok("J1=7 implies J2=8 "+i,p[0][1]!==7||p[0][2]===8);
  }
 }
 let sixPaths=0,sixNg=0,sixG=0,sixSurvive=0,newEmpty=[];
 for(const [i,row]of input.assessment.six.entries()){
  const rr=paths(row.K);equal("saved sixth paths "+i,rr,row.preimages);
  if(rr.length)sixSurvive++;sixPaths+=rr.length;sixNg+=rr.filter(r=>r.clock===0).length;sixG+=rr.filter(r=>r.clock===1).length;
  if(!rr.length&&paths(row.K.slice(0,5)).length)newEmpty.push(row.K);
 }
 equal("thirty-six retained sixth inputs",input.assessment.six.length,36);
 equal("sixth totals",[sixSurvive,sixPaths,sixNg,sixG],[27,55,31,24]);
 equal("sole additional sixth exclusion",newEmpty,[[6,18,3,11,9,0]]);

 ok("accepted inverse combines both clocks",inv.includes("(noOverflowPred p 0 0).filter")&&inv.includes("++ overflowPred p"));
 ok("accepted shifted overflow recurrence",inv.includes("carry prev z = y ∧ v = lowDigit a x + lowDigit prev z"));
 ok("accepted terminal existential check",inv.includes("(List.range 2).any (fun z => carry a z == y)"));
 ok("DATA terminal choices do not duplicate a word",input.prefix_program.includes("terminal_inner_choices")&&input.prefix_program.includes("filter(s=>s.terminal_inner_choices.length>0)"));
 ok("accepted actual inverse reused at5/6",g.proof.includes("actual_mem_prefixPredecessors q W 5 ha")&&g.proof.includes("actual_mem_prefixPredecessors q W 6 ha"));
 const invApi=P.decl(actPrefix,"theorem actual_mem_prefixPredecessors");
 ok("actual inverse public signature",invApi.names.length===6&&invApi.result.includes("wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)"));
 ok("accepted growing-exterior theorem literal",foundation.includes("theorem outer_large_overflow (q : Nat → Nat) (L : Nat)\n    (ha : Admissible L q) (hlarge : 10 ≤ q 0) : carry q L = 1"));
 ok("exact growing supplier used",g.proof.includes("OverflowNormalizationNine.outer_large_overflow q W ha (by omega)"));
 ok("literal accepted private outer helper",branches.includes(input.accepted_outer_helper)&&g.helpers.includes(input.accepted_outer_helper));
 ok("small exterior uses exact helper",g.proof.includes("source_outer_test_nongrowth q W ha (Or.inr (by omega))"));
 const fields=P.spine(P.prop(a.oldKRecord));
 equal("old K record has nine fields",fields.length,9);
 same("K canonical field",fields[0].raw,"Canonical (orbit 196 (t-7)) k K");
 same("K width field",fields[1].raw,"K=J");
 same("K pairs seventh field",fields[6].raw,"(wordPrefix (columnSum j J) 5,wordPrefix (columnSum k K) 5) ∈ FirstOlderNongrowingPredecessor.firstPredecessorPairs");
 const required=[
 "hParent.2 j J hj hFirst","have hOldFields := hOld","have hJ9 : 9≤J := hFirst.2.2.2.1",
 "have hK9 : 9≤K := by omega","have hL13 : 13≤L := hParent.1.1.2.1",
 "DecimalWidthGrowth.numeric196_width_bounds t","have ht19 : 19≤t := by omega",
 "canonical_exists (orbit 196 (t-8)) (orbit_positive 196 (by decide) _)",
 "change orbit 196 (t-8+1)=orbit 196 (t-7)","rw [show t-8+1=t-7 by omega]",
 "representation_next (orbit 196 (t-8)) p (columnSum p P) P hp",
 "unfold nextWidth at hWidth","split at hWidth <;> omega",
 "(hRepresentation i (by omega)).symm.trans (hColumns i (by omega))",
 "rw [hPrefixFive,hPrefixSix] at hRank","hJoin hRank.1 hRank.2.1 hRank.2.2.1",
 "exact ⟨k,K,hOld,p,P,hp,hWidth,hP8,hPK,hRank,hFirstRefined⟩"];
 required.forEach((s,i)=>ok("actual transport proof site "+i,a.proof.includes(s),s));
 equal("one new canonical predecessor selection",(a.proof.match(/\bcanonical_exists\b/g)||[]).length,1);
 ok("same source-admissibility witness",a.proof.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-8)) p P hp"));
 ok("complete full5 call",cp(a.proof).includes(cp("FirstOlderRankTwoPredecessor.first_older_rank_two_constraints (columnSum p P) P hPAdm (by omega) hPrefixMem")));
 ok("whole parent full24 call",cp(a.proof).includes(cp("ActualElevenFirstOlderPredecessor.actual196_first_older_predecessor t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent")));
 const widthApi=P.decl(foundation,"theorem numeric196_width_bounds");
 ok("accepted age bound",widthApi.result.includes("2*W ≤ K+7"));
 const repApi=P.decl(foundation,"theorem representation_next");
 ok("accepted next-width representation",repApi.result.includes("Canonical (Lychrel196.step n) e (nextWidth q L)"));
 for(let k=0;k<6;k++)ok("prefix transport coordinate "+k,a.proof.includes("hPK "+k+" (by omega)"));

 const hist=input.pre_freeze_scope_history;
 equal("pre-freeze draft source retained exactly",pin(hist.before.source),hist.before.source_pin);
 equal("pre-freeze draft audit retained exactly",pin(hist.before.audit),hist.before.audit_pin);
 equal("exact one-site namespace inverse",a.source.replace(hist.new_span,hist.old_span),hist.before.source);
 equal("exact audit literal-table inverse",a.audit.replace("("+g.pairsLit+" : List (Word × Word))","secondPredecessorPairs"),hist.before.audit);
 equal("namespace correction leaves proof body exact",P.decl(hist.before.source,"theorem "+a.name).body,ad.body);
 same("namespace correction leaves domain exact",P.decl(hist.before.source,"theorem "+a.name).domain,ad.domain);
 equal("pre-freeze correction is not a native failure",hist.native_failure_claim,false);

 const findings=[
 "The twelve K targets are exactly the ordered projection of the reviewed d49 firstPredecessorPairs.",
 "The accepted inverse-prefix enumerator is reused with both nongrowing and shifted growing equations; no new scalar classifier is authored.",
 "The three K prefixes [6,13,18,0,9], [6,13,18,0,14], [6,13,18,5,9] have empty inverse lists.",
 "All18 surviving pairs over9 K targets remain in the conclusion; no positive prefix path is promoted to an actual full-word realization.",
 "Earlier exterior3 forces nongrowth through the literal accepted private helper; exterior15 forces growth through accepted public outer_large_overflow.",
 "Both clocks remain for exactly K=[6,13,13,10,14] and K=[6,13,13,15,8].",
 "The seven other surviving K targets have only nongrowing prefix preimages.",
 "The six-prefix [6,18,3,11,9,0] has no inverse path although its five-prefix does.",
 "The36 already retained sixth inputs have27 surviving nodes and55 necessary paths:31 nongrowing and24 growing.",
 "The additional sixth exclusion is the supplied J=[13,16,8,2,9,2], F5=6 branch with its exact K low/back record; no new F5 premise is introduced.",
 "The actual full24 domain and entire preceding source/audit conclusion remain literal inverses.",
 "The same j/J first-family record is used, then the exact k/K chosen by the parent and its entire nine-field sixth record are retained.",
 "The actual t-8 predecessor p/P is constructed internally; canonical agreement proves its nextWidth and exact pointwise edge to the same k/K.",
 "Existing L>=13 and accepted2L<=t+7 derive t>=19 internally, so the t-8 to t-7 orbit step needs no new time premise.",
 "Existing K=J>=9 and nextWidth P=K derive P>=8 without selecting a clock.",
 "The complete generic5 conclusion is attached to actual p/P after exact five/six-coordinate transport.",
 "Joining the original12 pairs excludes two further J prefixes and proves J1=7 implies J2=8; every surviving J1=16 arm is retained.",
 "The literal audits expand all new target/pair tables and the inherited growthSources in the appended antecedent.",
 "The held31-source lookup found no matching public supplier; this bounded result is not a repository-wide absence claim.",
 "Arbitrary-width constraints follow through accepted actual inverse projection; fixed-prefix DATA alone is not used as an arbitrary-width proof.",
 "The new pair and reviewed d49 parent remain source-only until independent review and native admission.",
 "Combined9b1a, Root's width12 whole-word check, and Support's third-family predecessor work are distinct and not imported.",
 "A pre-freeze constructor check detected the generic table alias in the different actual namespace; the one-site qualified source reference and literal audit expansion were corrected with exact inverses, while the proof body remained unchanged."
 ];
 const failed=checks.filter(c=>!c.pass);
 return{schema:"p196-first-older-rank-two-author-review-v1",status:failed.length?"FAIL_AUTHOR_DATA_REVIEW":"PASS_AUTHOR_DATA_SOURCE_ONLY",passed:checks.length-failed.length,failed:failed.length,checks,failures:failed,findings_count:findings.length,findings,
 generic_source:pin(g.source),generic_audit:pin(g.audit),actual_source:pin(a.source),actual_audit:pin(a.audit),
 full_endpoint_count:2,public_argument_counts:[5,24],original24_domain_unchanged:true,whole_parent_retained:true,
 data_totals:{five_targets:12,five_surviving:9,five_paths:18,six_inputs:36,six_surviving:27,six_paths:55,six_nongrowing:31,six_growing:24},
 parent_review:input.parent.review_pin,scope:{host:0,native:0,provider_originals:0,controllers:0,refs:0},conjecture:"UNDECIDED"};
}

function reproduce(input){
 const report=review(input),g=input.generic,a=input.actual;
 if(report.failed)throw Error("author checks failed");
 const genericSource=g.prelude+g.helpers+g.type+g.proof+g.suffix;
 const actualSource=a.prelude+a.helpers+a.type+a.proof+a.suffix;
 const scopes="open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\nopen DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate DecimalZeroGap\nopen P196.Direct196Nongrowth\nset_option autoImplicit false\nset_option Elab.async false\n\n";
 const genericAudit="import "+g.module+"\n\n"+scopes+g.auditType+" := by\n  exact "+g.module+".first_older_rank_two_constraints q W ha hW hPrefix\n\n#print axioms "+g.module+".first_older_rank_two_constraints\n";
 const actualAudit="import "+a.module+"\n"+scopes+a.auditType+" := by\n  exact "+a.module+"."+a.name+"\n    t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent\n\n#print axioms "+a.module+"."+a.name+"\n";
 if(genericSource!==g.source||actualSource!==a.source||genericAudit!==g.audit||actualAudit!==a.audit)throw Error("source/audit constructor differs");
 return {
  "generic/FirstOlderRankTwoPredecessor.lean.txt":genericSource,
  "generic/ImportedAudit.lean.txt":genericAudit,
  "generic/ENDPOINTS.json":JSON.stringify(input.generic_metadata,null,2)+"\n",
  "actual/ActualElevenFirstOlderRankTwo.lean.txt":actualSource,
  "actual/ImportedAudit.lean.txt":actualAudit,
  "actual/ENDPOINTS.json":JSON.stringify(input.actual_metadata,null,2)+"\n",
  "AUTHOR_REPORT.json":JSON.stringify(report,null,2)+"\n"
 };
}
