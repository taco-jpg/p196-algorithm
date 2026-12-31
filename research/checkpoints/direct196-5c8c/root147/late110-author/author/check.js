"use strict";
return function check(I,H){
 const checks=[],need=(id,ok,detail)=>checks.push({id,pass:!!ok,detail:detail??null});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const imports=s=>s.split("\n").filter(l=>/^import /.test(l)).flatMap(l=>l.slice(7).split("--")[0].trim().split(/\s+/));
 const P=JSON.parse(I.plan),A=JSON.parse(I.late_parent_plan),B=JSON.parse(I.selected_parent_plan);
 for(const k of ["source","audit","imported","plan"]){const b=k==="imported"?I.imported_audit:I[k];need("candidate-pin-"+k,same(H.pin(b),I.expected[k]),H.pin(b));}
 need("source-only-label",I.source.includes("SOURCE_ONLY_UNCOMPILED"));
 need("sole-theorem",I.source.match(/^theorem /gm)?.length===1);
 need("no-new-predicate",!/^def /m.test(I.source));
 need("no-sorry-axiom-or-native",!/(?:\bsorry\b|\badmit\b|^axiom\s|native_decide|unsafe\s)/m.test(I.source));
 need("no-bare-parent-open",!/^open .*BFour|^open .*BFive/m.test(I.source));
 need("exact-direct-imports",same(imports(I.source),["P196.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateReturn","P196.Direct196Overflow.BFiveTwelveTenTwelveNineExcluded"]));
 const endpoint="Direct196Overflow.BFourFourteenFourteenFifteenElevenLateExcluded.actual_four_fourteen_fourteen_fifteen_eleven_late_impossible";
 const sm=I.source.match(/theorem actual_four_fourteen_fourteen_fifteen_eleven_late_impossible([\s\S]*?) := by/);
 const am=I.audit.match(/example([\s\S]*?) :=/);
 need("full-public-audit",!!sm&&!!am&&norm(sm[1])===norm(am[1]));
 need("public-guard-room6-time102",sm&&norm(sm[1]).includes("(room : 6≤L) (late : 102≤t)"));
 need("public-exact-actual-and-head",sm&&norm(sm[1]).includes("(can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=[4,14,14,15,11]) : False"));
 for(const [key,b]of[["source",I.source],["audit",I.audit],["imported",I.imported_audit]]){
  need("single-endpoint-print-"+key,same(b.split("\n").filter(l=>l.startsWith("#print axioms ")),["#print axioms "+endpoint]));
 }
 need("one-full-example",I.audit.match(/^example /gm)?.length===1);
 need("exact-history-call",I.source.includes("_root_.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateReturn.actual_four_fourteen_fourteen_fifteen_eleven_late_history\n      t L d room late can head"));
 need("exact-unfold",I.source.includes("unfold _root_.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateReturn.FourFourteenFourteenFifteenElevenLateEarlierAt at history"));
 const old=I.pending_sources["P196.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateReturn"];
 const def=old.slice(old.indexOf("def FourFourteen"),old.indexOf("\ntheorem actual_four"));
 const fields=def.slice(def.indexOf("    Canonical (orbit 196 (t-1))")).trim().split(/ ∧\n    /);
 need("original-77-fields",fields.length===77,fields.length);
 const pat=I.source.match(/rcases history with ⟨([\s\S]*?)⟩/)[1].replace(/\s/g,"").split(",");
 need("outer-same-witnesses",same(pat.slice(0,10),["_","_","_","_","y","z","s","K","R","N"]));
 const inner=pat.slice(10);
 need("exact-skipped-Y-Z-fields",inner.slice(0,51).every(x=>x==="_")&&inner.length===61);
 const expectedFields={canS:"Canonical (orbit 196 (t-3)) s N",wideS:"10≤N",clockS:"99≤t-3",headS:"wordPrefix (columnSum s N) 5=[5,12,10,12,9]"};
 for(const[name,body]of Object.entries(expectedFields)){const i=inner.indexOf(name);need("same-field-"+name,i>=0&&fields[i]===body,{index:i,actual:fields[i]});}
 need("exact-S-application",I.source.includes("_root_.Direct196Overflow.BFiveTwelveTenTwelveNineExcluded.actual_five_twelve_ten_twelve_nine_impossible\n      (t-3) N s (by omega) (by omega) canS headS"));
 need("guard-weakening",6<=10&&24<=99,{sourceWidth:10,requiredWidth:6,sourceOwnClock:99,requiredOwnClock:24});
 need("no-new-witness-construction",!I.source.includes("refine ⟨")&&!I.source.includes("exact ⟨"));
 const Sex=I.pending_sources["P196.Direct196Overflow.BFiveTwelveTenTwelveNineExcluded"];
 need("S-public-contract",Sex.includes("(t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 24≤t)")&&Sex.includes("(head : wordPrefix (columnSum d L) 5=[5,12,10,12,9]) : False"));
 need("candidate-plan-pin",same(P.targets[0].source,I.expected.source)&&same(P.targets[0].audit,I.expected.audit)&&same(P.targets[0].imported_axiom_audit,I.expected.imported));
 need("target-only-one",P.targets.length===1&&P.target_count===1);
 need("inherited-source-counts",Object.keys(P.providers).length===157&&P.inherited_provider_count===157&&P.accepted_provider_count===136&&P.historical_source_rows_with_null_object_metadata===21);
 need("pending-count",Object.keys(P.pending_providers).length===12&&P.pending_provider_count===12);
 const shared=Object.keys(A.providers).filter(m=>B.providers[m]);
 need("124-whole-overlap",shared.length===124&&shared.every(m=>same(A.providers[m],B.providers[m])));
 for(const[m,r]of Object.entries(A.providers))need("literal-late-provider-"+m,same(r,P.providers[m]));
 for(const[m,r]of Object.entries(B.providers))need("literal-selected-provider-"+m,same(r,P.providers[m]));
 const small="P196.Direct196Overflow.BTwoSixteenSmallThird";
 need("small-selected-original-row",same(P.pending_providers[small],A.pending_providers[small]));
 need("small-both-variants-preserved",P.pending_overlap_variants.length===2&&P.pending_overlap_variants.some(x=>same(x.original_row,A.pending_providers[small]))&&P.pending_overlap_variants.some(x=>same(x.original_row,B.pending_providers[small])));
 for(const[m,r]of Object.entries(A.pending_providers))need("literal-late-pending-"+m,same(r,P.pending_providers[m]));
 for(const[m,r]of Object.entries(B.pending_providers))if(m!==small)need("literal-selected-pending-"+m,same(r,P.pending_providers[m]));
 for(const r of [...A.targets,...B.targets])need("target-role-only-"+r.module,same(r,P.pending_providers[r.module]));
 const all={...P.providers,...P.pending_providers,[P.targets[0].module]:P.targets[0]};
 for(const[m,r]of Object.entries(all)){
  const body=m===P.targets[0].module?I.source:(I.actual_provider_sources[m]?.body??I.pending_sources[m]);
  need("complete-source-"+m,typeof body==="string");
  if(typeof body!=="string")continue;
  const p=H.pin(body);
  need("actual-source-identity-"+m,p.git_blob===r.source.git_blob&&p.sha256===r.source.sha256&&p.bytes===r.source.bytes);
  need("actual-imports-"+m,same(imports(body),r.imports)&&same(P.graph[m],r.imports));
 }
 need("null-historical-object-count",Object.values(P.providers).filter(r=>r.object===null).length===21);
 const seen=new Set(),active=new Set();let acyclic=true,missing=[];
 function visit(m){if(!m.startsWith("P196."))return;if(seen.has(m))return;if(active.has(m)){acyclic=false;return;}if(!P.graph[m]){missing.push(m);return;}active.add(m);for(const d of P.graph[m])visit(d);active.delete(m);seen.add(m);}
 visit(P.targets[0].module);
 need("minimal-reachable170",seen.size===170&&Object.keys(all).every(m=>seen.has(m)),seen.size);
 need("graph-closed-acyclic",acyclic&&missing.length===0,missing);
 need("254-project-edges",Object.values(P.graph).reduce((n,a)=>n+a.filter(m=>m.startsWith("P196.")).length,0)===254);
 need("all-topological",P.topological_order.length===170&&P.topological_order.every((m,i)=>P.graph[m].every(d=>!d.startsWith("P196.")||P.topological_order.indexOf(d)<i)));
 need("corrected-sixth-source",P.pending_providers["P196.DigitCarry.TerminalGrowingSixthExclusion"].source.git_blob==="002416e3d382d77d80e515dd44c75b620343dcfb");
 need("original-sixth-retained",H.pin(I.old_sixth_source).git_blob==="8c0a75a009517d2ef7f7b8e420ec23172cbd287d");
 need("no-optional-third-module",!P.graph["P196.DigitCarry.TerminalSurvivingGrowthReturn"]);
 need("zero-native-host-object-ref",["native_actions","accepted_proof_replays","object_reads","provider_restorations","host_actions","ref_actions"].every(k=>P[k]===0));
 return {schema:"p196.late110-exclusion.author-check-result.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_CONTRACT_METADATA_ONLY":"FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_actions:0,qualification:"Actual JavaScript source/contract/import/identity checks only; no Lean compilation, kernel acceptance or inherited proof replay."};
};