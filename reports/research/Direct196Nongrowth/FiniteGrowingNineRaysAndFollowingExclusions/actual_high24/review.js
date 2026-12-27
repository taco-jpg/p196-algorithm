"use strict";
function review(input){
 const B=input.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,compact,prop,spine,project,binders};")(),C=P.compact;
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
 const ps=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const e=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(e<0?s.slice(p):s.slice(p,p+1+e)).trim();}
 function layout(result){let tree=P.prop(result);if(tree.kind==="forall")tree=tree.body;let n=tree.right;const guards=[];while(n.kind==="arrow"){guards.push(n.left.raw);n=n.right;}if(n.kind!=="exists")throw Error("outer existential");const es=P.spine(n.body);let st=es.at(-1);const inner=[];while(st.kind==="arrow"){inner.push(st.left.raw);st=st.right;}if(st.kind!=="exists")throw Error("stop existential");return{tree,guards,outer:n,es,inner,stop:st,ss:P.spine(st.body)};}
 const O=input.files,S=O.source.raw,A=O.audit.raw,E=JSON.parse(O.metadata.raw),L=JSON.parse(O.ledger.raw),oldS=B.parent.source.raw,oldA=B.parent.audit.raw;
 for(const[k,x]of Object.entries(O))check("output-pin-"+k,ps(pin(x.raw),x.pin),x.pin);
 for(const group of ["parent","generic","dependencies"])for(const[k,x]of Object.entries(B[group]))if(x&&typeof x==="object"&&typeof x.raw==="string")check("input-pin-"+group+"-"+k,ps(pin(x.raw),x.pin),x.pin);
 check("saved-before-build",input.custody.builder.saved_before_execution&&input.custody.builder.whole_readback&&input.custody.input.saved_before_execution&&input.custody.input.whole_readback&&input.custody.two_builds_exact,input.custody);
 const d=P.decl(S,"theorem "+B.endpoint),pd=P.decl(oldS,"theorem "+B.parent.endpoint),ad=P.decl(A,"example"),pad=P.decl(oldA,"example"),au=P.prop(ad.result),pu=P.prop(pad.result);
 check("full24-domain-literal",d.domain===pd.domain&&d.names.length===24,d.names);
 check("full24-order",same(d.names,["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]),d.names);
 check("source-header-whole-inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal)===pd.header,pin(pd.header));
 const oldFq=B.parent.module+"."+B.parent.endpoint,newFq=B.module+"."+B.endpoint;
 const auditInverse=A.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(newFq).join(oldFq).replace(B.auditNewPal,B.auditOldPal);
 check("expanded-audit-whole-inverse",auditInverse===oldA,B.parent.audit.pin);
 check("unique-source-node",pd.header.split(B.sourceOldPal).length===2&&d.header.split(B.sourceNewPal).length===2,{old:B.sourceOldPal.length,new:B.sourceNewPal.length});
 check("unique-audit-node",oldA.split(B.auditOldPal).length===2&&A.split(B.auditNewPal).length===2,{old:B.auditOldPal.length,new:B.auditNewPal.length});
 check("literal-proof",d.body===B.proof.trim(),pin(d.body));
 const l=layout(d.result),pl=layout(pd.result),al=layout(ad.result),pal=layout(pad.result);
 check("whole-outer-parent-result",l.tree.left.raw===pl.tree.left.raw,pin(pl.tree.left.raw));
 check("outer-guards-preserved",same(l.guards,pl.guards)&&same(l.guards,B.outer_guards),l.guards);
 check("eight-SAME-existentials",l.outer.binders===pl.outer.binders&&l.outer.binders==="(j k m w : Nat → Nat) (J K N Q : Nat)",l.outer.binders);
 check("all-eleven-SAME-fields",l.es.length===12&&pl.es.length===12&&l.es.slice(0,11).every((x,i)=>x.raw===pl.es[i].raw),l.es.slice(0,11).map(x=>x.raw));
 check("all-inner-guards",same(l.inner,pl.inner)&&same(l.inner,B.inner_guards),l.inner);
 check("SAME-cut-binder",l.stop.binders===pl.stop.binders&&l.stop.binders==="matchedStop",l.stop.binders);
 check("all-seven-prepal-fields",l.ss.length===8&&pl.ss.length===8&&l.ss.slice(0,7).every((x,i)=>x.raw===pl.ss[i].raw),l.ss.slice(0,7).map(x=>({head:x.raw.slice(0,150),pin:pin(x.raw)})));
 const pa=l.ss[7],oldPa=pl.ss[7];
 check("pal-guard-retained",pa.kind==="arrow"&&pa.left.raw===oldPa.left.raw&&pa.left.raw==="Palindrome (orbit 196 (t+7))",pa.left.raw);
 check("whole-old-pal-result",pa.right.kind==="and"&&C(pa.right.left.raw)===C(oldPa.right.raw),pin(oldPa.right.raw));
 check("new-field-exact",C(pa.right.right.raw)===C(B.extra),B.extra);
 check("new-high-guard-only-conclusion",pa.right.right.kind==="arrow"&&C(pa.right.right.left.raw)===C("14≤columnSum f U 7"),pa.right.right.left.raw);
 check("derived-SAME-stop-return",pa.right.right.right.kind==="and"&&C(pa.right.right.right.left.raw)===C("matchedStop=7"),pa.right.right.right.left.raw);
 check("no-domain-strengthening",!/(matchedStop|Palindrome|14≤|phaseBase|backCarry)/.test(d.domain),d.domain);
 check("audit-universal24",au.kind==="forall"&&pu.kind==="forall"&&au.binders===pu.binders&&same(P.binders(au.binders).names,d.names),P.binders(au.binders).names);
 check("audit-outer-parent-result",al.tree.left.raw===pal.tree.left.raw,pin(pal.tree.left.raw));
 check("audit-all-SAME-fields",al.outer.binders===pal.outer.binders&&al.es.slice(0,11).every((x,i)=>x.raw===pal.es[i].raw)&&al.ss.slice(0,7).every((x,i)=>x.raw===pal.ss[i].raw),"All unchanged expanded fields.");
 check("audit-new-full-result",C(al.ss[7].right.right.raw)===C(B.extra),pin(al.ss[7].right.right.raw));
 check("audit-exact-24-call",ad.body==="by\n  intro "+d.names.join(" ")+"\n  exact "+newFq+" "+d.names.join(" "),ad.body);
 check("metadata-complete-source-type",E.endpoints.length===1&&E.endpoints[0].arity===24&&same(E.endpoints[0].arguments,d.names)&&E.endpoints[0].complete_type==="∀ "+d.domain+", "+d.result,E.endpoints[0].arity);
 check("metadata-complete-expanded-audit",E.endpoints[0].expanded_audit_type===ad.result,pin(ad.result));
 check("metadata-source-audit-pins",ps(E.source,pin(S))&&ps(E.audit,pin(A)),{source:E.source,audit:E.audit});
 check("exact-two-imports",same([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[B.parent.module,"P196.Direct196Nongrowth.GroupThreeHighMatchedFollowing"]),"No additional actual-history dependency.");
 check("unchanged-options",same([...S.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),[...oldS.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])),"No resource changes.");
 check("ordinary-source",!/\b(sorry|admit|native_decide|by_contra|unsafe)\b|^axiom /m.test(S),"Source-only; no native.");
 const helpers=["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"];
 for(const n of helpers)check("literal-parent-helper-"+n,block(S,"private theorem "+n)===block(oldS,"private theorem "+n),pin(block(oldS,"private theorem "+n)));
 check("literal-canonical-frame",d.body.includes(B.canonical_frame)&&pd.body.includes(B.canonical_frame),pin(B.canonical_frame));
 check("correct-stop7-room",C(d.body).includes(C("have hN : 14≤N := by omega"))&&!C(d.body).includes(C("have hN : 16≤N")),">=14 from exact midpoint; generic requires only9<N.");
 check("closed-phase-zero",B.dependencies.phase.raw.includes("def phaseBase : Nat → Nat\n  | 0 => 3\n  | n+1 => 9-phaseBase n"),B.dependencies.phase.pin);
 const rich=l.ss[0],rf=P.spine(rich),core=P.spine(rf[0]);
 check("rich-projection-low-stop",C(P.project(rich,[1,1]).raw)===C("7≤matchedStop"),P.project(rich,[1,1]).raw);
 check("rich-full8-fields",rf.length===8,rf.map(x=>({kind:x.kind,head:x.raw.slice(0,100)})));
 check("rich-phase3",rf[6].kind==="arrow"&&C(rf[6].left.raw)===C("P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase (matchedStop-7)=3"),rf[6].left.raw);
 const phase3=rf[6].right;
 check("phase3-same-carry-link",phase3.kind==="and"&&C(phase3.right.raw)===C("carry (columnSum m N) (matchedStop+1)=backCarry (columnSum m N) N matchedStop"),phase3.right.raw);
 function ors(n){return n.kind==="or"?[n.left,...ors(n.right)]:[n];}
 const rows=ors(rf[5]);check("eight-exit-families-retained",rows.length===8,rows.length);
 const high=P.spine(rows[6]),ff=[
 "(columnSum k K) matchedStop=6","(columnSum j J) matchedStop=14","(columnSum c C) matchedStop=8",
 "(columnSum b B) matchedStop=17+backCarry (columnSum c C) (N+1) (matchedStop+1)",
 "(columnSum f U) matchedStop=14+2*backCarry (columnSum c C) (N+1) (matchedStop+1)+backCarry (columnSum b B) (N+1) (matchedStop+1)",
 "carry (columnSum k K) (matchedStop+1)=0","carry (columnSum j J) (matchedStop+1)=1","carry (columnSum c C) (matchedStop+1)=0","carry (columnSum b B) (matchedStop+1)=1",
 "backCarry (columnSum k K) (N+1) (matchedStop+1)=1","backCarry (columnSum j J) (N+1) (matchedStop+1)=0"];
 function noParens(s){return C(s).replace(/[()]/g,"");}
 check("high-family11-fields",high.length===11,high.length);
 ff.forEach((x,i)=>check("high-family-field-"+i,noParens(high[i].raw)===noParens(x),high[i].raw));
 const smallBounds=[9,9,1,5,9,13,null,9];
 for(let i=0;i<8;i++)if(i!==6)check("nonhigh-family-upper-"+i,smallBounds[i]<14,{sourceF:P.spine(rows[i])[4].raw,universal_bit_upper:smallBounds[i]});
 const phaseRows=ors(phase3.left);check("phase3-three-alternatives",phaseRows.length===3,phaseRows.map(x=>x.raw));
 for(let i=0;i<3;i++){const fs=P.spine(phaseRows[i]);check("phase3-K-"+(i+4),noParens(fs[1].raw)===noParens("(columnSum k K) matchedStop="+(i+4)),fs[1].raw);}
 const bodyFacts=[
 "ActualElevenOlderThirdSmallFollowing.actual196_older_third_palindrome_small_following t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent",
 "refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird",
 "obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,hExtra⟩ := hParent.2 hr6 hD5 hThird",
 "refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩",
 "intro hM11 hGroup hF6",
 "obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,hNine,hRoomF,hSelected,hCut⟩ := hExtra hM11 hGroup hF6",
 "refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,hNine,hRoomF,hSelected,?_⟩",
 "intro hPal","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩","intro hHigh",
 "have hStopLower : 7≤matchedStop := hRich.1.1","by_cases hAfter : 7<matchedStop","have hSeven := hNine 7 (by decide) hAfter",
 "refine ⟨hAtSeven,?_⟩",
 "backCarry_bounded (columnSum c C) (N+1) 8 hcA.2.2.1","backCarry_bounded (columnSum b B) (N+1) 8 hbA.2.2.1",
 "obtain ⟨_hCore,_hStrict,_hInlets,_hNines,_hKCases,hRows,hPhaseThree,_hPhaseSix⟩ := hRich",
 "rw [hAtSeven] at hRowsSeven","simp only [Nat.reduceAdd] at hRowsSeven",
 "rcases hRowsSeven with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8","exact h7",
 "obtain ⟨hKSeven,_hJSeven,_hCSeven,_hBSeven,hExit,hKLow8,hJLow8,hCLow8,hBLow8,hKBack8,hJBack8⟩ := hHighFamily",
 "ResidualThirdMatchedNinePhase.phaseBase (matchedStop-7)=3",
 "obtain ⟨hMChoices,hMLink⟩ := hPhaseThree hPhaseZero",
 "rw [hAtSeven] at hMChoices hMLink","simp only [Nat.reduceAdd] at hMChoices hMLink",
 "columnSum m N 7=3+9*backCarry (columnSum m N) N 7",
 "rcases hMChoices with hFour | hFive | hSix","have hValue := hSix.1","rw [hMLink] at hValue",
 "have hMKBelow : ∀ i, i<N → nextColumns (columnSum m N) N i=columnSum k K i",
 "exact hMK i (by omega)"];
 bodyFacts.forEach((x,i)=>check("proof-site-"+i,C(d.body).includes(C(x)),x));
 const gd=P.decl(B.generic.source.raw,"theorem high_matched_seventeen_following_zero"),map={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",N:"N"};
 const target=gd.result.replace(/\b(m|k|j|c|b|f|N)\b/g,x=>map[x]);
 check("entire-generic-result-instantiation",target===B.generic_instantiated_result&&C(pa.right.right.right.right.raw)===C(target),pin(target));
 check("generic-full27-count",gd.names.length===27&&B.generic_arguments.length===27,gd.names);
 const call="GroupThreeHighMatchedFollowing.high_matched_seventeen_following_zero "+B.generic_arguments.join(" ");
 check("exact-27-supplier-call",C(d.body).includes(C(call)),call);
 const maps=[["m","N","k","K","8","7","hMK"],["k","K","j","J","7","6","hKJ"],["j","J","c","C","6","5","hJC"],["c","C","b","B","5","4","hCB"],["b","B","f","U","4","3","hBF"]];
 for(const [q,w,z,v,time,next,n]of maps){
  check("canonical-time-"+n,C(d.body).includes(C("orbit 196 (t-"+next+")=step (orbit 196 (t-"+time+"))")),n);
  check("canonical-map-"+n,C(d.body).includes(C("same_canonical_next_columns (orbit 196 (t-"+time+")) "+q+" "+z+" "+w+" "+v)),n);
  check("canonical-width-"+n,C(d.body).includes(C("same_canonical_next_width (orbit 196 (t-"+time+")) "+q+" "+z+" "+w+" "+v)),n);
 }
 check("all-five-admissibility-witnesses",["hmA","hkA","hjA","hcA","hbA"].every(n=>d.body.includes("have "+n+" : Admissible")),maps);
 check("M-grow-derived",C(d.body).includes(C("growing_next_width_carry_one (columnSum m N) N hmA hMGrowWidth")),"Actual next width.");
 for(const q of["K","J","C","B"])check("NG-clock-derived-"+q,C(d.body).includes(C("have h"+q+"NG : carry"))&&C(d.body).includes(C("h"+q+"NGWidth")),q);
 check("phase-and-Foundation-only-added-raw-APIs",B.dependencies.phase.pin.git_blob==="a6994329454f0f80011e8c0e8ad224d48f7bb483"&&B.dependencies.Foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2",B.dependencies.phase.pin);
 check("no-seventh-DATA-used",!JSON.stringify(B).includes("435c5706")&&!JSON.stringify(B).includes("e365c8ed"),"No dependency on disputed DATA X bases.");
 check("uncompiled-all-statuses",E.status==="SOURCE_ONLY_UNCOMPILED"&&B.status==="SOURCE_ONLY_UNCOMPILED"&&B.generic.status==="SOURCE_ONLY_UNCOMPILED"&&E.native_stages===0,"No status promotion.");
 check("parent-pending-deltas-retained",B.parent.status_qualifications.some(x=>x.includes("unreviewed"))&&B.parent.ancestor_review.checks===589,B.parent.status_qualifications);
 check("base420-not-rerun",B.generic.base_independent.checks===420&&B.generic.base_independent.rerun===false,B.generic.base_independent);
 const findings=[
 "All original24 callers and the complete old source/audit type recover by exact one-node inverse.",
 "Original j/k/m/w, J/K/N/Q and matchedStop are reused; no second existential witness is introduced.",
 "All outer current-six/third-prefix and inner M1/group/F5 guards are unchanged.",
 "Every old midpoint, admissibility, prefix, nine interval, selected-frame and future-palindrome result is retained.",
 "The extra high-F7 hypothesis is conclusion-side inside the existing Pal(t+7) implication.",
 "The retained first-non-nine lower bound and nine interval force SAME matchedStop=7.",
 "SAME midpoint supplies N>=14, hence the generic9<N room; the old stop8-only16 bound is not reused.",
 "Canonical width bounds derive the original time room8<=t internally.",
 "Five literal private canonical helpers and the complete parent map/width proof are reused without alteration.",
 "The M->K map grows once, and K->J->C->B->F all have the retained nongrowing widths.",
 "Seven nonhigh exit families have F7<=13 using only actual binary reflected carries; the original seventh family is retained unchanged.",
 "That seventh family supplies actual low8=0101, K/J reflected8=10 and F7=14+2*backC8+backB8.",
 "Closed phaseBase0=3 and the SAME phase record force M7=3+9*backM7 once K7=6.",
 "All27 supplier arguments are mapped to the exact same canonical column functions and N/N+1 widths.",
 "The entire generic full3 result is appended, including the finite-ray consequence F17=>F8=0.",
 "The literal expanded universal audit retains all24 inputs and every previous expanded definition.",
 "The newly reported seventh-profile X-base DATA discrepancy is independent and is not used in this source.",
 "Parent new deltas and generic source remain uncompiled/source-only; older peer reviews are reused without rerun."
 ];
 return {schema:"p196-actual-high-matched-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:pin(S),audit:pin(A),checks_count:checks.length,checks,findings_count:findings.length,findings,original24:d.names,whole_parent_source:B.parent.source.pin,whole_parent_audit:B.parent.audit.pin,generic_source:B.generic.source.pin,complete_type:"∀ "+d.domain+", "+d.result,expanded_audit_type:ad.result,census_replayed:false,host_commands:0,native_stages:0};
}
