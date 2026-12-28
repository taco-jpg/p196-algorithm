"use strict";
function reviewSevenMidpointFringe436(I,U) {
 const obs=[], get=r=>I.pool[I.roles[r]], body=r=>get(r).body, json=r=>JSON.parse(body(r));
 const mark=(id,ok,evidence)=>obs.push({id,status:ok?"PASS":"FAIL",evidence});
 const ident=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 function decl(s,n) {
  const k=s.indexOf("theorem "+n),c=s.indexOf(" :\n",k),p=s.indexOf(" := by",c);
  if(k<0||c<0||p<0)throw Error("Declaration boundary: "+n);
  const ax=s.indexOf("\n#print axioms ",p),en=s.indexOf("\nend ",p),end=ax>=0&&ax<en?ax:en;
  return {args:s.slice(k+("theorem "+n).length,c),result:s.slice(c+3,p),proof:s.slice(p+7,end).trim()};
 }
 function copy(s) {
  const k=s.indexOf("private theorem scalar_support_zero");
  const ends=[s.indexOf("\n\nprivate theorem ",k+20),s.indexOf("\n\ntheorem ",k+20)].filter(x=>x>=0);
  if(k<0||!ends.length)throw Error("Private copy boundary");
  return s.slice(k,Math.min(...ends));
 }
 try {
  const s=body("source"),a=body("audit"),m=json("map"),iv=json("inverse");
  const pn="global_not_nine_three_nongrowing_zero_ten_seven_midpoint_profile";
  const nn="global_not_nine_three_nongrowing_zero_ten_seven_midpoint_fringe";
  const p=decl(body("parent_source"),pn),n=decl(s,nn);
  const oldTail=p.result.slice(p.result.lastIndexOf("\n    ∀ (p : Nat→Nat) (L : Nat),")+1);
  const tail=oldTail+" ∧\n         "+m.exact_added_fringe;
  const has=x=>n.proof.includes(x);
  mark("01-whole-input",Object.entries(I.pool).every(([k,w])=>k===w.record.computed_git_blob&&eq(ident(w.body),w.record)),"All23 whole direct-body identities.");
  mark("02-selected-pair",I.roles.source==="098f0455f04feb6db73351413ffa9d1028998ac5"&&I.roles.audit==="08be73ba4114adbf8f3fa51d1c64843519be6a7c","Exact frozen source/audit.");
  mark("03-imports",JSON.stringify(s.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSevenMidpointProfile","import P196.Direct196Nongrowth.GrowingOneSevenFringe"]),"Two exact selected imports.");
  mark("04-original-eight",n.args===p.args&&n.args===m.exact_original_header,"Literal original8 dependent header.");
  mark("05-entire-parent",n.result==="    (\n"+p.result+"\n    ) ∧\n"+tail,"Whole parent first conjunct and exact appended selected tail.");
  mark("06-forty-two-fields",m.exact_previous_selected_conclusion===oldTail&&oldTail.includes("DoubleLowGuard 11 2 1")&&has("hIncoming,hLower,hUpper,hNoSix,hRemaining,hSevenMid,\n    hN4"),"All42 midpoint fields retained through same hSevenMid.");
  mark("07-one-parent-call",(n.proof.match(new RegExp(pn,"g"))||[]).length===1&&has("hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen"),"One parent application, existing selected projection.");
  mark("08-same-witness",(n.proof.match(/obtain ⟨a,N,ha/g)||[]).length===1&&!/numeric196_width_bounds|canonical_exists/.test(n.proof),"No canonical witness reselection.");
  mark("09-same-rows",has("let u := columnSum p L")&&has("let A := columnSum a N"),"Literal U/A rows.");
  mark("10-canonical-clocks",has("canonical_admissible (orbit 196 (t-6)) p L hp")&&has("canonical_admissible (orbit 196 (t-7)) a N ha"),"Exact original t-6/t-7 witnesses.");
  mark("11-three-zero-width",has("simp only [iterPairs,nextWidth,hcU,hCT,hCR,if_true]")&&has("have hWL : W=L := hWidth.symm.trans hWidthZero"),"Physical width derived, not added.");
  mark("12-finite-q-map",has("have hQMap : ∀ i, i<L → Q u L i=columnSum g W i")&&has("hMap i (by simpa only [hWL] using hi)")&&has("hQMap 0 hu.1")&&has("hQMap 1 hOneL"),"Same finite map at0/1<L.");
  mark("13-public-outer",body("support").includes("theorem outer_chain (U : Nat → Nat) (L : Nat)")&&has("(outer_chain u L hu hL3 hcU hcT hcR hQEleven).1"),"Ordered public outer_chain application.");
  mark("14-public-second",body("support").includes("theorem second_column_data (U : Nat → Nat) (L : Nat)")&&has("second_column_data u L hu hL3 hcU hcT hcR hQEleven"),"Ordered public second_column_data application.");
  mark("15-scalar-selection",body("scalar_support").includes("theorem scalar_support_iff (a b c z h k j : Nat)")&&has("(scalar_support_iff _ _ _ _ _ _ _).mp hData")&&has("rw [hQZero] at hSupport"),"Actual scalar data selected by Q1=0.");
  mark("16-private-copy",copy(s)===copy(body("uniform_source"))&&m.copied_private.body===copy(s),"Complete literal six-Nat private donor; no inaccessible private reference.");
  mark("17-core-full-eight",body("core_source").includes("theorem growing_one_seven_fringe\n    (q : Nat→Nat) (N : Nat)\n    (hq : Admissible N q) (hN : 2≤N)\n    (hGrow : carry q N=1)\n    (h0 : nextColumns q N 0=1)\n    (h1 : nextColumns q N 1=7)\n    (hBack2 : backCarry q N 2=0)"),"Whole exact imported core header.");
  mark("18-core-ordered-call",(n.proof.match(/growing_one_seven_fringe A N/g)||[]).length===1&&has("growing_one_seven_fringe A N hA hN2 hGrowA hOutZero hOutOne hABTwo"),"One exact eight-operand core application.");
  mark("19-core-map-inlets",has("(hActualMap 0 hu.1).trans hUZero")&&has("(hActualMap 1 hOneL).trans hUOne"),"Output1/7 belongs to the same A,N.");
  mark("20-room-derived",has("fringe_source_room N L hWidthA hL")&&has("Nat.le_trans (by decide : 2≤4) hN4"),"4≤N and2≤N derived internally.");
  mark("21-index-helper-count",(s.match(/^private theorem /gm)||[]).length===4&&["fringe_one_lt","fringe_source_room","fringe_mirror_indices"].every(x=>s.includes("private theorem "+x)),"Three new small index helpers plus literal copy.");
  mark("22-mirror-index-identities",s.includes("N-1-1=N-2 ∧ N-1-2=N-3 ∧ N-1-3=N-4")&&s.includes("N-(N-1)=1 ∧ N-(N-2)=2 ∧ N-(N-3)=3 ∧ N-(N-4)=4"),"All saturated-subtraction ranges explicitly retained.");
  mark("23-four-symmetries",[0,1,2,3].every(k=>has("hA.2.2.2.1 "+k+" "))&&has("hMirrorTwo.trans hATwo,hMirrorThree.trans hAThree"),"Coefficient symmetries at0/1/2/3.");
  mark("24-mirrored-low-carries",has("have hLowLastTwo : carry A (N-2)=0 := hABTwo")&&has("have hLowLastThree : carry A (N-3)=1 := hABThree")&&has("have hLowLastFour : carry A (N-4)=1 := hABFour"),"Retained reflected2/3/4 become exact low counterparts.");
  mark("25-mirrored-back-carries",["[backCarry,hBOne] using hALowOne","[backCarry,hBThree] using hALowThree","[backCarry,hBFour] using hALowFour"].every(has),"Existing low1/3/4 become exact reflected counterparts.");
  mark("26-both-phases",has("rcases hPhases with hSix | hFifteen")&&has("hMirrorOne.trans hSix.1")&&has("hMirrorOne.trans hFifteen.1"),"Both6/15 phases retained with matching coefficients.");
  mark("27-phase-correlation",has("hSix.2.1,hSix.2.2,hSix.2.2")&&has("[backCarry,hBTwo] using hSix.2.1")&&has("hFifteen.2.2,hFifteen.2.2")&&has("[backCarry,hBTwo] using hFifteen.2.1"),"Four original/mirrored phase carry positions remain correlated.");
  mark("28-public-assembly",!/(?:^|\n)\s*(?:omega|simp_all|aesop|decide|native_decide)\b/.test(n.proof),"No public scalar solver.");
  mark("29-full-eight-audit",a.includes("example"+n.args+" :\n"+n.result+" :=\n  "+nn+" t ell W d e g hCommon hK3"),"Whole unspecialized imported full8 result.");
  const extra="\n    (p : Nat→Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)\n    (hEleven : columnSum g W 0=11)\n    (hcU : carry (columnSum p L) L=0)\n    (hcT : carry (T (columnSum p L) L) L=0)\n    (hcR : carry (R (columnSum p L) L) L=0)\n    (hZero : columnSum g W 1=0)\n    (hGTen : columnSum g W 2=10)";
  const selected=tail.slice(tail.indexOf("       ∃ (a : Nat→Nat)"));
  mark("30-full-seventeen-audit",a.includes("example"+n.args+extra+" :\n"+selected+" :=\n  ("+nn+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero hGTen"),"Full17 exact selected existential and ordered call.");
  mark("31-query-and-no-admission",(a.match(/^example/gm)||[]).length===2&&a.includes("#print axioms "+m.audit.public_axiom_query)&&!(/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom /m.test(s)),"Exact public axiom query; no admission syntax.");
  const first=json("first_complete");
  mark("32-frozen-first-pair",first.source.body===s&&first.audit.body===a&&first.exact_change.comparison_dispatches===0,"Pair saved before comparison.");
  mark("33-pending-history",first.core.author_packet==="PENDING_AT_FIRST_COMPLETE"&&I.core_status_at_input_freeze.author_packet==="PENDING","Historical pending labels stay literal; late closure separate.");
  mark("34-forward-creation",iv.pairs.every(x=>{let t=iv.pool[x.before.computed_git_blob].body;for(const z of x.stages){if(t.slice(z.position,z.position+z.removed.length)!==z.removed)return false;t=t.slice(0,z.position)+z.inserted+t.slice(z.position+z.removed.length);}return t===iv.pool[x.after.computed_git_blob].body;}),"Both complete forward source/audit constructions.");
  mark("35-reverse-creation",iv.pairs.every(x=>{let t=iv.pool[x.after.computed_git_blob].body;for(const z of [...x.stages].reverse()){if(t.slice(z.position,z.position+z.inserted.length)!==z.inserted)return false;t=t.slice(0,z.position)+z.removed+t.slice(z.position+z.inserted.length);}return t===iv.pool[x.before.computed_git_blob].body;}),"Both complete reverse constructions.");
  mark("36-manual-and-arity",json("manual").topics.length===14&&m.arities.public===8&&m.arities.selected_application===17&&m.retention.midpoint_fields===42,"Fourteen manual topics, exact8/17/42 boundaries.");
  mark("37-working-history",json("history").working_argument.record.computed_git_blob==="7ec94a31f2ad2f68a4bd9a1f31081f61c635222d"&&json("history").events.some(x=>x.kind==="ROOT_PROPOSAL"),"Actual paused argument and private-API qualification preserved.");
  return {schema:"p196-seven-midpoint-fringe-source-result-v1",status:obs.every(x=>x.status==="PASS")?"PASS_SOURCE_COMPARISON_ONLY":"FAIL_SOURCE_COMPARISON",observations:obs,pass:obs.filter(x=>x.status==="PASS").length,fail:obs.filter(x=>x.status==="FAIL").length,complete:true,selected:I.selected,qualification:"Source/API comparison only; not Lean or native verification."};
 } catch(e) {return {schema:"p196-seven-midpoint-fringe-source-result-v1",status:"ERROR",observations:obs,pass:obs.filter(x=>x.status==="PASS").length,fail:obs.filter(x=>x.status==="FAIL").length,complete:false,error:String(e?.stack||e),selected:I.selected};}
}
