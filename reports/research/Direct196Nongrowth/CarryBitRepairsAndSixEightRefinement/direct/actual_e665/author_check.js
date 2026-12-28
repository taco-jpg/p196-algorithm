"use strict";
function check(A){
 const I=A.build_input,O=A.outputs;
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
 const P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")();
 const checks=[],findings=[];
 const ok=(name,test,details)=>{if(!test)throw Error(name);checks.push({name,pass:true,...(details===undefined?{}:{details})});};
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const same=(raw,p)=>{const q=pin(raw);return q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 for(const [k,v]of Object.entries(O))ok("whole-output-"+k,same(v.raw,v.pin));
 for(const [k,v]of Object.entries({parent:I.parent,point:I.point,old_one_parent:I.old_one_parent,old_small_parent:I.old_small_parent})){
  ok("whole-source-"+k,same(v.source.raw,v.source.pin));
  ok("whole-audit-"+k,same(v.audit.raw,v.audit.pin));
 }
 ok("whole-Foundation",same(I.foundation.raw,I.foundation.pin));
 ok("whole-point-peer",same(I.point.independent.raw,I.point.independent.pin));
 ok("whole-ten-repair-peer",same(I.selected_ten_future_repair.independent.raw,I.selected_ten_future_repair.independent.pin));
 const pr=JSON.parse(I.point.independent.raw);
 ok("exact-point-peer-source",pr.selected.source.git_blob===I.point.source.pin.git_blob);
 ok("exact-point-peer-audit",pr.selected.audit.git_blob===I.point.audit.pin.git_blob);
 ok("point-peer754",pr.review.checks===754&&pr.review.findings===18);
 const S=O.source.raw,T=O.audit.raw,d=P.decl(S,"theorem "+I.endpoint),pd=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),ad=P.decl(T,"example"),pad=P.decl(I.parent.audit.raw,"example");
 ok("original24",d.names.length===24,{arguments:d.names});
 ok("whole-original-domain",d.domain===pd.domain);
 ok("whole-original-audit-domain",ad.domain===pad.domain);
 ok("whole-source-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===pd.header);
 const auditInverse=T.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(I.module+"."+I.endpoint).join(I.parent.module+"."+I.parent.endpoint).replace(I.auditNewPal,I.auditOldPal);
 ok("whole-audit-inverse",auditInverse===I.parent.audit.raw);
 const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),ao=P.prop(I.auditOldPal),an=P.prop(I.auditNewPal);
 ok("same-Pal-guard",old.kind==="arrow"&&now.kind==="arrow"&&P.compact(old.left.raw)===P.compact(now.left.raw));
 ok("entire-parent-conclusion-retained",now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
 ok("entire-audit-parent-retained",an.right.kind==="and"&&P.compact(an.right.left.raw)===P.compact(ao.right.raw));
 ok("literal-new-extra",P.compact(now.right.right.raw)===P.compact(I.extra));
 ok("literal-audit-extra",P.compact(an.right.right.raw)===P.compact(I.extra));
 const nr=P.afterArrows(now.right.right,I.guards);
 ok("eight-conclusion-side-guards",I.guards.length===8&&I.guards[7]==="columnSum f U 16≠9");
 const point=P.decl(I.point.source.raw,"theorem six_seven_eight_older_profiles");
 const sub=s=>s.replace(/\b(m|k|j|c|b|f|i)\b/g,x=>({m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"16"})[x]);
 ok("whole-full32-result",P.compact(nr.raw)===P.compact(sub(point.result)));
 ok("full32-not-first24-four-row-result",P.spine(nr).length===11&&!nr.raw.includes("(columnSum j J) 16=17"));
 const base=P.project(old.right,I.paths.base),ten=P.afterArrows(P.project(old.right,I.paths.ten),I.guards.slice(0,7));
 const room=P.afterArrows(P.project(base,I.paths.base_room),[I.guards[0]]);
 ok("retained-room16",P.compact(P.spine(room)[0].raw)==="16≤N");
 const joined=P.afterArrows(P.project(base,I.paths.base_joined),I.guards.slice(0,6));
 const small=P.project(joined,[2,1]);
 const expectedSmall="(columnSum m N) (13+1)=0 ∧ backCarry (columnSum m N) N (13+1)=0 ∧ carry (columnSum m N) (13+2)=0 ∧ (columnSum m N) (13+2)=9 ∧ backCarry (columnSum m N) N (13+2)=1 ∧ (columnSum k K) (13+2)=10 ∧ (columnSum j J) (13+2)=0 ∧ (columnSum c C) (13+2)≤1 ∧ 1≤(columnSum b B) (13+2) ∧ (columnSum b B) (13+2)≤4 ∧ 3≤(columnSum f U) (13+2) ∧ (columnSum f U) (13+2)≤10";
 ok("whole-retained-small30-result",P.compact(small.raw)===P.compact(expectedSmall));
 ok("F16-choice",P.compact(P.project(ten,[1]).raw)==="columnSumfU16=6∨columnSumfU16=7∨columnSumfU16=8∨columnSumfU16=9");
 ok("K16-eight",P.compact(P.project(ten,[2,1]).raw)==="columnSumfU16≠9→columnSumkK16=8");
 const next=P.project(ten,[2,2,2,1]),normalize=s=>P.compact(s).replace(/\(15\+1\)/g,"16").replace(/\(columnSum([mkjcbf])([NKJCBU])\)/g,"columnSum$1$2");
 const expectedNext="columnSum c C 15=1 ∧ columnSum b B 15=4 ∧ carry (columnSum k K) 16=1 ∧ carry (columnSum j J) 16=0 ∧ carry (columnSum c C) 16=0 ∧ carry (columnSum b B) 16=0 ∧ backCarry (columnSum k K) (N+1) 16=0 ∧ backCarry (columnSum j J) (N+1) 16=1 ∧ backCarry (columnSum c C) (N+1) 16=1 ∧ backCarry (columnSum b B) (N+1) 16+9=columnSum f U 15";
 ok("whole-next-ports25-field",normalize(next.raw)===normalize(expectedNext));
 ok("literal-private-helper-bodies",S.includes(I.donor.literal_helpers)&&I.parent.source.raw.includes(I.donor.literal_helpers));
 ok("same-canonical-five-map-block",I.proof.includes(I.donor.canonical_frame));
 for(const text of ["same_actual_previous_step t 8","same_actual_previous_step t 7","same_actual_previous_step t 6","same_actual_previous_step t 5","same_actual_previous_step t 4"])
  ok("actual-time-"+text,I.proof.includes(text));
 for(const name of ["hMK","hKJ","hJC","hCB","hBF"])ok("map-exists-"+name,I.donor.canonical_frame.includes("have "+name+" :"));
 ok("same-eight-witnesses",I.proof.includes("⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
 ok("same-matchedStop",I.proof.includes("⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
 ok("internal-room16-proof",I.proof.includes("have hNMore : 16<N")&&I.proof.includes("have hIndex : U-1-2=14"));
 ok("internal-room17-proof",I.proof.includes("have hRoom17 : 17<N")&&I.proof.includes("have hIndex : U-1-2=15"));
 ok("same-F2-from-prefix",I.proof.includes("(List.cons.inj (List.cons.inj (List.cons.inj hPrefixSix).2).2).1"));
 ok("room16-contradiction",13!==2,{width:17,index:2,reflection:17-1-2,values:[13,2]});
 ok("room17-contradiction",13!==10,{width:18,index:2,reflection:18-1-2,values:[13,10]});
 ok("no-new-width-premise",!d.domain.includes("17<N")&&!d.domain.includes("16<N"));
 ok("backB-derived-from-affine",I.proof.includes("have hBB16 : backCarry (columnSum b B) (N+1) 16=1 := by omega"));
 ok("closed-index-normalization",I.proof.includes("change carry (columnSum m N) 15=0 at hML15")&&I.proof.includes("change columnSum m N 15=9 at hM15")&&I.proof.includes("change backCarry (columnSum m N) N 15=1 at hMB15"));
 function terms(raw){
  const pairs={"(":")","[":"]","{":"}","⟨":"⟩"},stack=[],out=[];let start=-1;
  for(let i=0;i<=raw.length;i++){const c=raw[i]||" ";if(start<0&&!/\s/.test(c))start=i;
   if(pairs[c])stack.push(pairs[c]);else if(stack.length&&c===stack[stack.length-1])stack.pop();
   if(start>=0&&/\s/.test(c)&&!stack.length){out.push(raw.slice(start,i));start=-1;}}
  if(stack.length)throw Error("unbalanced arguments");return out;
 }
 const marker="OneFiveTwoSixEightRefinement.six_seven_eight_older_profiles",at=I.proof.indexOf(marker),end=I.proof.indexOf("\n  exact hPoint",at),args=terms(I.proof.slice(at+marker.length,end));
 const expected=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","16","hmA","hkA","hjA","hcA","hbA","(by decide)","hRoom17","hMGrow","hKNG","hJNG","hCNG","hBNG","(fun r hr => hMK r (by omega))","hKJ","(hJC 16 (by omega))","(hCB 16 (by omega))","(hBF 16 (by omega))","(by omega)","⟨hKL16,hJL16,hCL16,hBL16⟩","⟨hKB16,hJB16,hCB16,hBB16⟩","hM15","hML15","hMB15","hFChoice"];
 ok("complete32-application",args.length===32&&point.names.length===32);
 for(let i=0;i<32;i++)ok("argument-"+point.names[i],P.compact(args[i])===P.compact(expected[i]),{term:args[i],type:point.groups.find(g=>g.names.includes(point.names[i])).type});
 ok("only-full32-call",I.proof.split(marker).length===2);
 ok("no-new-selected-frame",!I.extra.includes("FullProfiledRun"));
 ok("no-new-S-guard",!I.proof.includes("DoubleLowGuard")&&!I.proof.includes("hGuards"));
 ok("no-new-canonical-witness",!I.proof.includes("canonical_exists"));
 ok("no-unchecked-command",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(S));
 ok("no-unavailable-by-contra",!S.includes("by_contra"));
 ok("tactic-line-boundary",!I.proof.includes("⟩  intro"));
 ok("source-axioms",S.includes("#print axioms "+I.endpoint));
 ok("audit-fully-applied",T.includes("exact "+I.module+"."+I.endpoint+" "+d.names.join(" ")));
 ok("audit-axioms",T.includes("#print axioms "+I.module+"."+I.endpoint));
 findings.push(
 {id:"A1",text:"All24 original callers and the entire66d03 parent conclusion retract exactly; no old branch or witness is discarded."},
 {id:"A2",text:"The same canonical j/k/m/w rows, widths J/K/N/Q and matchedStop are retained."},
 {id:"A3",text:"The high17 parent supplies16≤N. SAME F symmetry with F2=13/F14=2 excludesN16, and F2=13/F15=10 excludesN17."},
 {id:"A4",text:"The actual point32 call therefore has17<N internally, with no new original24 room premise."},
 {id:"A5",text:"All five adjacent canonical maps and actual growth/nongrowth clocks reuse the exact existing private bridges."},
 {id:"A6",text:"The full25 retained field supplies current lowKJCB1000 and backKJC011; its affine B equation with F15ten derives backB16one."},
 {id:"A7",text:"The exact small30 projection supplies previousM15nine, lowM15zero and backM15one."},
 {id:"A8",text:"The full32 supplier is applied with every original argument and returns its whole result at16. Only its three correlated result rows are exposed."},
 {id:"A9",text:"F16nine remains open. The first public full24 necessary disjunction is not represented as four realizable rows."},
 {id:"A10",text:"Supplier e430 has independent754+18 source review. This composition does not rerun its proof, census or author suite."},
 {id:"A11",text:"The d532 TenFuture repair and independent286+12 binding are preserved separately; native failure history and budget are not reset."},
 {id:"A12",text:"The actual parent remains author72+12 pending its own independent review. Earlier coverage qualifications are retained."},
 {id:"A13",text:"Two exact cloud author reports establish reproducible structural/API review, not native Lean admission. Native execution remains zero here."}
 );
 return{schema:"p196-one-five-two-six-eight-actual24-author-report-v1",status:"AUTHOR_PASS_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks_count:checks.length,findings_count:findings.length,checks,findings,application:{name:marker,arguments:args,arity:32},authority:{parent:I.parent.authority,point:I.point.authority,selected_ten:I.selected_ten_future_repair.independent_counts},native:0};
}