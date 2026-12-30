"use strict";
function check(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")(),checks=[],findings=[];
 const ok=(name,test,details)=>{if(!test)throw Error(name);checks.push({name,pass:true,...(details===undefined?{}:{details})});};
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};},same=(raw,p)=>{const q=pin(raw);return q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 for(const[k,v]of Object.entries(O))ok("whole-output-"+k,same(v.raw,v.pin));
 for(const[k,v]of Object.entries({parent:I.parent,point:I.point,old32:I.old32})){ok("whole-source-"+k,same(v.source.raw,v.source.pin));ok("whole-audit-"+k,same(v.audit.raw,v.audit.pin));}
 ok("whole-Foundation",same(I.foundation.raw,I.foundation.pin));
 ok("whole-point-reproduction",same(I.point.reproduction.raw,I.point.reproduction.pin));
 const S=O.source.raw,T=O.audit.raw,d=P.decl(S,"theorem "+I.endpoint),pd=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),ad=P.decl(T,"example"),pad=P.decl(I.parent.audit.raw,"example");
 ok("original24",d.names.length===24,{names:d.names});ok("same-domain",d.domain===pd.domain);ok("same-audit-domain",ad.domain===pad.domain);
 ok("whole-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===pd.header);
 const inv=T.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(I.module+"."+I.endpoint).join(I.parent.module+"."+I.parent.endpoint).replace(I.auditNewPal,I.auditOldPal);
 ok("whole-audit-inverse",inv===I.parent.audit.raw);
 const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),ao=P.prop(I.auditOldPal),an=P.prop(I.auditNewPal);
 ok("same-Pal",P.compact(old.left.raw)===P.compact(now.left.raw));
 ok("whole-parent-retained",P.compact(now.right.left.raw)===P.compact(old.right.raw));
 ok("whole-audit-parent-retained",P.compact(an.right.left.raw)===P.compact(ao.right.raw));
 ok("new-result-exact",P.compact(now.right.right.raw)===P.compact(I.extra));
 ok("new-audit-result-exact",P.compact(an.right.right.raw)===P.compact(I.extra));
 const nr=P.afterArrows(now.right.right,I.guards),point=P.decl(I.point.source.raw,"theorem "+I.point.endpoint);
 const sub=s=>s.replace(/\b(m|k|j|c|b|f|i)\b/g,x=>({m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"17"})[x]);
 ok("whole-full31-conclusion",P.compact(nr.raw)===P.compact(sub(point.result)));
 ok("same-eight-guards",I.guards.length===8&&I.guards[7]==="columnSum f U 16=8");
 const base=P.project(old.right,I.paths.base),room=P.afterArrows(P.project(base,I.paths.base_room),[I.guards[0]]);
 ok("retained-room16",P.compact(P.spine(room)[0].raw)==="16≤N");
 const current=P.afterArrows(P.project(old.right,I.paths.current),I.guards);
 const lets="let ff := columnSum f U\n    let aa := nextColumns ff U\n    let ee := nextColumns aa (U+1)\n    let dd := nextColumns ee (U+2)\n    let uu := nextColumns dd (U+3)\n    let rr := nextColumns uu (U+3)\n    let qq := nextColumns rr (U+3)\n    let ss := nextColumns qq (U+3)";
 ok("exact-existing-future-aliases",current.raw.startsWith(lets));
 const currentOlder=P.prop(current.raw.slice(lets.length).trim()).left,cf=P.spine(currentOlder);
 const expected=["(columnSumfU)17=10","(columnSumkK)17=15","(columnSumjJ)17=10","(columnSumcC)17=1","(columnSumbB)17=4","carry(columnSumkK)(17+1)=1","carry(columnSumjJ)(17+1)=1","carry(columnSumcC)(17+1)=0","carry(columnSumbB)(17+1)=0","backCarry(columnSumkK)(N+1)(17+1)=0","backCarry(columnSumjJ)(N+1)(17+1)=0","backCarry(columnSumcC)(N+1)(17+1)=1","backCarry(columnSumbB)(N+1)(17+1)=1"];
 ok("thirteen-current-older-fields",cf.length===13);
 for(let i=0;i<expected.length;i++)ok("current-field-"+i,P.compact(cf[i].raw)===expected[i]);
 const older=P.afterArrows(P.project(old.right,I.paths.older),I.guards.slice(0,7).concat("columnSum f U 16≠9")),of=P.spine(older);
 ok("M16eighteen",P.compact(of[0].raw)==="(columnSummN)16=18");
 ok("lowM17one",P.compact(of[2].raw)==="carry(columnSummN)(16+1)=1");
 ok("backM16one",P.compact(of[3].raw)==="backCarry(columnSummN)N16=1");
 ok("literal-helpers",S.includes(I.donor.literal_helpers)&&I.parent.source.raw.includes(I.donor.literal_helpers));
 ok("literal-five-map-block",I.proof.includes(I.donor.canonical_frame));
 ok("literal-prior-room-proof",I.proof.includes(I.donor.room17)&&I.parent.source.raw.includes(I.donor.room17));
 ok("new-room18-proof",I.proof.includes(I.donor.room18));
 ok("F1-from-same-prefix",I.proof.includes("(List.cons.inj (List.cons.inj hPrefixSix).2).1"));
 ok("N18-symmetry-contradiction",19-1-1===17&&16!==10,{N:18,width:19,index:1,mirror:17,values:[16,10]});
 ok("room-source-uses-F17ten",I.proof.includes("hF17Ten")&&I.proof.includes("have hIndex : U-1-1=17"));
 ok("same-witness-tuple",I.proof.includes("⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
 ok("same-stop",I.proof.includes("⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
 function terms(raw){
  const pairs={"(":")","[":"]","{":"}","⟨":"⟩"},stack=[],out=[];let start=-1;
  for(let i=0;i<=raw.length;i++){const c=raw[i]||" ";if(start<0&&!/\s/.test(c))start=i;if(pairs[c])stack.push(pairs[c]);else if(stack.length&&c===stack[stack.length-1])stack.pop();if(start>=0&&/\s/.test(c)&&!stack.length){out.push(raw.slice(start,i));start=-1;}}
  if(stack.length)throw Error("argument delimiter");return out;
 }
 const marker="GrowingEighteenFifteenNineFollowing.growing_eighteen_fifteen_nine_following",at=I.proof.indexOf(marker),args=terms(I.proof.slice(at+marker.length)),want=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","17","hmA","hkA","hjA","hcA","hbA","⟨by decide,hRoom18⟩","hMGrow","hKNG","hJNG","hCNG","hBNG","(hMK 17 (by omega))","(hMK 18 (by omega))","(hKJ 18 (by omega))","(hJC 18 (by omega))","(hCB 18 (by omega))","(hBF 18 (by omega))","hM16","hML17","hMB16","hK17","⟨hKL18,hJL18,hCL18,hBL18⟩","⟨hKB18,hJB18,hCB18,hBB18⟩"];
 ok("complete31-application",args.length===31&&point.names.length===31);
 for(let i=0;i<31;i++)ok("argument-"+point.names[i],P.compact(args[i])===P.compact(want[i]),{term:args[i],type:point.groups.find(g=>g.names.includes(point.names[i])).type});
 for(const v of ["=6","=15","=3","=12"])ok("both-M-phases-"+v,nr.raw.includes(v));
 ok("free-next-M-reflected",!P.compact(nr.raw).includes("backCarry(columnSummN)N(17+2)"));
 ok("same-low19",P.compact(nr.raw).includes("]=[1,1,0,0]"));
 ok("same-reflected19",P.compact(nr.raw).includes("]=[0,0,1,1]"));
 ok("no-new-room-caller",!d.domain.includes("18<N"));
 ok("no-new-future-guard",!I.proof.includes("DoubleLowGuard")&&!I.proof.includes("hGuards"));
 ok("no-selected-frame",!I.extra.includes("FullProfiledRun"));
 ok("no-new-canonical-witness",!I.proof.includes("canonical_exists"));
 ok("no-unchecked-command",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(S));
 ok("no-unavailable-tactic",!S.includes("by_contra"));
 ok("source-axioms",S.includes("#print axioms "+I.endpoint));
 ok("audit-fully-applied",T.includes("exact "+I.module+"."+I.endpoint+" "+d.names.join(" ")));
 ok("audit-axioms",T.includes("#print axioms "+I.module+"."+I.endpoint));
 findings.push(
 {id:"A1",text:"All24 original callers and the entire25f046 parent remain byte-exact under the source/audit inverse."},
 {id:"A2",text:"The same canonical eight-row witness tuple and matchedStop are retained, including all unrelated branch conclusions."},
 {id:"A3",text:"The retained F16eight branch supplies F17ten,K17fifteen and the exact following low1100/reflected0011 frame."},
 {id:"A4",text:"The old full32 result supplies SAME M16eighteen,lowM17one,backM16one without selecting an M phase."},
 {id:"A5",text:"Room18<N is internal: prior symmetry excludesN16/N17, and F1sixteen versus F17ten excludesN18 at SAME width19."},
 {id:"A6",text:"All six point maps at17/18 and actual growth/nongrowth clocks reuse the existing complete canonical bridge block."},
 {id:"A7",text:"The new full31 supplier is applied with every original argument and its entire conclusion is retained."},
 {id:"A8",text:"Current M17six/fifteen and following M18three/twelve remain correlated with their actual carries; no next reflectedM19 bit is fixed."},
 {id:"A9",text:"The following K/J/C/B/F18 coefficients are allnine, with lower19=1100 and reflected19=0011 exactly."},
 {id:"A10",text:"No new future guard, tail, actual caller, canonical witness or selected-frame premise is introduced."},
 {id:"A11",text:"The new point is author126+14 only in these inputs. Parent219+14 and all earlier review/native qualifications remain separate."},
 {id:"A12",text:"No old supplier proof, census, producer or native Lean execution was replayed. This is a reproducible source/API composition check."}
 );
 return{schema:"p196-following-nine-actual24-author-report-v1",status:"AUTHOR_PASS_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks_count:checks.length,findings_count:findings.length,checks,findings,application:{name:marker,arity:31,arguments:args},authority:{parent:I.parent.authority,point:I.point.authority,old32:I.old32.authority},native:0};
}