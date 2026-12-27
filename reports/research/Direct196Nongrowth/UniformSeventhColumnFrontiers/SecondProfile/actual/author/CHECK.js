"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
const P=new Function(input.parser+";return{decl,compact,prop,spine,afterArrows,trimComments};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[];function check(name,ok,detail=null){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
for(const[k,s]of Object.entries(input.bodies))check("complete pin "+k,JSON.stringify(pin(s))===JSON.stringify(input.pins[k]));
const old=P.decl(input.bodies.parent_source,"theorem actual196_older_third_four_nongrowing_history"),oa=P.decl(input.bodies.parent_audit,"example");
const d=P.decl(input.bodies.source,"theorem actual196_older_third_second_profile_fifteen_excluded"),a=P.decl(input.bodies.audit,"example");
check("whole original24 source domain exact",d.domain===old.domain&&d.names.length===24);
check("expanded24 audit domain exact",a.domain===oa.domain&&P.compact(a.domain)===P.compact(d.domain));
const nr=P.prop(d.result),ar=P.prop(a.result),oldR=P.spine(P.prop(old.result))[1].raw,oldAR=P.spine(P.prop(oa.result))[1].raw;
check("whole source parent retained literal",d.result.startsWith("("+old.result+") ∧\n"));
check("whole expanded audit parent retained literal",a.result.startsWith("("+oa.result+") ∧\n"));
check("source parent is exact left conjunct",P.compact(nr.left.raw)===P.compact(P.prop(old.result).raw));
check("audit parent is exact left conjunct",P.compact(ar.left.raw)===P.compact(P.prop(oa.result).raw));
const tail="N = T+1 ∧ L = T+5)",replacement="N = T+1 ∧ L = T+5 ∧\n                  (wordPrefix (columnSum m N) 6 = [10,11,8,5,6,15] →\n                    columnSum f U 5 = 6))";
check("one anchored source right-tail",oldR.endsWith(tail));
check("one anchored expanded right-tail",oldAR.endsWith(tail));
const newR=oldR.slice(0,-tail.length)+replacement,newAR=oldAR.slice(0,-tail.length)+replacement;
check("complete source strengthening exact",P.compact(nr.right.raw)===P.compact(newR));
check("complete audit strengthening exact",P.compact(ar.right.raw)===P.compact(newAR));
check("source inverse exact",newR.slice(0,-replacement.length)+tail===oldR);
check("audit inverse exact",newAR.slice(0,-replacement.length)+tail===oldAR);
function exists(n,out=[]){if(n.kind==="exists"){out.push(n.binders);exists(n.body,out);}else if(n.left){exists(n.left,out);exists(n.right,out);}else if(n.body)exists(n.body,out);return out;}
check("SAME ordered witness binders unchanged",JSON.stringify(exists(P.prop(oldR)))===JSON.stringify(exists(P.prop(newR))),exists(P.prop(newR)));
check("no new caller prefix/current-six assumption",d.domain===old.domain&&!d.domain.includes("14]"));
check("guard stays inside retained M1=11/X record",newR.includes("(columnSum m N 1 = 11 →")&&newR.endsWith(replacement));
check("source has one public theorem",(input.bodies.source.match(/^theorem /gm)||[]).length===1);
check("audit has one expanded example",(input.bodies.audit.match(/^example /gm)||[]).length===1);
check("exact two literal imports",(input.bodies.source.match(/^import .+$/gm)||[]).join("\n")==="import P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory\nimport P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion");
for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("strict option "+opt,input.bodies.source.includes("set_option "+opt)&&input.bodies.audit.includes("set_option "+opt));
for(const scope of ["DecimalZeroGap","OverflowCarryNormalization","ActualElevenOlderThirdFourNongrowingHistory"])check("source/audit lexical scope "+scope,input.bodies.source.includes(scope)&&input.bodies.audit.includes(scope));
check("no proof holes/new axioms/native evaluation",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(P.trimComments(input.bodies.source).replace(/#print axioms[^\n]*/g,"")));
check("full audit directly applies same24",P.compact(a.body)===P.compact("by exact "+input.module+"."+input.endpoint+" "+d.names.join(" ")));
const sourceBuilt=input.fragments.prelude+input.fragments.helpers+"\ntheorem "+input.endpoint+"\n    "+old.domain+" :\n    ("+old.result+") ∧\n    ("+newR+") := "+input.fragments.body1+input.fragments.body2+"\n#print axioms "+input.endpoint+"\nend "+input.module+"\n";
check("complete source constructor exact",sourceBuilt===input.bodies.source);
const auditHeader=input.fragments.prelude.slice(input.fragments.prelude.indexOf("open DecimalDigits")).replace(/\n$/,"");
const auditBuilt="import "+input.module+"\n"+auditHeader+"\n\nexample "+oa.domain+" :\n("+oa.result+") ∧\n    ("+newAR+") := by\n  exact "+input.module+"."+input.endpoint+" "+oa.names.join(" ")+"\n\n#print axioms "+input.module+"."+input.endpoint+"\n";
check("complete expanded audit constructor exact",auditBuilt===input.bodies.audit);
check("canonical map helper exact saved body",input.fragments.helpers.startsWith(input.bodies.canonical_helper));
for(const api of ["representation_next","canonical_admissible","outer_small_no_overflow","numeric196_width_bounds"])check("Foundation API "+api,input.bodies.foundation.includes("theorem "+api));
check("canonical uniqueness public API",input.bodies.canonical_api.includes("theorem canonical_columns_agree"));
check("same canonical map exact hrep direction",input.bodies.canonical_helper.includes("(hrep i (by omega)).symm.trans (hcols i (by omega))"));
check("both exact adjacent time identities",d.body.includes("t-7+1=t-6")&&d.body.includes("t-6+1=t-5"));
check("actual width-bound age derivation retained",d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&d.body.includes("have ht27 : 27 ≤ t := by omega"));
for(const relation of ["hXWAt","hWVAt","hVSAt","hSMAt","hMKAt","hKJAt","hJCAt"])check("same actual relation "+relation,d.body.includes("have "+relation));
for(const relation of ["have hP : P=N","have hR : R=N","have hQ : Q=N","have hJN : J=N+1","have hCN : C=N+1"])check("actual width alignment "+relation,d.body.includes(relation));
for(const row of ["X","W","V","S","M","K","J","C"])check("canonical admissibility "+row,d.body.includes("have hAdm"+row+" := NormalizationBridge.canonical_admissible"));
check("C clock derived from actual head4",d.body.includes("have hC0 : columnSum c C 0=4")&&d.body.includes("NormalizationBridge.outer_small_no_overflow"));
check("F6 arm returns unchanged",d.body.includes("rcases hFCases with hSix | hFifteen\n  · exact hSix.1"));
check("F15 arm uses actual contradiction",d.body.includes("exact False.elim hImpossible"));
function tokens(s){const out=[];let p=0,b=0,start=-1;for(let i=0;i<s.length;i++){const c=s[i];if(/\s/.test(c)&&p===0&&b===0){if(start>=0){out.push(s.slice(start,i));start=-1;}continue;}if(start<0)start=i;if(c==="(")p++;if(c===")")p--;if(c==="[")b++;if(c==="]")b--;}if(start>=0)out.push(s.slice(start));if(p||b)throw Error("call grouping");return out;}
const marker="OlderThirdSecondProfileSeventhExclusion.physical_second_profile_fifteen_impossible",at=d.body.indexOf(marker),end=d.body.indexOf("\n    exact False.elim",at),args=tokens(d.body.slice(at+marker.length,end).trim());
const pd=P.decl(input.bodies.physical_source,"theorem physical_second_profile_fifteen_impossible");
check("entire physical44 call arity",args.length===44&&pd.names.length===44,args);
check("actual row functions are SAME",args.slice(0,10).join("|")==="(columnSum x T)|(columnSum w Q)|(columnSum v R)|(columnSum s P)|(columnSum m N)|(columnSum k K)|(columnSum j J)|(columnSum c C)|T|N");
check("room comes from retained13",args[19]==="(by omega)"&&d.body.includes("hN13"));
check("same no-M-back6 supplier",!pd.domain.includes("(hMBack"));
check("complete seven pointwise maps supplied",args.slice(28,35).join(" ")==="hXWAt hWVAt hVSAt hSMAt hMKAt hKJAt hJCAt");
check("all same prefix records supplied",args.slice(35,43).join(" ")==="hX5 hWPrefix hVPrefix hSPrefix hMPrefix hK6 hJ6 hC6");
function listDef(source,name){const m=new RegExp("^def "+name+"[^\\n]* := (.*)$","m").exec(source);if(!m)throw Error(name);return JSON.parse(m[1].replace(/\(/g,"[").replace(/\)/g,"]"));}
const quads=listDef(input.bodies.w_source,"fiveQuadruples"),pairs=listDef(input.bodies.parent_source,"remainingPairs");
const target=[10,11,8,5,6,15],wantS=[5,5,14,2,3,7],wantV=[2,12,16,10,11,3],wantW=[1,6,8,5,5,11];
const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
const hits=quads.filter(q=>eq(q[0],target));
check("complete shared five-quadruple list",quads.length===5);
check("exact second quadruple restriction",hits.length===1&&eq(hits[0].slice(1),[wantS,wantV,wantW]),hits);
const xp=pairs.filter(p=>eq(p[0],wantW));
check("complete shared28-pair list",pairs.length===28);
check("all eight SAME X choices retained",xp.length===8&&xp.every(p=>p[1][5]===8||p[1][5]===17),xp);
check("both X5 boundaries retained",xp.some(p=>p[1][5]===8)&&xp.some(p=>p[1][5]===17));
check("literal prefix extension leaves sixth correlations",d.body.includes("[1,3,10,13,11] 12 hKPrefix hK5")&&d.body.includes("[2,7,1,8,4] 6 hJPrefix hJ5")&&d.body.includes("[4,14,2,16,8] 13 hThird hC5"));
check("physical70+18 report bound",JSON.parse(input.bodies.physical_report).check_count===70&&JSON.parse(input.bodies.physical_report).finding_count===18);
const findings=[
"The entire original24 domain is identical, including the five-coefficient current premise and r range.",
"The whole previous NG result remains the literal left conjunct.",
"The strengthened right branch preserves the SAME ordered J/K/M/S/V/W/X witnesses and every old field.",
"The new implication is appended only inside the old M1=11 and SAME-X record.",
"No F5 or M-back6 premise is added; the retained F5=6/15 split is consumed internally.",
"The F5=6 branch returns its original proof unchanged.",
"The F5=15 branch obtains the exact second W/V/S profiles from the existing fiveQuadruples record.",
"The existing28 W/X table supplies all eight X alternatives, retaining both X5=8 and17.",
"Actual row widths are aligned from the old clock records rather than new equalities.",
"Two canonical successor maps for K-to-J and J-to-C reuse the parent's representation-next/canonical-uniqueness argument.",
"Retained L>=17 and the accepted numeric width bound derive t>=27, so both truncated time additions are legitimate.",
"Actual admissibility of all eight folded rows comes from their retained canonical witnesses.",
"C's zero clock follows from its actual head4 and the accepted outer-small theorem.",
"Every44 physical argument is supplied; its uniform room follows from the retained N>=13.",
"The full expanded audit preserves the entire earlier expanded parent and its expanded SAME-X record.",
"The initial source-level-alias audit draft is disclosed; the final expanded audit is authoritative and the source is unchanged.",
"Source-review and DATA corroboration do not constitute Lean/native acceptance.",
"Group0 and the surviving second-profile F5=6 arm remain available for subsequent work."
];
return{schema:"actual-second-profile-fifteen-author-v1",status:"SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,findings,finding_count:findings.length,pins:input.pins,physical_call:{arity:44,names:pd.names,arguments:args},same_witnesses:exists(P.prop(newR)),finite_reuse:{quads:hits,x_pairs:xp},history:input.history};
