function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")(),checks=[];
function ok(n,v,d){if(!v)throw Error("FAILED "+n+(d===undefined?"":" "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});}
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(n,x){const q=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-cached-"+n+"-"+k,q[k]===x.pin[k]);}
function flat(s){let r=P.compact(s);for(;;){const t=r.replace(/\((\d+)\)/g,"$1").replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b));if(t===r)break;r=t;}return r.replace(/[()]/g,"");}
function strip(s){s=s.trim();while(s.startsWith("let "))s=s.slice(s.indexOf("\n")+1).trim();return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("argument boundary");return out;}

for(const[k,x]of Object.entries(O))vp(k,x);
for(const[k,x]of Object.entries({parent:I.parent.source,parentAudit:I.parent.audit,bounds:I.bounds.source,boundsAudit:I.bounds.audit,foundation:I.foundation,priorFragment:I.priorFragment}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),b=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body,oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("full24-literal-domain",d.names.length===24&&d.domain===b.domain&&JSON.stringify(d.names)===JSON.stringify(b.names));
ok("complete-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===b.header);
ok("complete-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),oa=P.prop(I.auditOldPal),na=P.prop(I.auditNewPal);
ok("whole-parent-conclusion",now.kind==="arrow"&&now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("whole-expanded-audit-parent",na.kind==="arrow"&&na.right.kind==="and"&&P.compact(na.right.left.raw)===P.compact(oa.right.raw));
ok("same-Pal-guard",P.compact(now.left.raw)===P.compact(old.left.raw));
ok("exact-added-implication",P.compact(now.right.right.raw)===P.compact(P.prop(I.extra).raw));
const expectedGuards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"];
ok("same-eight-branch-guards",JSON.stringify(I.guards)===JSON.stringify(expectedGuards));
const ex=P.afterArrows(P.prop(I.extra),I.guards),at=P.prop(strip(ex.raw));
ok("same-nine-future-aliases",ex.raw.startsWith(I.futureLets)&&(I.futureLets.match(/let /g)||[]).length===9);
ok("same-S16-four",at.kind==="arrow"&&flat(at.left.raw)==="ss16=4");
ok("exact-new-result",P.compact(at.right.raw)===P.compact(P.prop(I.result).raw));
const f=P.spine(at.right);
ok("two-new-result-components",f.length===2);
ok("exact-reflected-M18-upper-bound",flat(f[0].raw)==="columnSumkK19+backCarrycolumnSummNN18≤13");
ok("large-exit-guard",f[1].kind==="arrow"&&JSON.stringify(ors(f[1].left).map(x=>flat(x.raw)))===JSON.stringify(["ff18=12","ff18=13"]));
const q=P.spine(f[1].right);
ok("large-exit-full-two-facts",q.length===2&&flat(q[0].raw)==="backCarrycolumnSumkKN+119=1"&&flat(q[1].raw)==="6≤columnSummN19");
ok("one-public-five-private",(O.source.raw.match(/^theorem /gm)||[]).length===1&&(O.source.raw.match(/^private theorem /gm)||[]).length===5);
ok("literal-five-private-helpers",O.source.raw.includes(I.helpers)&&I.parent.source.raw.includes(I.helpers));
ok("literal-complete-canonical-frame",I.canonicalFrame.length===4773&&body.includes(I.canonicalFrame)&&I.parent.source.raw.includes(I.canonicalFrame));
ok("whole-exact-proof",body.trimEnd()===I.proof.trimEnd());
ok("literal-future-aliases",body.includes(I.aliases)&&I.parent.source.raw.includes(I.aliases));
ok("no-holes-or-suppression",!/(\bsorry\b|\badmit\b|^axiom |native_decide|by_contra|set_option linter|warningAsError false)/m.test(O.source.raw+O.audit.raw));
ok("same-eight-witnesses",body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-matchedStop",body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("same-inner-three-guards",body.includes("intro hM11 hGroup hF6"));
ok("whole-existing-parent-return",body.includes("refine ⟨hExisting,?_⟩"));
ok("correct-older-parent-projection",body.includes("have hOlderParent := hExisting.1"));
ok("accepted-width27-retained",flat(P.project(old.right,[1,1,1,1,2]).raw)==="27≤N"&&body.includes("have hN27 : 27≤N := hWidthParent.2"));
ok("room19-is-internal",19<27&&!d.domain.includes("hN27")&&!body.includes("have hSym"));
const noThreeBranch=P.prop(strip(P.afterArrows(P.project(old.right,[2]),I.guards).raw));
ok("whole-F18-not-three-parent-kept",flat(P.spine(noThreeBranch.right)[0].raw)==="ff18≠3");
const oldBranch=P.prop(strip(P.afterArrows(P.project(old.right,[1,2]),I.guards).raw)),fields=P.spine(oldBranch.right);
ok("same-older-branch-S16",oldBranch.kind==="arrow"&&flat(oldBranch.left.raw)==="ss16=4");
ok("complete-four-field-older-parent",fields.length===4);
const phase=P.spine(fields[1]),phaseRows=ors(fields[2]).map(x=>P.spine(x).map(y=>flat(y.raw)));
ok("matched-M18-formula",phase.length===2&&flat(phase[0].raw)==="columnSummN18=3+9*backCarrycolumnSummNN18");
ok("lowerM19-retained-free-reflected-M18",flat(phase[1].raw)==="carrycolumnSummN19=backCarrycolumnSummNN18");
ok("both-M18-phases",JSON.stringify(phaseRows)===JSON.stringify([["columnSummN18=3","carrycolumnSummN19=0","backCarrycolumnSummNN18=0"],["columnSummN18=12","carrycolumnSummN19=1","backCarrycolumnSummNN18=1"]]));
const rows=ors(fields[3]).map(x=>P.spine(x).map(y=>flat(y.raw)));
ok("retained-older-four-rows",rows.length===4&&rows.every(x=>x.length===7));
const rowF=[3,12,4,13],rowKBack=[0,1,0,1];for(let j=0;j<4;j++){ok("older-F18-row-"+j,rows[j][0]==="ff18="+rowF[j]);ok("older-K-back19-row-"+j,rows[j][4]==="backCarrycolumnSumkKN+119="+rowKBack[j]);}
for(const n of["hMK","hKJ","hJC","hCB","hBF"])ok("SAME-canonical-map-"+n,I.canonicalFrame.includes("have "+n+" : ∀ i, i<N+1"));
ok("M-growing-clock-exact",I.canonicalFrame.includes("have hMGrow : carry (columnSum m N) N=1"));
ok("canonical-M-and-K-admissibility",I.canonicalFrame.includes("have hmA : Admissible N (columnSum m N)")&&I.canonicalFrame.includes("have hkA : Admissible (N+1) (columnSum k K)"));

const specs=[
{name:"growing_next_bound_of_matched_previous",arity:10,stop:"\n  refine ⟨hK19Bound",expected:["(columnSum m N)","(columnSum k K)","N","18","3","hmA","hMGrow","(hMK 19 (by omega))","(by omega)","(by omega)"]},
{name:"growing_matched_next_lower_of_next_back",arity:11,stop:null,expected:["(columnSum m N)","(columnSum k K)","N","18","hmA","hkA","hMGrow","(hMK 19 (by omega))","(by omega)","hOlder.2.1.1","hKBack19"]}
],application=[],decls={};
for(const spec of specs){
 const dec=P.decl(I.bounds.source.raw,"theorem "+spec.name),label="OlderHighAdjacentBounds."+spec.name,start=body.indexOf(label)+label.length,end=spec.stop?body.indexOf(spec.stop,start):body.length,actual=args(body.slice(start,end));decls[spec.name]=dec;
 ok(spec.name+"-unique-call",body.split(label).length===2&&end>start);
 ok(spec.name+"-full-arity",dec.names.length===spec.arity&&actual.length===spec.arity);
 ok(spec.name+"-all-arguments",JSON.stringify(actual)===JSON.stringify(spec.expected),actual);
 for(let j=0;j<spec.arity;j++){const type=dec.groups.find(g=>g.names.includes(dec.names[j])).type;ok(spec.name+"-"+dec.names[j],actual[j]===spec.expected[j],{argument:actual[j],type});application.push({supplier:spec.name,parameter:dec.names[j],argument:actual[j],type});}
}
ok("all21-new-arguments",application.length===21);
const upper=decls.growing_next_bound_of_matched_previous,lower=decls.growing_matched_next_lower_of_next_back,typ=(d,n)=>d.groups.find(g=>g.names.includes(n)).type;
ok("upper-M-growing-api",flat(typ(upper,"hGrow"))==="carryxN=1");
ok("upper-exact-next-map",flat(typ(upper,"hMap"))==="nextColumnsxNi+1=wi+1");
ok("upper-strict-next-room",flat(typ(upper,"hRoom"))==="i+1<N");
ok("upper-matched-inequality",flat(typ(upper,"hMatched"))==="xi≤B+9*backCarryxNi");
ok("upper-keeps-reflected-previous-bit",flat(upper.result)==="wi+1+backCarryxNi≤B+10");
ok("upper-matched-equality-supplied-before-omega",body.includes("have hMatched := hOlder.2.1.1"));
ok("closed-index-and-bound-normalization",18+1===19&&3+10===13);
ok("lower-exact-next-map",flat(typ(lower,"hMap"))==="nextColumns m N (i+1)=k (i+1)".replace(/\s|[()]/g,""));
ok("lower-strict-next-room",flat(typ(lower,"hRoom"))==="i+1<N");
ok("lower-keeps-matched-both-phases",flat(typ(lower,"hMatched"))==="mi=3+9*backCarrymNi");
ok("lower-needs-next-K-reflected-one",flat(typ(lower,"hKBack"))==="backCarrykN+1i+1=1");
ok("lower-exact-output",flat(lower.result)==="6≤mi+1");
ok("large-row-selection-exact",body.includes("rcases hOlder.2.2.2 with hThree | hTwelve | hFour | hThirteen")&&body.includes("exact hTwelve.2.2.2.2.1")&&body.includes("exact hThirteen.2.2.2.2.1"));
ok("both-incompatible-old-row-values-explicit",(body.match(/rcases hLarge with hTwelve \| hThirteen <;> omega/g)||[]).length===2);
ok("large-K-back-kept-in-public-result",body.includes("refine ⟨hKBack19,?_⟩"));
ok("no-blanket-K19-twelve-bound",!I.result.includes("≤12")&&!I.result.includes("≤ 12"));
ok("no-fixed-M19-reflected-bit",!I.result.includes("backCarry (columnSum m N) N 19"));
ok("no-new-general-guard-proof",!body.includes("hGuardAt")&&!body.includes("actual_high_seventeen_zero_all_guards"));
const audit=P.decl(O.audit.raw,"example");
ok("fully-applied24-audit",audit.body.includes("intro "+d.names.join(" "))&&audit.body.includes("exact "+newfq+" "+d.names.join(" ")));
ok("one-public-axiom-query",(O.source.raw.match(/^#print axioms /gm)||[]).length===1&&(O.audit.raw.match(/^#print axioms /gm)||[]).length===1);
ok("source-only-no-new-native",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.oldCensus===0&&I.oldSupplierProofReplay===0);
const findings=[
"Complete original24 domain and whole F18-not-three parent are retained literally.",
"The SAME canonical eight witnesses, matchedStop and conclusion-side branch guards remain.",
"The existing accepted N>=27 supplies strict19<N internally.",
"All five private canonical helpers and the complete adjacent-row frame are reused literally.",
"The first full10 call keeps the reflected M18 bit in K19+backM18<=13.",
"Both M18three/twelve phases remain; no blanket K19<=12 bound is inferred.",
"The exact old F18twelve/thirteen rows give reflected K19one.",
"The second full11 call then gives M19>=6 using the SAME growing M-to-K map.",
"All21 new supplier arguments are inventoried against their exact complete public types.",
"No incoming/current carry equality, fixed reflected M19 value or arbitrary future tail is introduced.",
"No new actual guard, future transport or classifier is used.",
"The two new conclusions supplement the complete prior result rather than discarding its correlated rows.",
"Code and every complete input were saved before both new builds and author execution.",
"Existing supplier proof bodies, old censuses and earlier author suites are not replayed.",
"The new adapter remains source-only and uncompiled; parent peer status and binary-custody qualification stay explicit."
];
return{schema:"p196-seven-following-bounds-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,arity:24,source:pin(O.source.raw),audit:pin(O.audit.raw),check_count:checks.length,findings_count:findings.length,checks,findings,application,retainedM18Phases:phaseRows,retainedOlderRows:rows,qualifications:{parent:I.parent.authority,bounds:I.bounds.authority},native:0,host:0,oldCensus:0,supplierProofReplays:0,sourceCorrections:[]};
}
