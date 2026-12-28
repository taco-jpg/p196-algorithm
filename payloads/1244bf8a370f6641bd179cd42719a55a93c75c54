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
for(const[k,x]of Object.entries({parent:I.parent.source,parentAudit:I.parent.audit,upstream:I.upstream.source,upstreamAudit:I.upstream.audit,downstream:I.downstream.source,downstreamAudit:I.downstream.audit,downstreamPeer:I.downstream.peer,downstreamReport:I.downstream.report,futureDonor:I.futureDonor.source,frame:I.frame.source,allGuards:I.allGuards.source,foundation:I.foundation,double:I.double}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),b=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body,oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("full24-literal-domain",d.names.length===24&&d.domain===b.domain&&JSON.stringify(d.names)===JSON.stringify(b.names));
ok("complete-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===b.header);
ok("complete-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),oa=P.prop(I.auditOldPal),na=P.prop(I.auditNewPal);
ok("whole-parent-conclusion",now.kind==="arrow"&&now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("whole-audit-parent",na.kind==="arrow"&&na.right.kind==="and"&&P.compact(na.right.left.raw)===P.compact(oa.right.raw));
ok("same-Pal-guard",P.compact(now.left.raw)===P.compact(old.left.raw));
ok("exact-added-implication",P.compact(now.right.right.raw)===P.compact(P.prop(I.extra).raw));
const expectedGuards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"];
ok("same-eight-branch-guards",JSON.stringify(I.guards)===JSON.stringify(expectedGuards));
const ex=P.afterArrows(P.prop(I.extra),I.guards);ok("same-nine-future-aliases",ex.raw.startsWith(I.futureLets)&&(I.futureLets.match(/let /g)||[]).length===9);
const at=P.prop(strip(ex.raw));ok("same-S16-four",at.kind==="arrow"&&flat(at.left.raw)==="ss16=4");
const fields=P.spine(at.right);ok("two-new-result-components",fields.length===2);
ok("new-F18-not-three",flat(fields[0].raw)==="ff18≠3");
ok("exact-new-result",P.compact(at.right.raw)===P.compact(P.prop(I.newResult).raw));
const newRows=ors(fields[1]).map(x=>P.spine(x).map(y=>flat(y.raw)));
const expectedNewRows=[[12,4,12,10,1,1],[4,5,13,11,0,0],[13,5,13,11,1,1]].map(r=>["ff18="+r[0],"aa18="+r[1],"ee18="+r[2],"dd18="+r[3],"carryff19="+r[4],"backCarryffU18="+r[5]]);
ok("exact-three-correlated-remaining-rows",JSON.stringify(newRows)===JSON.stringify(expectedNewRows),newRows);
ok("one-public-five-private",(O.source.raw.match(/^theorem /gm)||[]).length===1&&(O.source.raw.match(/^private theorem /gm)||[]).length===5);
ok("literal-five-private-helpers",O.source.raw.includes(I.helpers)&&I.parent.source.raw.includes(I.helpers));
ok("literal-4773-canonical-frame",I.canonicalFrame.length===4773&&body.includes(I.canonicalFrame)&&I.parent.source.raw.includes(I.canonicalFrame));
ok("whole-exact-proof",body.trimEnd()===I.proof.trimEnd());
ok("no-holes-or-suppression",!/(\bsorry\b|\badmit\b|^axiom |native_decide|by_contra|set_option linter|warningAsError false)/m.test(O.source.raw+O.audit.raw));
ok("same-witness-tuple",body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-matchedStop",body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("same-inner-guards",body.includes("intro hM11 hGroup hF6"));
ok("whole-existing-return",body.includes("refine ⟨hExisting,?_⟩"));
ok("accepted-width27-retained",flat(P.project(old.right,[1,1,1,2]).raw)==="27≤N"&&body.includes("have hN27 : 27≤N := hWidthParent.2"));
ok("no-new-caller-room",!body.includes("hNEq")&&!body.includes("have hSym")&&I.acceptedWidth.endpoint==="eight_earlier_width_twentyseven");
function branch(path){const x=P.afterArrows(P.project(old.right,path),I.guards),s=P.prop(strip(x.raw));ok("branch-SAME-S16-"+path.join(""),s.kind==="arrow"&&flat(s.left.raw)==="ss16=4");return P.spine(s.right);}
const older=branch([2]),noTwelve=branch([1,2]),corridor=branch([1,1,2]);
ok("older-four-fields",older.length===4);
const inv=P.spine(older[0]),phase=P.spine(older[1]),phaseRows=ors(older[2]).map(x=>P.spine(x).map(y=>flat(y.raw))),oldRows=ors(older[3]).map(x=>P.spine(x).map(y=>flat(y.raw)));
ok("older-thirteen-inverse-facts",inv.length===13);
const lower19=["carrycolumnSumkK19=0","carrycolumnSumjJ19=1","carrycolumnSumcC19=1","carrycolumnSumbB19=0"];
for(let j=0;j<4;j++)ok("older-low19-"+j,flat(inv[4+j].raw)===lower19[j]);
ok("older-J-back19-zero",flat(inv[9].raw)==="backCarrycolumnSumjJN+119=0");
ok("SAME-matched-phase-equation",phase.length===2&&flat(phase[0].raw)==="columnSummN18=3+9*backCarrycolumnSummNN18"&&flat(phase[1].raw)==="carrycolumnSummN19=backCarrycolumnSummNN18");
ok("both-M18-phases-retained",JSON.stringify(phaseRows)===JSON.stringify([["columnSummN18=3","carrycolumnSummN19=0","backCarrycolumnSummNN18=0"],["columnSummN18=12","carrycolumnSummN19=1","backCarrycolumnSummNN18=1"]]));
const expectedOldRows=[[3,15,10,1,0,0,0],[12,16,12,5,1,0,1],[4,15,10,1,0,0,1],[13,16,12,6,1,1,0]].map(r=>["ff18="+r[0],"columnSumjJ18="+r[1],"columnSumcC18="+r[2],"columnSumbB18="+r[3],"backCarrycolumnSumkKN+119="+r[4],"backCarrycolumnSumcCN+119="+r[5],"backCarrycolumnSumbBN+119="+r[6]]);
ok("all-four-older-correlated-rows",JSON.stringify(oldRows)===JSON.stringify(expectedOldRows),oldRows);
ok("D12-contract-four-fields",noTwelve.length===4&&flat(noTwelve[0].raw)==="dd18≠12"&&flat(noTwelve[1].raw)==="ff18≠5"&&flat(noTwelve[2].raw)==="ff18≠14");
const futureRows=ors(noTwelve[3]).map(x=>P.spine(x).map(y=>flat(y.raw)));
ok("four-future-rows-exact",JSON.stringify(futureRows)===JSON.stringify([["ff18=3","aa18=4","ee18=12","dd18=10","carryff19=0","backCarryffU18=0"],...expectedNewRows]));
ok("remaining-three-are-literal-old-rows",newRows.every((r,i)=>JSON.stringify(r)===JSON.stringify(futureRows[i+1])));
ok("Root36-retained-three-fields",corridor.length===3);
const growing=P.spine(corridor[1]);ok("Root36-complete-eleven-grower-facts",growing.length===11);
const expectedGrowPorts=["backCarryaaU+118=0","carryaa19=0","backCarryeeU+218=1","carryee19=1"];
for(let j=0;j<4;j++)ok("grower-retained-port-"+j,flat(growing[j+4].raw)===expectedGrowPorts[j]);

for(const n of["hMK","hKJ","hJC","hCB","hBF"])ok("SAME-canonical-map-"+n,I.canonicalFrame.includes("have "+n+" : ∀ i, i<N+1"));
ok("MG-map-includes-boundary",I.canonicalFrame.includes("nextColumns (columnSum m N) N i=(columnSum k K) i"));
for(const n of["hMGrow","hKNG","hJNG","hCNG","hBNG"])ok("actual-older-clock-"+n,I.canonicalFrame.includes("have "+n+" : carry"));
for(const k of["futureSetup","no18Ports","qPorts","guardsBlock"])ok("literal-D12-donor-"+k,body.includes(I[k])&&I.futureDonor.source.raw.includes(I[k]));
ok("Q17-is-retained-SAME-row",I.no18Ports.includes("have hQ17 : qq 17=17 := hNo18.1"));
ok("R-back18-is-retained-SAME-row",I.no18Ports.includes("have hRBack18 : backCarry rr (U+3) 18=0 := hNo18.2.2.1"));
ok("existing-next-ports-tuple",I.no18Ports.includes("⟨_hD17,_hU17,_hR17,hDL18,hUL18,hRL18,hDB18,hUB18,_hQCases⟩ := hNext"));
ok("Q-carry18-and-back17-derived",I.qPorts.includes("carry qq 18=1 ∧ backCarry qq (U+3) 17=1")&&I.qPorts.includes("column_equation qq 17")&&I.qPorts.includes("back_column_equation qq (U+3) 17"));
ok("general-SAME-guard-used-at18",I.guardsBlock.includes("actual_high_seventeen_zero_all_guards")&&I.guardsBlock.includes("have hGuard18 := hGuardAt 18 (by omega)"));
ok("guard-next-reflected-inlets",I.guardsBlock.includes("backCarry ss ((U+3)+1) (i+1)")&&I.guardsBlock.includes("backCarry vv ((U+3)+1) (i+1)"));
ok("no-new-guard19-or20",!/\bhGuard(?:19|20)\b/.test(body));
ok("mirror-index-conversion-literal",I.guardsBlock.includes("(U+3)+1-1-i=(U+3)+1-(i+1)"));
const frame=P.decl(I.frame.source.raw,"theorem "+I.frame.endpoint),frameFields=P.spine(P.prop(strip(frame.result)));
ok("public-frame-full7",frame.names.length===7);
ok("frame-complete19-facts",frameFields.length===19);
ok("frame-names-and-clocks-used",I.futureSetup.includes("⟨_hIter,hFG,hAG,hEG,hDNG,hUNG,hRNG,hQG,")&&I.futureSetup.includes("hAA,hEA,hDA,hUA,hRA,hQA,hSA,hVA,hSNG,_hVNG,_hWNG⟩"));
const application=[],specs=[
{key:"growing_matched_three_output_lower",raw:I.upstream.source.raw,namespace:"SevenThreeForwardObstruction",stop:"\n    have hF19",arity:10,expected:["(columnSum m N)","(columnSum k K)","N","19","(backCarry (columnSum m N) N 18)","hmA","⟨by decide,by omega⟩","hMGrow","(hMK 19 (by omega))","⟨hOlder.2.1.1,hOlder.2.1.2,rfl⟩"]},
{key:"four_nongrowing_zero_backs_eighteen",raw:I.upstream.source.raw,namespace:"SevenThreeForwardObstruction",stop:"\n    have hGrowing",arity:23,expected:["(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","ff","(N+1)","19","hkA","hjA","hcA","hbA","(by omega)","hKNG","hJNG","hCNG","hBNG","(hKJ 19 (by omega))","(hJC 19 (by omega))","(hCB 19 (by omega))","(hBF 19 (by omega))","⟨hKL19,hJL19,hCL19,hBL19⟩","hBack19","hKLower"]},
{key:"three_growing_three_four_twelve_to_ten",raw:I.upstream.source.raw,namespace:"SevenThreeForwardObstruction",stop:"\n    have hD19",arity:21,expected:["ff","aa","ee","dd","U","19","hAdmF","hAA","hEA","(by decide)","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","⟨hThree,hA18,hE18⟩","⟨hFL19,hAL19,hEL19⟩","⟨hFB18,hAB18,hEB18⟩","hF19"]},
{key:"ten_ten_current_guard_impossible",raw:I.downstream.source.raw,namespace:"TenTenFutureGuardObstruction",stop:"\n  refine ⟨hExcluded",arity:32,expected:["dd","uu","rr","qq","ss","(U+3)","18","(carry ss 18+backCarry ss ((U+3)+1) 19)","(carry vv 18+backCarry vv ((U+3)+1) 19)","hDA","hUA","hRA","hQA","(by decide)","(by omega)","hDNG","hUNG","hRNG","hQG","rfl","rfl","rfl","rfl","rfl","rfl","⟨hDL18,hUL18,hRL18,hQPorts.1⟩","⟨hDB18,hUB18,hRBack18⟩","hD18","hD19","hQ17","hQPorts.2","hGuard18"]}
];
const ds={};
for(const spec of specs){
 const dec=P.decl(spec.raw,"theorem "+spec.key),label=spec.namespace+"."+spec.key,start=body.indexOf(label)+label.length,end=body.indexOf(spec.stop,start),actual=args(body.slice(start,end));ds[spec.key]=dec;
 ok(spec.key+"-unique-call",body.split(label).length===2&&end>start);
 ok(spec.key+"-complete-arity",dec.names.length===spec.arity&&actual.length===spec.arity);
 ok(spec.key+"-complete-application",JSON.stringify(actual)===JSON.stringify(spec.expected),actual);
 for(let j=0;j<spec.arity;j++){const type=dec.groups.find(g=>g.names.includes(dec.names[j])).type;ok(spec.key+"-argument-"+dec.names[j],actual[j]===spec.expected[j],{argument:actual[j],type});application.push({supplier:spec.key,parameter:dec.names[j],argument:actual[j],type});}
}
ok("all86-new-arguments",application.length===86);
const low=ds.growing_matched_three_output_lower,ng=ds.four_nongrowing_zero_backs_eighteen,gr=ds.three_growing_three_four_twelve_to_ten,dt=ds.ten_ten_current_guard_impossible;
const typ=(d,n)=>d.groups.find(g=>g.names.includes(n)).type;
ok("Root10-actual-room-and-free-phase",flat(typ(low,"hRoom"))==="0<i∧i<L"&&flat(typ(low,"hMatched"))==="qi-1=3+9*h∧carryqi=h∧backCarryqLi-1=h");
ok("Root10-no-extra-next-back-premise",low.names.length===10&&flat(low.result)==="2≤wi");
ok("Root23-lower0110",flat(typ(ng,"hLow"))==="carryki=0∧carryji=1∧carryci=1∧carrybi=0");
ok("Root23-reflected0000",flat(typ(ng,"hBack"))==="backCarrykNi=0∧backCarryjNi=0∧backCarrycNi=0∧backCarrybNi=0");
ok("Root23-result-eighteen",flat(ng.result)==="fi=18");
ok("Root21-previous-three-four-twelve",flat(typ(gr,"hPrev"))==="fi-1=3∧ai-1=4∧ei-1=12");
ok("Root21-current-lower001",flat(typ(gr,"hLow"))==="carryfi=0∧carryai=0∧carryei=1");
ok("Root21-previous-reflected001",flat(typ(gr,"hBackPrev"))==="backCarryfNi-1=0∧backCarryaN+1i-1=0∧backCarryeN+2i-1=1");
const growResult=P.spine(P.prop(gr.result));ok("Root21-D-result-third",growResult.length===9&&flat(growResult[2].raw)==="di=10"&&body.includes("have hD19 : dd 19=10 := hNextGrowing.2.2.1"));
ok("Support32-room-next-inside",flat(typ(dt,"hRoom"))==="i+1<L");
ok("Support32-lower0011",flat(typ(dt,"hLow"))==="carrydi=0∧carryui=0∧carryri=1∧carryqi=1");
ok("Support32-reflected100",flat(typ(dt,"hBack"))==="backCarrydLi=1∧backCarryuLi=0∧backCarryrLi=0");
ok("Support32-two-current-ten-values",flat(typ(dt,"hD"))==="di=10"&&flat(typ(dt,"hDNext"))==="di+1=10");
ok("Support32-retained-Q17-frame",flat(typ(dt,"hQPrevious"))==="qi-1=17"&&flat(typ(dt,"hQBackPrevious"))==="backCarryqLi-1=1");
const gd=I.double.raw.slice(I.double.raw.indexOf("def DoubleLowGuard")),def=gd.slice(gd.indexOf(":=")+2,gd.indexOf("\n\n/--")).trim(),mappedDef=def.replace(/\b(a|s|t)\b/g,x=>({a:"s i",s:"x",t:"y"}[x]));
ok("exact-full-DoubleLowGuard-unfolding",flat(mappedDef)===flat(typ(dt,"hGuard")));
ok("Support32-no-next-S-guard",dt.names.filter(n=>/Guard/.test(n)).length===1&&flat(dt.result)==="False");
ok("all-six-SAME-future-maps-definitional",specs[3].expected.slice(19,25).every(x=>x==="rfl"));
ok("three-growing-maps-definitional",specs[2].expected.slice(14,17).every(x=>x==="rfl"));

ok("older-three-row-filter-uses-F18-three-only",body.includes("rcases hOlder.2.2.2 with hA | hB | hC | hD")&&body.includes("⟨hA.2.2.2.2.1,hJB19,hA.2.2.2.2.2.1,hA.2.2.2.2.2.2⟩"));
ok("final-filter-retains-correlations",body.includes("exact False.elim (hExcluded hThree.1)")&&body.includes("exact Or.inl hTwelve")&&body.includes("exact Or.inr (Or.inl hFour)")&&body.includes("exact Or.inr (Or.inr hThirteen)"));
ok("no-blanket-K19-upper-bound",!I.extra.includes("19≤12")&&!I.extra.includes("19≤13")&&!I.extra.includes("(columnSum k K) 19"));
ok("no-fixed-M19-or-next-reflected-phase",!I.extra.includes("columnSum m N 19")&&!I.extra.includes("backCarry (columnSum m N) N 19"));
const audit=P.decl(O.audit.raw,"example");
ok("full24-audit-applied",audit.body.includes("intro "+d.names.join(" "))&&audit.body.includes("exact "+newfq+" "+d.names.join(" ")));
ok("one-public-axiom-query",(O.source.raw.match(/^#print axioms /gm)||[]).length===1&&(O.audit.raw.match(/^#print axioms /gm)||[]).length===1);
ok("actual24-remains-source-only",I.native===0&&I.host===0&&I.oldCensus===0&&I.oldSupplierProofReplay===0&&I.status.startsWith("SOURCE_ONLY_UNCOMPILED"));
const findings=[
"Complete original24 domain and every previous conclusion remain literal under the new conjunct.",
"The SAME eight canonical witnesses, matchedStop, eight branch guards and S16four are retained.",
"Accepted width27 is projected internally; no new time, width, room or first-hit hypothesis is added.",
"All five private canonical helpers and the complete adjacent-row frame are copied literally from the existing parent.",
"The future aliases, Q17 carry derivation and general actual guard transport are copied literally from the previous D12 attachment.",
"The retained M18three/twelve matched phase gives K19 at least two without fixing either M phase.",
"The exact F18three older row supplies four lower0110 and reflected0000 bits at19.",
"The four nongrowing older maps then give F19eighteen through the full23 supplier.",
"The retained F/A/E18three/four/twelve frame and lower001/reflected001 ports give D19ten through the full21 supplier.",
"The retained D18ten and SAME S18 full guard meet the full32 downstream contradiction.",
"Every one of the86 new supplier arguments is inventoried against its complete public type.",
"Both guard inlets use NEXT reflected carries; no current/next carry substitution is made.",
"No S19 or S20 guard is required by this new proof.",
"Exactly the F18three alternative is removed; the remaining three future rows preserve all coefficient/carry correlations.",
"The whole older inverse and both M18 phases remain available through the retained parent.",
"No fixed M19, blanket K19 upper bound, arbitrary tail or independently chosen future row is introduced.",
"All current source and audit blobs were genuinely saved and completely read back; earlier GET_PENDING histories remain immutable.",
"Supplier source-review and parent pending qualifications are preserved; no supplier proof, old census, native or host work is replayed.",
"This author report is a source-level structural/application audit, not Lean compilation or an independent peer receipt."
];
return{schema:"p196-seven-no-three-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,arity:24,source:pin(O.source.raw),audit:pin(O.audit.raw),check_count:checks.length,findings_count:findings.length,checks,findings,application,remainingRows:newRows,retainedMPhases:phaseRows,qualifications:{parent:I.parent.authority,upstream:I.upstream.authority,downstream:I.downstream.authority,frame:I.frame.authority,allGuards:I.allGuards.authority},native:0,host:0,oldCensus:0,supplierProofReplays:0,sourceCorrections:I.sourceCorrections??[]};
}
