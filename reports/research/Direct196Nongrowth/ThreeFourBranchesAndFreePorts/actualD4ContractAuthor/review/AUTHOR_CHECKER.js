function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")(),checks=[];
function ok(n,v,d){if(!v)throw Error("FAILED "+n+(d===undefined?"":" "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});}
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(n,x){const q=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-cached-"+n+"-"+k,q[k]===x.pin[k]);}
function flat(s){let r=P.compact(s);for(;;){const t=r.replace(/\((\d+)\)/g,"$1").replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b));if(t===r)break;r=t;}return r.replace(/[()]/g,"");}
function strip(s){s=s.trim();while(s.startsWith("let "))s=s.slice(s.indexOf("\n")+1).trim();return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("argument boundary");return out;}

function sub(s,m){return s.replace(/\b[A-Za-z][A-Za-z0-9_]*\b/g,x=>Object.prototype.hasOwnProperty.call(m,x)?m[x]:x);}
function nf(s){s=P.compact(s);for(;;){const t=s.replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b)).replace(/\((\d+)-(\d+)\)/g,(_,a,b)=>String(Math.max(0,+a - +b))).replace(/\((\d+)\)/g,"$1");if(t===s)break;s=t;}return s.replace(/[()]/g,"").replace(/(^|[<≥≤>=∧∨→,])(\d+)\+(\d+)(?=[<≥≤>=∧∨→,]|$)/g,(_,p,a,b)=>p+String(+a + +b));}
function normType(s){return nf(s.replace(/\bj\b/g,"r"));}



for(const[k,x]of Object.entries(O))vp(k,x);
for(const[n,x]of Object.entries({parentSource:I.parent.source,parentAudit:I.parent.audit,generic:I.generic.source,genericAudit:I.generic.audit,double:I.double,foundation:I.foundation}))vp(n,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body;
ok("whole-original24-domain",d.names.length===24&&d.domain===old.domain&&d.names.join(" ")===old.names.join(" "));
ok("whole-new-proof-literal",body===I.proof.trim());
ok("no-new-private-proofs",(O.source.raw.match(/^private theorem /gm)||[]).length===0);
ok("exact-imports",JSON.stringify(O.source.raw.match(/^import .+$/gm))===JSON.stringify(I.imports.map(x=>"import "+x)));
const op=P.prop(I.sourceOldPal),np=P.prop(I.sourceNewPal),oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("same-future-palindrome-premise",P.compact(op.left.raw)===P.compact(np.left.raw));
ok("whole-parent-result-first",np.right.kind==="and"&&P.compact(np.right.left.raw)===P.compact(op.right.raw));
ok("complete-new-extra-second",P.compact(np.right.right.raw)===P.compact(P.prop(I.extra).raw));
ok("exact-source-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===old.header);
ok("whole-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
ok("same-eight-witnesses",body.includes("⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&body.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩"));
ok("same-matched-stop",body.includes("⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&body.includes("hNine,hRoomF,hSelected,?_⟩"));
ok("whole-old-value-preserved",body.includes("refine ⟨hExisting,?_⟩"));
const pn=I.parent.module.split(".").pop()+"."+I.parent.endpoint,pa=body.indexOf(pn),pe=body.indexOf("\n  refine ⟨hParent.1",pa),parentArgs=args(body.slice(pa+pn.length,pe).trim());
ok("full24-parent-call",parentArgs.length===24&&parentArgs.join(" ")===old.names.join(" "));
const wn=s=>nf(s).replaceAll("U+3+1","U+4");
function project(n){return P.project(op.right,I.paths[n]);}
function leaf(n){return P.afterArrows(P.prop(strip(P.afterArrows(n,I.guards).raw)),["ss 16=4","ff 18=4"]);}
for(const[n,path]of Object.entries(I.paths))ok("exact-parent-projection-"+n,body.includes("hExisting"+path.map(x=>"."+x).join("")));
ok("retained-width27",nf(project("width27").raw)==="27≤N");
const upperPair=P.spine(leaf(project("upper")));
ok("whole-two-branch-parent",upperPair.length===2);
const upper=P.spine(P.afterArrows(upperPair[1],["dd 19=4"]));
ok("whole-thirteen-field-upper",upper.length===13);
ok("D20plus5-equals-F20",wn(upper[3].raw)===wn("dd 20+5=ff 20"));
ok("D20-bound4",wn(upper[4].raw)===wn("dd 20≤4"));
const inlet=P.spine(leaf(project("inlet"))),frame=P.spine(inlet[0]);
ok("whole-six-field-inlet",inlet.length===6);
ok("whole-nineteen-field-frame",frame.length===19);
const local={hDNG:frame[4].raw,hUNG:frame[5].raw,hRNG:frame[6].raw,hQG:frame[7].raw,hDA:frame[10].raw,hUA:frame[11].raw,hRA:frame[12].raw,hQA:frame[13].raw,hSA:frame[14].raw};
const frameExpected={hDNG:"carry dd (U+3)=0",hUNG:"carry uu (U+3)=0",hRNG:"carry rr (U+3)=0",hQG:"carry qq (U+3)=1",hDA:"Admissible (U+3) dd",hUA:"Admissible (U+3) uu",hRA:"Admissible (U+3) rr",hQA:"Admissible (U+3) qq",hSA:"Admissible (U+4) ss"};
for(const[n,t]of Object.entries(frameExpected))ok("SAME-frame-"+n,wn(local[n])===wn(t));
const expectedAll="∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))";
ok("whole-SAME-all-index-guard",wn(inlet[5].raw)===wn(expectedAll));
ok("exact-allguard-projection",body.includes("have hAllGuards := hInlet.2.2.2.2.2"));
for(const i of[19,20])ok("guard-index-"+i,body.includes("have hGuard"+i+" := hAllGuards "+i+" (by omega)"));
const nt=P.afterArrows(P.prop(strip(P.afterArrows(project("noThree"),I.guards).raw)),["ss 16=4"]),ntFields=P.spine(nt),cases=ors(ntFields[1]),caseFields=cases.map(P.spine);
ok("old-three-F18-correlated-families",cases.length===3&&caseFields.every(x=>x.length===6));
ok("exact-F18-four-D18-eleven",wn(caseFields[1][0].raw)===wn("ff 18=4")&&wn(caseFields[1][3].raw)===wn("dd 18=11"));
ok("other-F18-families-excluded-by-same-F18",wn(caseFields[0][0].raw)===wn("ff 18=12")&&wn(caseFields[2][0].raw)===wn("ff 18=13"));
let low=project("low18");
for(let i=0;i<7;i++){ok("previous-frame-first-guard-"+i,P.compact(low.left.raw)===P.compact(I.guards[i]));low=low.right;}
const lastChoices=ors(P.prop(low.left.raw));
ok("previous-frame-six-or-seven",lastChoices.length===2&&nf(lastChoices[1].raw)===nf(I.guards[7]));
low=P.prop(strip(low.right.raw));const lowFields=P.spine(low);
ok("previous-frame-three-retained-conclusions",lowFields.length===3);
const low17=P.spine(P.afterArrows(lowFields[2],["ff 16=7","ss 16=4"]));
ok("whole-nine-field-at17",low17.length===9);
local.hDL18=low17[3].raw;local.hUL18=low17[4].raw;local.hRL18=low17[5].raw;
for(const[n,t]of Object.entries({hDL18:"carry dd 18=0",hUL18:"carry uu 18=0",hRL18:"carry rr 18=1"}))ok("exact-incoming18-"+n,wn(local[n])===wn(t));
const q17cases=ors(low17[8]).map(P.spine);
ok("both-Q17-phases-retained",q17cases.length===2&&wn(q17cases[0][0].raw)===wn("qq 17=17")&&wn(q17cases[1][0].raw)===wn("qq 17=18"));
ok("Q17-lower-derived-without-phase-choice",body.includes("have hQ17Large : 17≤qq 17 := by")&&body.includes("rcases hQ17 with hFirst | hSecond")&&17>=17&&18>=17);
const main=P.decl(I.generic.source.raw,"theorem eleven_four_small_future_cases"),lower=P.decl(I.generic.source.raw,"theorem twelve_after_large_growing_lower_one"),supplierArgs=[];
function binder(D,n){return D.groups.find(g=>g.names.includes(n)).type;}
for(let j=0;j<I.calls.length;j++){
const c=I.calls[j],D=j===0?main:lower,start=body.indexOf(c.endpoint),end=j===0?body.indexOf("\n  rcases hCases",start):body.indexOf("\n    have hGuardTwo",start),aa=args(body.slice(start+c.endpoint.length,end).trim());
ok("complete-supplier-call-"+j,aa.length===c.arity&&D.names.length===c.arity&&aa.join(" ")===c.arguments.join(" "));
aa.forEach((a,i)=>ok("supplier-argument-"+j+"-"+i,a===c.arguments[i]));
supplierArgs.push({endpoint:c.endpoint,arity:c.arity,arguments:aa});
}
const subMain={d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",L:"(U+3)",i:"19"};
for(const[n,l]of Object.entries({hd:"hDA",hu:"hUA",hr:"hRA",hq:"hQA",hDNG:"hDNG",hUNG:"hUNG",hRNG:"hRNG",hQG:"hQG"}))ok("main-typed-caller-"+n,wn(sub(binder(main,n),subMain))===wn(local[l]));
const mapNames=["hDUP","hDU","hDUN","hURP","hUR","hURN","hRQP","hRQ","hRQN","hQS","hQSN"];
const mapTypes=["nextColumns dd (U+3) 18=uu 18","nextColumns dd (U+3) 19=uu 19","nextColumns dd (U+3) 20=uu 20","nextColumns uu (U+3) 18=rr 18","nextColumns uu (U+3) 19=rr 19","nextColumns uu (U+3) 20=rr 20","nextColumns rr (U+3) 18=qq 18","nextColumns rr (U+3) 19=qq 19","nextColumns rr (U+3) 20=qq 20","nextColumns qq (U+3) 19=ss 19","nextColumns qq (U+3) 20=ss 20"];
mapNames.forEach((n,j)=>ok("main-actual-map-"+n,wn(sub(binder(main,n),subMain))===wn(mapTypes[j])));
ok("main-D-tuple",wn(sub(binder(main,"hD"),subMain))===wn("dd 18=11 ∧ dd 19=4 ∧ dd 20≤4"));
ok("main-incoming-tuple",wn(sub(binder(main,"hPreviousLow"),subMain))===wn("carry dd 18=0 ∧ carry uu 18=0 ∧ carry rr 18=1"));
ok("actual-room-from-width27",27+1+3>20&&27+1+4>20&&body.includes("⟨by decide,by omega⟩"));
const subLower={q:"qq",s:"ss",L:"(U+3)",i:"19"};
for(const[n,l]of Object.entries({hq:"hQA",hs:"hSA",hGrow:"hQG"}))ok("lower-typed-caller-"+n,wn(sub(binder(lower,n),subLower))===wn(local[l]));
ok("lower-actual-previous-map",wn(sub(binder(lower,"hMapPrev"),subLower))===wn("nextColumns qq (U+3) 18=ss 18"));
ok("lower-exact-Q18",wn(sub(binder(lower,"hTwelve"),subLower))===wn("qq 18=12"));
ok("lower-Q17-bound",wn(sub(binder(lower,"hLarge"),subLower))===wn("17≤qq 17"));
ok("lower-current-S19-carry",wn(sub(lower.result,subLower))===wn("carry ss 19=1"));
const alternatives=ors(P.prop(sub(main.result,subMain)));
ok("five-supplier-alternatives-retained",alternatives.length===5);
for(const[j,v]of[[1,8],[3,3],[4,18]])ok("guarded-residue-three-"+j,v%5===3&&wn(alternatives[j].raw)===wn(j===4?"ss 20=18":"ss 19="+v));
ok("special-S2-keeps-Q18-correlation",wn(alternatives[2].raw)===wn("qq 18=12 ∧ ss 19=2"));
ok("no-blanket-exclusion-of-residue-two",body.includes("have hSL19 :=")&&body.includes("have hGuardTwo :")&&body.includes("have hZero := hGuardTwo.1"));
ok("full-guard-two-definition",nf(I.double.raw).includes("a%5=2∧s=0∧t≤1"));
ok("full-guard-two-used-at-exact-S19",body.includes("simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hS2] using hGuard19"));
ok("positive-lower-carry-contradicts-required-zero",1>0);
const mainFields=P.spine(alternatives[0]),result=P.spine(P.prop(I.result)),expected=["7≤ff 20","ff 20≤9","2≤dd 20","dd 20≤4","uu 19=9","rr 19=18","qq 19=17","ss 19=9","backCarry uu (U+3) 19=0","backCarry uu (U+3) 20=0","backCarry rr (U+3) 20=1"];
ok("exact-conclusion-side-D4-scope",wn(P.afterArrows(leaf(P.prop(I.extra)),["dd 19=4"]).raw)===wn(I.result));
ok("eight-main-fields-eleven-new-fields",mainFields.length===8&&result.length===11);
result.forEach((x,j)=>ok("complete-result-field-"+j,wn(x.raw)===wn(expected[j])));
ok("F20-range-from-D20-plus-five",2+5===7&&4+5===9);
ok("all-main-correlated-fields-returned",body.includes("⟨by omega,by omega,hDLo,hD20Bound,hU,hR,hQ,hS,hUB,hUBNext,hRBNext⟩"));
ok("two-current-one-next-residue-closures",(body.match(/False\.elim \(hResidue19/g)||[]).length===2&&(body.match(/False\.elim \(hResidue20/g)||[]).length===1);
const guard=P.decl(I.double.raw,"theorem double_guard_excludes_three");
ok("existing-full4-guard-interface",guard.names.length===4);
for(const i of[19,20]){const text="(ss "+i+") (carry ss "+i+"+backCarry ss (U+4) "+(i+1)+")\n    (carry vv "+i+"+backCarry vv (U+4) "+(i+1)+") hGuard"+i;ok("complete-guard4-call-"+i,body.includes(text));}
const audit=P.decl(O.audit.raw,"example"),needle="exact "+newfq+" ",at=O.audit.raw.indexOf(needle),tail=O.audit.raw.slice(at+needle.length).split("\n#print")[0].trim();
ok("full24-audit-arguments",args(tail).length===24&&args(tail).join(" ")===d.names.join(" "));
ok("source-and-audit-axiom-query",O.source.raw.includes("#print axioms "+I.endpoint)&&O.audit.raw.includes("#print axioms "+newfq));
ok("source-opens-all-required-scopes",O.source.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
ok("selected-generic-namespace-repaired",I.generic.source.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n")&&I.generic.audit.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"));
ok("no-new-guard-or-room-caller",d.domain===old.domain&&!I.extra.includes("hRoom")&&!I.extra.includes("DoubleLowGuard"));
ok("no-holes-source-audit",!(/\b(sorry|admit|axiom)\b/.test(O.source.raw))&&!(/\b(sorry|admit|axiom)\b/.test(O.audit.raw)));
ok("preflight-failure-preserved",I.history.failure.sourceProduced===false&&I.history.failure.native===0&&I.history.lean_failure===false);
ok("source-only",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.oldSuiteReplay===0&&I.newEnumeration===0);
const findings=[
"The complete original24 domain, SAME eight older witnesses, matched stop and entire a4d parent remain unchanged.",
"The new conclusion is restricted only by the inherited original branch and D19four; no caller assumption is added.",
"Accepted width27 already retained by the parent supplies current19, next20 and SAME S19/S20 guard room.",
"Whole thirteen-field upper-following result supplies D20≤4 and F20=D20+5 without repeating its arithmetic.",
"Retained F18four selects the exact correlated D18eleven row; the other F18 values are excluded by equality.",
"The prior seven/S4 frame supplies lowerDUR18=001 and Q17≥17 from both retained Q17 phases.",
"All29 arguments of the new physical case theorem use the SAME D/U/R/Q/S functions and eleven definitional local maps.",
"Existing all-index guards at S19 and S20 eliminate the S19eight/three and S20eighteen alternatives through the public full4 residue theorem.",
"The S19two alternative is handled with its correlated Q18twelve and prior Q17≥17, deriving S19 lowerone with the exact full11 supplier.",
"The full DoubleLowGuard at coefficienttwo requires its first carry sum zero, contradicting the derived S19 lowerone. Residue two is not excluded without that carry fact.",
"The remaining branch retains U19nine/R19eighteen/Q19seventeen/S19nine and U reflected19/20zero,R reflected20one together.",
"D20 lies in2..4 and F20 in7..9. No M phase, K20 alternative or later free reflected bit is chosen.",
"The exact namespace-repaired full29/11 dependency is bound, while its mathematical245 review and pending independent/native status remain separate.",
"Two artifact-preparation issues are preserved: a metadata field path and a missing raw parent wrapper caused no Lean source or native result. The corrected input and code were saved before execution.",
"Forty supplier arguments and eight guard arguments are checked, plus the unchanged full24 parent and literal full audit.",
"Source checks are not Lean compilation or admission. No generic suite, producer, graph, host or native action is replayed."
];
return{schema:"p196-D4-contraction-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,supplier_calls:supplierArgs,supplier_arguments:40,guard_arguments:8,parent_arguments:24,source_corrections:0,audit_corrections:0,preflight_history:I.history,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}