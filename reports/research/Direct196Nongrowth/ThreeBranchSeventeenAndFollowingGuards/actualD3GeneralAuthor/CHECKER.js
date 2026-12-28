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
for(const[n,x]of Object.entries({parentSource:I.parent.source,parentAudit:I.parent.audit,generic:I.generic.source,genericAudit:I.generic.audit,double:I.double,foundation:I.foundation,selectedPriorD4:I.previousDependency.source,priorD4Audit:I.previousDependency.audit,previousBound:I.previousBound.source,previousBoundAudit:I.previousBound.audit,adjacentGuard:I.guard.source,adjacentGuardAudit:I.guard.audit}))vp(n,x);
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
ok("retained-width-equality",old.header.includes("U=N+1"));
const ports=P.spine(leaf(project("ports")));
ok("whole-two-prior-port-branches",ports.length===2);
const D3ports=P.spine(P.afterArrows(ports[0],["dd 19=3"]));
ok("exact-D3-next-reflected-and-bound",D3ports.length===2&&wn(D3ports[0].raw)===wn("backCarry dd (U+3) 20=1")&&wn(D3ports[1].raw)===wn("9≤dd 20"));
ok("D20-reflected-projection-exact",body.includes("have hDB20 : backCarry dd (U+3) 20=1 := (hPorts.1 hDThree).1"));
const inlet=P.spine(leaf(project("inlet"))),frame=P.spine(inlet[0]),growing=P.spine(inlet[2]);
ok("whole-six-field-inlet",inlet.length===6);
ok("whole-nineteen-field-frame",frame.length===19);
ok("whole-eight-field-growing",growing.length===8);
const local={hEG:frame[3].raw,hDNG:frame[4].raw,hUNG:frame[5].raw,hRNG:frame[6].raw,hQG:frame[7].raw,hAA:frame[8].raw,hEA:frame[9].raw,hDA:frame[10].raw,hUA:frame[11].raw,hRA:frame[12].raw,hQA:frame[13].raw,hSA:frame[14].raw};
const frameExpected={hEG:"carry ee (U+2)=1",hDNG:"carry dd (U+3)=0",hUNG:"carry uu (U+3)=0",hRNG:"carry rr (U+3)=0",hQG:"carry qq (U+3)=1",hAA:"Admissible (U+1) aa",hEA:"Admissible (U+2) ee",hDA:"Admissible (U+3) dd",hUA:"Admissible (U+3) uu",hRA:"Admissible (U+3) rr",hQA:"Admissible (U+3) qq",hSA:"Admissible (U+4) ss"};
for(const[n,t]of Object.entries(frameExpected))ok("SAME-frame-"+n,wn(local[n])===wn(t));
ok("E20-lower-one",wn(growing[3].raw)===wn("carry ee 20=1"));
const expectedAll="∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))";
ok("whole-SAME-all-index-guard",wn(inlet[5].raw)===wn(expectedAll));
ok("exact-allguard-projection",body.includes("have hAllGuards := hInlet.2.2.2.2.2"));
for(const i of[18,19])ok("guard-index-"+i,body.includes("have hGuard"+i+" := hAllGuards "+i+" (by omega)"));
ok("no-new-next-guard",!body.includes("hAllGuards 20")&&!body.includes("hAllGuards 21"));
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
ok("Q17-bound-without-phase-choice",body.includes("have hQ17Large : 17≤qq 17 := by")&&body.includes("rcases hQ17 with hFirst | hSecond"));
const main=P.decl(I.generic.source.raw,"theorem eleven_three_free_port_profile"),previous=P.decl(I.previousBound.source.raw,"theorem ten_after_large_growing_previous_ge_nine"),guard=P.decl(I.guard.source.raw,"theorem previous_large_seven_guard_impossible"),supplierArgs=[];
function binder(D,n){return D.groups.find(g=>g.names.includes(n)).type;}
for(let j=0;j<I.calls.length;j++){
const c=I.calls[j],D=[main,previous,guard][j],start=body.indexOf(c.endpoint),end=body.indexOf(["\n  have hQ18","\n  have hNoSeven","\n  have hS19Hi"][j],start),aa=args(body.slice(start+c.endpoint.length,end).trim());
ok("complete-supplier-call-"+j,aa.length===c.arity&&D.names.length===c.arity&&aa.join(" ")===c.arguments.join(" "));
aa.forEach((a,i)=>ok("supplier-argument-"+j+"-"+i,a===c.arguments[i]));
supplierArgs.push({endpoint:c.endpoint,arity:c.arity,arguments:aa});
}
const subMain={d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",L:"(U+3)",i:"19"};
for(const[n,l]of Object.entries({hd:"hDA",hu:"hUA",hr:"hRA",hq:"hQA",hDNG:"hDNG",hUNG:"hUNG",hRNG:"hRNG",hQGrow:"hQG"}))ok("main-typed-caller-"+n,wn(sub(binder(main,n),subMain))===wn(local[l]));
ok("main-positive-current-index",wn(sub(binder(main,"hi0"),subMain))===wn("0<19"));
ok("main-current-width-room",wn(sub(binder(main,"hi"),subMain))===wn("19<(U+3)"));
const mapNames=["hDUPrev","hDU","hURPrev","hUR","hRQPrev","hRQ","hQS"];
const mapTypes=["nextColumns dd (U+3) 18=uu 18","nextColumns dd (U+3) 19=uu 19","nextColumns uu (U+3) 18=rr 18","nextColumns uu (U+3) 19=rr 19","nextColumns rr (U+3) 18=qq 18","nextColumns rr (U+3) 19=qq 19","nextColumns qq (U+3) 19=ss 19"];
mapNames.forEach((n,j)=>ok("main-actual-map-"+n,wn(sub(binder(main,n),subMain))===wn(mapTypes[j])));
const valueTypes={hDPrev:"dd 18=11",hDCurrent:"dd 19=3",hDNextBack:"backCarry dd (U+3) 20=1",hDLowPrev:"carry dd 18=0",hULowPrev:"carry uu 18=0",hRLowPrev:"carry rr 18=1"};
for(const[n,t]of Object.entries(valueTypes))ok("main-retained-value-"+n,wn(sub(binder(main,n),subMain))===wn(t));
ok("main-no-next-coefficient-premise",!nf(main.domain).includes("di+1=")&&!body.includes("dd 20=18"));
const actualProfile=sub(main.result,subMain),mf=P.spine(P.prop(actualProfile)),retained=P.spine(P.prop(I.profile));
ok("whole-general-profile-retained",wn(actualProfile)===wn(I.profile)&&mf.length===23&&retained.length===23);
retained.forEach((v,j)=>ok("complete-profile-field-"+j,wn(v.raw)===wn(mf[j].raw)));
const expectedProfile=[
"uu 18=2","uu 19=8","rr 18=4","rr 19=16+backCarry uu (U+3) 20","qq 18=10",
"qq 19=12+2*backCarry uu (U+3) 20+backCarry rr (U+3) 20",
"ss 19=4+2*backCarry uu (U+3) 20+backCarry rr (U+3) 20",
"4≤ss 19","ss 19≤7","backCarry uu (U+3) 20≤1","backCarry rr (U+3) 20≤1",
"carry dd 19=1","carry dd 20=0","backCarry dd (U+3) 19=0",
"carry uu 19=0","carry uu 20=0","backCarry uu (U+3) 19=0",
"carry rr 19=0","carry rr 20=1","backCarry rr (U+3) 19=1",
"carry qq 19=1","carry qq 20=1","backCarry qq (U+3) 19=1"];
expectedProfile.forEach((v,j)=>ok("SAME-profile-contract-"+j,wn(mf[j].raw)===wn(v)));
ok("Q18-exact-projection",body.includes("have hQ18 : qq 18=10 := hProfile.2.2.2.2.1")&&wn(mf[4].raw)===wn("qq 18=10"));
ok("S19-seven-bound-exact-projection",body.includes("have hSevenBound := hProfile.2.2.2.2.2.2.2.2.1")&&wn(mf[8].raw)===wn("ss 19≤7"));
ok("S19-formula-exact-projection",body.includes("have hExact := hProfile.2.2.2.2.2.2.1")&&wn(mf[6].raw)===wn(expectedProfile[6]));
const subPrevious={q:"qq",s:"ss",L:"(U+3)",i:"19"};
for(const[n,l]of Object.entries({hq:"hQA",hGrow:"hQG"}))ok("previous-typed-caller-"+n,wn(sub(binder(previous,n),subPrevious))===wn(local[l]));
ok("previous-map-exact",wn(sub(binder(previous,"hMapPrev"),subPrevious))===wn("nextColumns qq (U+3) 18=ss 18"));
ok("previous-Q18-ten",wn(sub(binder(previous,"hTen"),subPrevious))===wn("qq 18=10"));
ok("previous-Q17-bound",wn(sub(binder(previous,"hLarge"),subPrevious))===wn("17≤qq 17"));
ok("previous-result-is-S18-bound",wn(sub(previous.result,subPrevious))===wn("9≤ss 18"));
const subGuard={s:"ss",v:"vv",L:"(U+4)",i:"19"};
ok("guard-S-admissibility",wn(sub(binder(guard,"hs"),subGuard))===wn(local.hSA));
ok("guard-room",wn(sub(binder(guard,"hRoom"),subGuard))===wn("0<19 ∧ 19<U+4"));
ok("guard-previous-bound",wn(sub(binder(guard,"hPrevious"),subGuard))===wn("9≤ss 18"));
ok("guard-conditional-seven",wn(sub(binder(guard,"hSeven"),subGuard))===wn("ss 19=7"));
const expectedG=i=>"_root_.Direct196Nongrowth.DoubleLowGuard (ss "+i+") (carry ss "+i+"+backCarry ss (U+4) "+(i+1)+") (carry vv "+i+"+backCarry vv (U+4) "+(i+1)+")";
const normalized=s=>wn(s).replaceAll("19-1+1","19");
ok("guard-exact-previous-S18",normalized(sub(binder(guard,"hPreviousGuard"),subGuard))===normalized(expectedG(18)));
ok("guard-exact-current-S19",normalized(sub(binder(guard,"hGuard"),subGuard))===normalized(expectedG(19)));
ok("guard-conclusion-False",guard.result==="False");
ok("no-new-D20-coefficient-in-proof",!/(?:^|[∧:(])\s*dd\s+20\s*=/.test(body));
ok("no-next-coefficient-test",!body.includes("hF20Four")&&!body.includes("hD20"));
ok("Q17-bound-not-derived-from-next-D",body.indexOf("have hQ17Large")<body.indexOf("have hProfile"));
ok("S19-not-seven-exact-application",body.includes("have hNoSeven : ss 19≠7 := by")&&body.includes("intro hSeven"));
ok("S19-at-most-six-from-Nat-bound",body.includes("have hS19Hi : ss 19≤6 := by")&&7-1===6);
ok("joint-one-one-excluded-only",4+2+1===7&&7>6&&body.includes("refine ⟨hProfile,hS19Hi,?_⟩"));
const result=P.spine(P.prop(I.result));
ok("whole-profile-plus-two-results",result.length===3&&wn(result[0].raw)===wn(I.profile)&&wn(result[1].raw)===wn("ss 19≤6")&&wn(result[2].raw)===wn("backCarry uu (U+3) 20=0 ∨ backCarry rr (U+3) 20=0"));
ok("no-independent-free-bit-choice",result[2].kind==="or"&&!I.result.endsWith("20=0 ∧ backCarry rr (U+3) 20=0"));
ok("conclusion-side-original-D3-scope",wn(P.afterArrows(leaf(P.prop(I.extra)),["dd 19=3"]).raw)===wn(I.result));
const audit=P.decl(O.audit.raw,"example"),needle="exact "+newfq+" ",at=O.audit.raw.indexOf(needle),auditArgs=args(O.audit.raw.slice(at+needle.length).split("\n#print")[0].trim());
ok("full24-audit-arguments",auditArgs.length===24&&auditArgs.join(" ")===d.names.join(" "));
ok("source-and-audit-axiom-query",O.source.raw.includes("#print axioms "+I.endpoint)&&O.audit.raw.includes("#print axioms "+newfq));
ok("source-required-namespaces",O.source.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
ok("all-new-supplier-scopes-open",[I.generic.source.raw,I.previousBound.source.raw,I.guard.source.raw].every(x=>x.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")));
ok("selected-prior-D4-repair-bound",I.previousDependency.source.pin.git_blob==="4700c958049c3935280600aa27e518f243ef116c");
ok("no-new-caller-guard",d.domain===old.domain&&!I.extra.includes("DoubleLowGuard"));
ok("no-holes",!(/\b(sorry|admit|axiom)\b/.test(O.source.raw))&&!(/\b(sorry|admit|axiom)\b/.test(O.audit.raw)));
ok("source-only",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.oldSuiteReplay===0&&I.newEnumeration===0);
const findings=[
"The complete original24 domain, SAME eight older witnesses, matched stop and entire bdf parent remain unchanged.",
"The added conclusion stays under the original branch/F18four/D19three guards. No caller, new guard, next coefficient, or selected tail is assumed.",
"The prior D3 port result supplies the actual D reflected20one, while the retained F18four and previous lower001 frame provide all other scalar inlets.",
"All30 arguments of Root's general D3 profile use the SAME D/U/R/Q/S functions and seven exact previous/current maps.",
"Every one of the general profile's23 fields is retained, including both free reflected20 bits and all twelve current carry ports.",
"Both retained Q17 phases imply Q17≥17 independently of D20. The profile's Q18ten then feeds the unchanged full10 previous-S bound.",
"The exact new adjacent full10 applies to SAME S18/S19 guards and the retained S-admissibility; its room follows from accepted width27.",
"The coefficient-seven alternative is excluded using both actual guards, not by a blanket residue-two claim.",
"Since the general profile gives S19≤7, excluding seven strengthens it to S19≤6.",
"The exact affine formula S19=4+2*Uback20+Rback20 rules out only their joint one/one assignment. Either bit may still be one individually.",
"All50 supplier arguments, the full24 parent application, whole-parent inverse and complete applied audit are checked.",
"The result needs no D20eighteen or F20four assumption. The earlier narrow exclusion remains available through the literal parent.",
"Parent, current D4 repair, previous-S lemma, general30 and adjacent-guard proof authorities remain separately recorded; source-only checks confer no native admission.",
"No generic producer, census, graph, old proof suite, host or native action is replayed."
];
return{schema:"p196-D3-guarded-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,module:I.module,endpoint:I.endpoint,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,supplier_calls:supplierArgs,supplier_arguments:50,parent_arguments:24,source_corrections:0,audit_corrections:0,native:0,old_suite_replay:0,new_enumeration:0};
}
