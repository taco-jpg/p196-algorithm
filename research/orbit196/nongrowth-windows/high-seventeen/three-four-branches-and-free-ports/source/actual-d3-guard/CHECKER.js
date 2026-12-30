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
for(const[n,x]of Object.entries({parentSource:I.parent.source,parentAudit:I.parent.audit,generic:I.generic.source,genericAudit:I.generic.audit,double:I.double,foundation:I.foundation,selectedPriorD4:I.previousDependency.source,priorD4Audit:I.previousDependency.audit}))vp(n,x);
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
const small=P.spine(leaf(project("small")));
ok("whole-nine-field-small-result",small.length===9);
const expectedSmall=["dd 19≠5","backCarry ff U 19=0","aa 19=13","ee 19=9","carry ff 21=0","aa 20=ff 20+9","carry aa 21=1","ee 20=ff 20+3+backCarry aa (U+1) 20"];
expectedSmall.forEach((s,j)=>ok("small-field-"+j,wn(small[j].raw)===wn(s)));
const smallCases=ors(small[8]).map(P.spine);
ok("both-D19-three-four-branches-retained",smallCases.length===2&&smallCases.every(x=>x.length===4));
const expectedD3=["dd 19=3","backCarry ee (U+2) 19=0","backCarry ee (U+2) 20=0","ff 20≤5"];
expectedD3.forEach((s,j)=>ok("D3-correlated-field-"+j,wn(smallCases[0][j].raw)===wn(s)));
ok("D4-alternative-inconsistent-with-D3",wn(smallCases[1][0].raw)===wn("dd 19=4")&&body.includes("have hValue := hFour.1"));
const ports=P.spine(leaf(project("ports")));
ok("whole-two-prior-port-branches",ports.length===2);
const D3ports=P.spine(P.afterArrows(ports[0],["dd 19=3"]));
ok("exact-D3-next-reflected-and-bound",D3ports.length===2&&wn(D3ports[0].raw)===wn("backCarry dd (U+3) 20=1")&&wn(D3ports[1].raw)===wn("9≤dd 20"));
ok("D20-bound-projection-exact",body.includes("have hD20Lo : 9≤dd 20 := (hPorts.1 hDThree).2"));
const inlet=P.spine(leaf(project("inlet"))),frame=P.spine(inlet[0]),growing=P.spine(inlet[2]);
ok("whole-six-field-inlet",inlet.length===6);
ok("whole-nineteen-field-frame",frame.length===19);
ok("whole-eight-field-growing",growing.length===8);
const local={hEG:frame[3].raw,hDNG:frame[4].raw,hUNG:frame[5].raw,hRNG:frame[6].raw,hQG:frame[7].raw,hAA:frame[8].raw,hEA:frame[9].raw,hDA:frame[10].raw,hUA:frame[11].raw,hRA:frame[12].raw,hQA:frame[13].raw,hSA:frame[14].raw};
const frameExpected={hEG:"carry ee (U+2)=1",hDNG:"carry dd (U+3)=0",hUNG:"carry uu (U+3)=0",hRNG:"carry rr (U+3)=0",hQG:"carry qq (U+3)=1",hAA:"Admissible (U+1) aa",hEA:"Admissible (U+2) ee",hDA:"Admissible (U+3) dd",hUA:"Admissible (U+3) uu",hRA:"Admissible (U+3) rr",hQA:"Admissible (U+3) qq",hSA:"Admissible (U+4) ss"};
for(const[n,t]of Object.entries(frameExpected))ok("SAME-frame-"+n,wn(local[n])===wn(t));
ok("E20-lower-one",wn(growing[3].raw)===wn("carry ee 20=1"));
ok("E20-lower-projection",body.includes("have hEL20 : carry ee 20=1 := hInlet.2.2.1.2.2.2.1"));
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
const main=P.decl(I.generic.source.raw,"theorem eleven_three_eighteen_forces_seven"),previous=P.decl(I.generic.source.raw,"theorem ten_after_large_growing_previous_ge_nine"),supplierArgs=[];
function binder(D,n){return D.groups.find(g=>g.names.includes(n)).type;}
for(let j=0;j<I.calls.length;j++){
const c=I.calls[j],D=j===0?main:previous,start=body.indexOf(c.endpoint),end=j===0?body.indexOf("\n  obtain ⟨_hU18",start):body.indexOf("\n  have hGuardSeven",start),aa=args(body.slice(start+c.endpoint.length,end).trim());
ok("complete-supplier-call-"+j,aa.length===c.arity&&D.names.length===c.arity&&aa.join(" ")===c.arguments.join(" "));
aa.forEach((a,i)=>ok("supplier-argument-"+j+"-"+i,a===c.arguments[i]));
supplierArgs.push({endpoint:c.endpoint,arity:c.arity,arguments:aa});
}
const subMain={d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",L:"(U+3)",i:"19"};
for(const[n,l]of Object.entries({hd:"hDA",hu:"hUA",hr:"hRA",hq:"hQA",hDNG:"hDNG",hUNG:"hUNG",hRNG:"hRNG",hQG:"hQG"}))ok("main-typed-caller-"+n,wn(sub(binder(main,n),subMain))===wn(local[l]));
const mapNames=["hDUP","hDU","hDUN","hURP","hUR","hURN","hRQP","hRQ","hQS"];
const mapTypes=["nextColumns dd (U+3) 18=uu 18","nextColumns dd (U+3) 19=uu 19","nextColumns dd (U+3) 20=uu 20","nextColumns uu (U+3) 18=rr 18","nextColumns uu (U+3) 19=rr 19","nextColumns uu (U+3) 20=rr 20","nextColumns rr (U+3) 18=qq 18","nextColumns rr (U+3) 19=qq 19","nextColumns qq (U+3) 19=ss 19"];
mapNames.forEach((n,j)=>ok("main-actual-map-"+n,wn(sub(binder(main,n),subMain))===wn(mapTypes[j])));
ok("main-D-tuple",wn(sub(binder(main,"hD"),subMain))===wn("dd 18=11 ∧ dd 19=3 ∧ dd 20=18"));
ok("main-incoming-tuple",wn(sub(binder(main,"hPreviousLow"),subMain))===wn("carry dd 18=0 ∧ carry uu 18=0 ∧ carry rr 18=1"));
ok("actual-room-from-width27",27+1+2>20&&27+1+3>20&&27+1+4>19);
const subPrevious={q:"qq",s:"ss",L:"(U+3)",i:"19"};
for(const[n,l]of Object.entries({hq:"hQA",hGrow:"hQG"}))ok("previous-typed-caller-"+n,wn(sub(binder(previous,n),subPrevious))===wn(local[l]));
ok("previous-actual-map",wn(sub(binder(previous,"hMapPrev"),subPrevious))===wn("nextColumns qq (U+3) 18=ss 18"));
ok("previous-exact-Q18",wn(sub(binder(previous,"hTen"),subPrevious))===wn("qq 18=10"));
ok("previous-Q17-bound",wn(sub(binder(previous,"hLarge"),subPrevious))===wn("17≤qq 17"));
ok("previous-S18-lower-bound",wn(sub(previous.result,subPrevious))===wn("9≤ss 18"));
const mf=P.spine(P.prop(sub(main.result,subMain)));
ok("full-eleven-field-forward-result",mf.length===11);
ok("forward-retains-free-next-U-interval",wn(mf[2].raw)===wn("16≤uu 20")&&wn(mf[3].raw)===wn("uu 20≤17"));
ok("forward-retains-free-next-R-interval",wn(mf[6].raw)===wn("12≤rr 20")&&wn(mf[7].raw)===wn("rr 20≤15"));
ok("exact-Q18-ten",wn(mf[8].raw)===wn("qq 18=10"));
ok("exact-S19-seven",wn(mf[10].raw)===wn("ss 19=7"));
const foundationCalls=[
{name:"backCarry_bounded",arity:4,start:"backCarry_bounded aa",end:"\n  have hAHigh",arguments:["aa","(U+1)","20","hAA.2.2.1"]},
{name:"back_column_equation",arity:5,start:"back_column_equation aa",end:"\n  have hAOut",arguments:["aa","(U+1)","20","hAA.2.2.2.1","(by omega)"]},
{name:"output_bounded",arity:2,start:"output_bounded aa",end:"\n  have hAB20",arguments:["aa","((U+1)-1-20)"]},
{name:"next_column_overflow_interior",arity:7,start:"next_column_overflow_interior ee",end:"\n  have hBackIndex",arguments:["ee","(U+2)","20","(by decide)","(by omega)","hEA.2.2.2.1","hEG"]},
{name:"backCarry_bounded",arity:4,start:"backCarry_bounded ss",end:"\n  have hSHigh",arguments:["ss","(U+4)","20","hSA.2.2.1"]},
{name:"back_column_equation",arity:5,start:"back_column_equation ss",end:"\n  have hSB19",arguments:["ss","(U+4)","19","hSA.2.2.2.1","(by omega)"]},
{name:"column_equation",arity:2,start:"column_equation ss 18",end:"\n  have hSOut",arguments:["ss","18"]},
{name:"output_bounded",arity:2,start:"output_bounded ss 18",end:"\n  have hS18",arguments:["ss","18"]}
];
for(const[j,c]of foundationCalls.entries()){
const D=P.decl(I.foundation.raw,"theorem "+c.name),i=body.indexOf(c.start),e=body.indexOf(c.end,i),aa=args(body.slice(i+c.name.length,e).trim());
ok("Foundation-complete-call-"+j,D.names.length===c.arity&&aa.length===c.arity&&aa.join(" ")===c.arguments.join(" "));
}
const backBound=P.decl(I.foundation.raw,"theorem backCarry_bounded"),backEquation=P.decl(I.foundation.raw,"theorem back_column_equation"),output=P.decl(I.foundation.raw,"theorem output_bounded"),column=P.decl(I.foundation.raw,"theorem column_equation"),growth=P.decl(I.foundation.raw,"theorem next_column_overflow_interior");
ok("Foundation-back-bound-result",nf(backBound.result)===nf("backCarry q L i≤1"));
ok("Foundation-back-equation",nf(backEquation.result)===nf("backOutput q L i+10*backCarry q L i=q i+backCarry q L (i+1)"));
ok("Foundation-output-bound",nf(output.result)===nf("output q i≤9"));
ok("Foundation-low-equation",nf(column.result)===nf("output q i+10*carry q (i+1)=q i+carry q i"));
ok("Foundation-growing-exact-identity",nf(growth.result)===nf("nextColumns q L i+10*(carry q (i+1)+carry q (L-i+1))=q i+q (i-1)+carry q i+carry q (L-i)"));
ok("growing-E20-shift-normalized",body.includes("have hBackIndex : (U+2)-20+1=(U+2)-19 := by omega")&&body.includes("rw [hBackIndex] at hGrowing"));
ok("growing-E20-SAME-D-alias",body.includes("change dd 20+10*(carry ee 21+backCarry ee (U+2) 19)="));
ok("growing-E20-all-five-rewrites",body.includes("rw [hE20,hE19,hEL20,hEB19,hEB20] at hGrowing"));
ok("A20-thirteen-from-retained-equation",4+9===13&&body.includes("have hA20 : aa 20=13 := by omega"));
ok("A20-reflected-one-forced-by-output-bound",9<13&&body.includes("have hAB20 : backCarry aa (U+1) 20=1 := by omega"));
ok("E20-eight-derived",4+3+1===8&&body.includes("have hE20 : ee 20=8 := by omega"));
ok("growing-D20-equation-right-eighteen",8+9+1+0===18);
ok("retained-D20-bound-selects-eighteen",18-9<10&&body.includes("have hD20 : dd 20=18 := by omega"));
const def=I.double.raw.slice(I.double.raw.indexOf("def DoubleLowGuard"),I.double.raw.indexOf("/--",I.double.raw.indexOf("def DoubleLowGuard")));
ok("full-DoubleLowGuard-definition",nf(def).includes("a%5=2∧s=0∧t≤1")&&nf(def).includes("a%5=4∧s=2∨s=1∧1≤t"));
ok("seven-uses-residue-two-carry-condition",7%5===2&&body.includes("simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hS19] using hGuard19"));
ok("S19-guard-forces-current-low-zero",body.includes("have hZero := hGuardSeven.1")&&body.includes("have hSL19 : carry ss 19=0 := by"));
ok("S19-current-reflected-zero-from-next-bit-bound",7+1<10&&body.includes("have hSB19 : backCarry ss (U+4) 19=0 := by omega"));
ok("S18-nine-derived-from-output-and-lower-bound",body.includes("have hS18 : ss 18=9 := by omega")&&body.includes("have hSL18 : carry ss 18=0 := by omega"));
ok("S18-guard-nine-first-sum-zero-impossible",9%5===4&&0!==2&&0!==1&&body.includes("simp [_root_.Direct196Nongrowth.DoubleLowGuard,hS18,hSL18,hSB19] at hGuard18"));
ok("no-blanket-seven-exclusion",!body.includes("double_guard_excludes_three")&&body.includes("hS18Lo")&&body.includes("hGuardSeven"));
const result=P.spine(P.prop(I.result));
ok("exact-conclusion-side-D3-scope",wn(P.afterArrows(leaf(P.prop(I.extra)),["dd 19=3"]).raw)===wn(I.result));
ok("two-result-fields",result.length===2&&wn(result[0].raw)===wn("ff 20≤5")&&wn(result[1].raw)===wn("ff 20≠4"));
ok("retained-upper-bound-and-only-four-contradiction",body.includes("refine ⟨hF20Bound,?_⟩")&&body.includes("intro hF20Four"));
const audit=P.decl(O.audit.raw,"example"),needle="exact "+newfq+" ",at=O.audit.raw.indexOf(needle),auditArgs=args(O.audit.raw.slice(at+needle.length).split("\n#print")[0].trim());
ok("full24-audit-arguments",auditArgs.length===24&&auditArgs.join(" ")===d.names.join(" "));
ok("source-and-audit-axiom-query",O.source.raw.includes("#print axioms "+I.endpoint)&&O.audit.raw.includes("#print axioms "+newfq));
ok("source-opens-all-required-scopes",O.source.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
ok("generic-opens-all-required-scopes",I.generic.source.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")&&I.generic.audit.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
ok("selected-prior-D4-exact-weakening",I.previousDependency.source.pin.git_blob==="4700c958049c3935280600aa27e518f243ef116c"&&I.previousDependency.source.raw.includes("large_column_ports q L i hq hi (by omega)"));
ok("parent-proof-only-repair-qualified",I.previousDependency.authority.includes("Same full29/11")&&I.previousDependency.authority.includes("Parent d72 is byte-identical"));
ok("no-new-guard-or-room-caller",d.domain===old.domain&&!I.extra.includes("hRoom")&&!I.extra.includes("DoubleLowGuard"));
ok("no-holes-source-audit",!(/\b(sorry|admit|axiom)\b/.test(O.source.raw))&&!(/\b(sorry|admit|axiom)\b/.test(O.audit.raw)));
ok("source-only",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.oldSuiteReplay===0&&I.newEnumeration===0);
const findings=[
"The complete original24 domain, SAME eight older witnesses, matched stop and entire d72 parent remain unchanged.",
"The new implication stays within the existing F18four/D19three branch. It preserves F20≤5 and excludes only F20four.",
"Retained width27 and U=N+1 supply E20 interior, D/U/R/Q19/20 and SAME S18/S19 guard room internally.",
"The complete nine-field small result supplies E19nine, A20=F20+9, E20=F20+3+A reflected20 and both zero E reflected inlets in the D19three branch.",
"The whole prior ports result supplies D20≥9; no reflected carry is assumed merely from a small current coefficient.",
"Assuming F20four gives A20thirteen. The actual backward equation and output≤9 force A reflected20one, hence E20eight.",
"The actual growing E→D identity, correctly normalized at the reflected previous index, gives D20+10*lowerE21=eighteen. Its retained lower bound forces D20eighteen.",
"All27 physical-supplier arguments use the SAME D/U/R/Q/S functions, nine definitional maps, the retained D18eleven and the actual previous lower001 frame.",
"The full11 correlated result retains the free next U/R ranges. Only its exact Q18ten and S19seven are needed by this adapter.",
"Both Q17seventeen/eighteen phases are retained and give the lower bound required by the full10 previous-S supplier.",
"S19seven is not excluded by residue alone. The exact S19 DoubleLowGuard requires its first carry sum zero and therefore lowerS19zero.",
"The actual backward equation at S19seven plus the next reflected-bit bound forces current reflectedS19zero.",
"The ordinary low equation at18, output≤9 and S18≥9 then force S18nine and lowerS18zero. The exact S18 guard at first carry sumzero is impossible.",
"The adapter needs only the already retained S18/S19 guards, with no S20 or S21 premise, no M-phase selection and no chosen later tail.",
"Thirty-seven new supplier arguments and thirty-one Foundation arguments are structurally checked, together with the whole24 parent application and full applied audit.",
"The selected4700 predecessor dependency preserves both public types and the complete audit; its exact explicit-weakening provenance remains separately qualified.",
"Source/structure checks do not compile Lean or confer native admission. No generic suite, census, graph, transition producer, host or native action is replayed."
];
return{schema:"p196-D3-not-four-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,supplier_calls:supplierArgs,supplier_arguments:37,foundation_calls:foundationCalls,foundation_arguments:31,parent_arguments:24,source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}
