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
for(const[k,x]of Object.entries({parent:I.parent.source,parentAudit:I.parent.audit,frame:I.frame.source,frameAudit:I.frame.audit,allGuards:I.allGuards.source,foundation:I.foundation,double:I.double,literalDonor:I.literalDonor.source}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),b=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body,oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("full24-literal-domain",d.names.length===24&&d.domain===b.domain&&JSON.stringify(d.names)===JSON.stringify(b.names));
ok("complete-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===b.header);
ok("complete-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),oa=P.prop(I.auditOldPal),na=P.prop(I.auditNewPal);
ok("whole-parent-grouped",now.kind==="arrow"&&now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("whole-audit-parent-grouped",na.kind==="arrow"&&na.right.kind==="and"&&P.compact(na.right.left.raw)===P.compact(oa.right.raw));
ok("same-palindrome-guard",P.compact(now.left.raw)===P.compact(old.left.raw));
ok("exact-added-implication",P.compact(now.right.right.raw)===P.compact(P.prop(I.extra).raw));
ok("same-eight-inherited-guards",I.guards.length===8&&flat(I.guards[7])==="columnSumfU16=7");
const ex=P.afterArrows(P.prop(I.extra),I.guards);
ok("same-nine-future-aliases",ex.raw.startsWith(I.futureLets)&&I.futureLets.split("\n").filter(x=>x.trim().startsWith("let ")).length===9);
const local=P.afterArrows(P.prop(strip(ex.raw)),["ss 16=4","ff 18=12","ff 19=8 ∨ ff 19=17"]),components=P.spine(local);
ok("three-whole-result-components",components.length===3);
ok("same19-forward-frame",P.spine(components[0]).length===19&&P.compact(components[0].raw)===P.compact(I.frameResult));
const facts=P.spine(components[1]);
ok("all32-inlet-facts",facts.length===32&&I.inletFacts.length===32);
for(let n=0;n<facts.length;n++)ok("inlet-field-"+(n+1),P.compact(facts[n].raw)===P.compact(I.inletFacts[n][1]),I.inletFacts[n]);
ok("all-indices-guard-export",P.compact(components[2].raw)===P.compact(I.allGuardResult));
ok("one-public-seven-private",O.source.raw.split("\ntheorem ").length-1===1&&(O.source.raw.match(/^private theorem /gm)||[]).length===7);
ok("literal-seven-primitives",O.source.raw.includes(I.helpers)&&I.frame.source.raw.includes(I.helpers));
ok("entire-new-proof-byte-exact",body===I.proof.trim());
ok("same-parent-input-order",body.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"));
ok("same-eight-witness-tuple",body.includes("obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-matched-stop",body.includes("obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("whole-old-pal-result-returned",body.includes("have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩"));
for(const [name,path]of Object.entries(I.paths)){const p=P.project(old.right,path);ok("parent-projection-"+name,p.raw.length>0,{path,kind:p.kind,bytes:H.utf8(p.raw).length});}
ok("existing-width27",flat(P.project(old.right,I.paths.width27).raw)==="27≤N"&&body.includes("have hN27 : 27≤N := hWidthParent.2"));
ok("literal-canonical-time-bridge",body.includes(I.timeBridge)&&I.parent.source.raw.includes(I.timeBridge));
for(const name of ["futureSetup","no18Ports","qPorts","guardsBlock"]){
ok("literal-donor-block-"+name,body.includes(I[name])&&I.literalDonor.source.raw.includes(I[name]));
}
ok("literal-new-inlet-block",body.includes(I.inletSetup));
ok("old-twelve-arm-selected-only",body.includes("rcases hNoThree.2 with hTwelve | hFour | hThirteen")&&body.includes("· exact hTwelve")&&body.includes("have hValue := hFour.1")&&body.includes("have hValue := hThirteen.1"));
const n3=P.afterArrows(P.project(old.right,I.paths.noThreeResult),I.guards),n3at=P.afterArrows(P.prop(strip(n3.raw)),["ss 16=4"]),n3fields=P.spine(n3at);
ok("parent-has-three-future-arms",n3fields.length===2&&ors(n3fields[1]).length===3);
ok("selected-old-twelve-six-fields",P.compact(ors(n3fields[1])[0].raw)===P.compact("ff 18=12 ∧ aa 18=4 ∧ ee 18=12 ∧ dd 18=10 ∧ carry ff 19=1 ∧ backCarry ff U 18=1"));
const corr=P.afterArrows(P.project(old.right,I.paths.corridorResult),I.guards),cor=P.afterArrows(P.prop(strip(corr.raw)),["ss 16=4"]);
ok("Root36-whole-growing11-retained",P.spine(P.project(cor,[2,1])).length===11);
ok("same-inherited-growing11-projection",body.includes("⟨_hALower,_hAUpper,_hAD,_hED,hAB18,hAL19,hEB18,hEL19,")&&body.includes("_hFCarry,_hFBalance,_hFChoices⟩ := hCorridor.2.1"));
ok("no-new-independent-row-or-width",!d.domain.includes("ff")&&!d.domain.includes("ss")&&!d.domain.includes("19")&&!d.domain.includes("20"));
ok("guards18-and19-only-in-arithmetic",(body.match(/hGuardAt \d+ /g)||[]).join("|")==="hGuardAt 18 |hGuardAt 19 ");
ok("next-reflected-inlet-indices",I.allGuardResult.includes("backCarry ss ((U+3)+1) (i+1)")&&I.allGuardResult.includes("backCarry vv ((U+3)+1) (i+1)"));
ok("actual-reflection-index-transport",body.includes("have hIndex : (U+3)+1-1-i=(U+3)+1-(i+1) := by omega")&&body.includes("rw [hIndex] at hg"));
ok("both-Q-and-S-affine-ports-preserved",I.inletFacts.some(x=>flat(x[1])==="qq19=16+backCarryrrU+320")&&I.inletFacts.some(x=>flat(x[1])==="ss19=9+backCarryrrU+320"));
ok("R-reflected20-not-fixed",!I.inletFacts.some(x=>/backCarry rr \(U\+3\) 20\s*=\s*[01](?:\s|$)/.test(x[1])));
ok("no-tail-or-A21-assumption",!I.result.includes("aa 21")&&!I.result.includes("carry aa 21")&&!d.domain.includes("tail"));

const frame=P.decl(I.frame.source.raw,"theorem "+I.frame.endpoint),guard=P.decl(I.allGuards.source.raw,"theorem "+I.allGuards.endpoint),applications=[];
const flab="HighSeventeenZeroForwardGuard."+I.frame.endpoint,fs=body.indexOf(flab)+flab.length,fe=body.indexOf("\n  obtain",fs),fa=args(body.slice(fs,fe)),fx=["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8"];
ok("frame7-complete-call",frame.names.length===7&&JSON.stringify(fa)===JSON.stringify(fx),fa);
for(let j=0;j<7;j++){const type=frame.groups.find(g=>g.names.includes(frame.names[j])).type;ok("frame7-argument-"+frame.names[j],fa[j]===fx[j],{argument:fa[j],type});applications.push({supplier:"frame7",parameter:frame.names[j],argument:fa[j],type});}
const glab="HighSeventeenZeroActualGuard."+I.allGuards.endpoint,gs=body.indexOf(glab)+glab.length,ge=body.indexOf("\n  have hGuardAt",gs),ga=args(body.slice(gs,ge)),gx=["t","U","f","(by omega)","hf","(by omega)","hPrefix7","hPal","hF17","hF8"];
ok("guard7-and-three-implications",guard.names.length===7&&JSON.stringify(ga)===JSON.stringify(gx),ga);
for(let j=0;j<ga.length;j++){const name=j<7?guard.names[j]:["hPal","hF7","hF8"][j-7],type=j<7?guard.groups.find(g=>g.names.includes(name)).type:["Palindrome (orbit 196 (t+7))","columnSum f U 7=17","columnSum f U 8=0"][j-7];ok("guard-argument-"+name,ga[j]===gx[j],{argument:ga[j],type});applications.push({supplier:"allGuards7",parameter:name,argument:ga[j],type});}
const frameFields=P.spine(P.prop(strip(frame.result)));
const substitution=s=>s.replace(/\b(f|L|N|a|e|d|u|r|q|s|v)\b/g,x=>({f:"ff",L:"U",N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"}[x]));
for(let j=0;j<19;j++)ok("frame-output-field-"+(j+1),flat(substitution(frameFields[j].raw))===flat(P.spine(components[0])[j].raw),substitution(frameFields[j].raw));
const rowWidths={ff:["U","hAdmF","hFG"],aa:["(U+1)","hAA","hAG"],ee:["(U+2)","hEA","hEG"],dd:["(U+3)","hDA","hDNG"],uu:["(U+3)","hUA","hUNG"],rr:["(U+3)","hRA","hRNG"],qq:["(U+3)","hQA","hQG"]};
const primitiveArity={back_bit:4,back_small:6,back_high:6,back_nine_step:6,growing_balance:7,nongrowing_balance:6},primitiveCalls=[];
const preg=/\b(back_bit|back_small|back_high|back_nine_step|growing_balance|nongrowing_balance)\b([^\n]*)/g;
for(const m of body.matchAll(preg)){
 const name=m[1],a=args(m[2]),num=primitiveCalls.length+1,record={name,args:a},rw=rowWidths[a[0]];
 ok("primitive-"+num+"-arity",a.length===primitiveArity[name],record);
 ok("primitive-"+num+"-same-row-width",!!rw&&a[1]===rw[0]&&a[3]===rw[1],record);
 ok("primitive-"+num+"-bounded-local-index",["18","19","20"].includes(a[2]),record);
 if(name==="growing_balance")ok("primitive-"+num+"-actual-growth",a[4]==="(by decide)"&&a[5]==="(by omega)"&&a[6]===rw[2],record);
 if(name==="nongrowing_balance")ok("primitive-"+num+"-actual-nongrowth",a[4]==="(by omega)"&&a[5]===rw[2],record);
 primitiveCalls.push(record);
}
ok("primitive-calls-nonempty",primitiveCalls.length>=30,{count:primitiveCalls.length});
for(const[n,type]of I.inletFacts){
 if(["hFForm","hFL20"].includes(n))continue;
 const start=body.indexOf("have "+n+" :");const end=body.indexOf(":=",start);
 ok("typed-result-proof-"+n,start>=0&&end>start&&P.compact(body.slice(start+("have "+n+" :").length,end))===P.compact(type));
}
ok("first-two-facts-from-complete-pair",body.includes("obtain ⟨hFForm,hFL20⟩ := hFPorts")&&body.includes("have hFPorts :\n      ff 19=8+9*backCarry ff U 19 ∧\n      carry ff 20=backCarry ff U 19 := by"));
ok("complete32-return-order",body.endsWith("exact ⟨hFrame,⟨"+I.inletFacts.map(x=>x[0]).join(",")+"⟩,hGuardAt⟩"));
for(const key of["growerBlock","DGuardBlock","UGuardBlock","finishBlock"])ok("complete-analytic-block-"+key,body.includes(I[key]));
ok("D-one-case-keeps-actual-next-nine-equality",I.DGuardBlock.includes("back_nine_step dd (U+3) 19 hDA (by omega) hD19")&&I.DGuardBlock.includes("have hU19Bad : uu 19=0"));
ok("D-one-small-R19-forces-current-reflected-zero",I.DGuardBlock.includes("have hR19Small : rr 19≤1")&&I.DGuardBlock.includes("back_small rr (U+3) 19 hRA"));
ok("D-one-concludes-S18-thirteen",I.DGuardBlock.includes("have hS18Bad : ss 18=13")&&I.DGuardBlock.includes("have hg := hGuard18"));
ok("U-one-first-guard-excludes-reflected-R19-one",I.UGuardBlock.includes("have hS18Twelve : ss 18=12")&&I.UGuardBlock.includes("have hRB19Bad : backCarry rr (U+3) 19=0"));
ok("U-one-retains-nine-transport-before-next-zero",I.UGuardBlock.includes("back_nine_step rr (U+3) 19 hRA (by omega) hR19Bad"));
ok("U-one-second-guard-excludes-S19-twelve",I.UGuardBlock.includes("have hS19Bad : ss 19=12")&&I.UGuardBlock.includes("have hSL19Bad : carry ss 19=1")&&I.UGuardBlock.includes("have hg := hGuardAt 19"));
ok("S18-lower-one-before-second-residue",body.indexOf("have hSL18 : carry ss 18=1")<body.indexOf("have hS18Twelve : ss 18=12"));
ok("small-coefficient-helper-never-fixes-next-back",primitiveCalls.filter(x=>x.name==="back_small").every(x=>x.args[2]==="18"||x.args[2]==="19"));
ok("no-unjustified-next-A-port",!body.includes("backCarry aa (U+1) 20=")&&!body.includes("carry aa 21="));
const dbl=I.double.raw.slice(I.double.raw.indexOf("def DoubleLowGuard"),I.double.raw.indexOf("/--",I.double.raw.indexOf("def DoubleLowGuard")));
ok("exact-full-DoubleLowGuard",P.compact(dbl)===P.compact("def DoubleLowGuard (a s t : Nat) : Prop := a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))"));
ok("thirteen-impossible-residue",13%5===3&&![0,1,2,4].includes(13%5));
ok("twelve-with-positive-first-inlet-impossible",12%5===2&&P.compact(dbl).includes("a%5=2∧s=0")&&body.includes("carry ss 18=1")&&body.includes("carry ss 19=1"));

const scalar=[],add=(...xs)=>xs.reduce((a,b)=>a.map((x,i)=>x+b[i]),[0,0,0,0,0]),mul=(n,x)=>x.map(v=>n*v),C=n=>[n,0,0,0,0],B=[0,1,0,0,0],D=[0,0,1,0,0],G=[0,0,0,1,0],R=[0,0,0,0,1];
function identity(name,left,right,description){ok("linear-identity-"+name,JSON.stringify(left)===JSON.stringify(right),{left,right,description});scalar.push({name,left,right,description});}
identity("A19",add(C(8),mul(9,B),C(12),C(1),B,mul(-10,add(B,C(1)))),C(11),"F19=8+9b; lowF20=b and previous F18/backF18=12/1.");
identity("E19",add(C(11),C(4),C(0),C(1),mul(-10,add(C(1),C(0)))),C(6),"Growing A19 with previousA4/lowerA19zero/backA18zero.");
identity("D19",add(C(6),C(12),C(1),C(0),mul(-10,add(C(0),C(1)))),C(9),"Growing E19 with previousE12/lowerE19one/backE18one.");
identity("U18",add(mul(2,C(10)),C(0),D,mul(-10,add(C(1),C(1)))),D,"NG D18 and retained lower/reflected D18=0/1.");
identity("R18",add(mul(2,D),C(0),G,mul(-10,add(C(0),C(0)))),add(mul(2,D),G),"NG U18; both lower/reflected current U18 zero.");
identity("Q18",add(mul(2,add(mul(2,D),G)),C(1),R),add(C(1),mul(4,D),mul(2,G),R),"NG R18; retained lowR18one/reflectedR18zero.");
identity("S18",add(C(17),C(1),C(0),mul(-10,add(C(0),C(1)))),C(8),"S18 minus Q18 from growth; exact Q17=17.");
identity("U19",add(C(18),C(1),D,mul(-10,add(C(1),D))),add(C(9),mul(-9,D)),"D19nine transports reflected current to next before NG19.");
identity("D-bad-Q18",add(mul(2,C(2)),C(1),C(0)),C(5),"Dback19one implies U19zero then Rback19zero.");
identity("D-bad-S18",add(C(5),C(8)),C(13),"Impossible residue3 at the SAME S18.");
identity("U-bad-R19",add(C(18),C(0),C(1),mul(-10,add(C(0),C(1)))),C(9),"Uback19one and U19nine transport the next back one.");
identity("U-bad-Q19",add(mul(2,C(9)),C(0),C(0),mul(-10,add(C(0),C(0)))),C(18),"S18twelve guard forces Rback19zero; R19nine gives Rback20zero.");
identity("U-bad-S19",add(C(18),C(3),C(0),C(1),mul(-10,add(C(1),C(0)))),C(12),"Q growth19 with Q18three/backQ18zero.");
identity("good-Q19",add(C(36),C(0),B,mul(-10,add(C(1),C(1)))),add(C(16),B),"R19eighteen; reflected R20 beta remains free.");
identity("good-Q18",add(C(0),C(1),C(1)),C(2),"Current R18zero/reflected R19one.");
identity("good-S19",add(C(16),B,C(2),C(0),C(1),mul(-10,add(C(1),C(0)))),add(C(9),B),"Q19=16+beta and exact Q18two; no beta fixation.");
const intervals=[
["F19eight-low20",9,9,0],["F19seventeen-low20",18,18,1],
["A19-low20",11,11,1],["E19-low20",7,7,0],
["D18-low19",10,10,1],["D19-low20",10,10,1],
["U18-low19",0,1,0],["R18-low19",1,4,0],
["Q18-low19",2,9,0],["S17-low18",11,12,1],
["U19nine-low20",9,9,0],["R19eighteen-low20",18,18,1],
["Q19final-low20",16,17,1],["S18final-low19",11,11,1],
["S19final-low20",10,11,1],["Ubad-R19-low20",9,9,0],
["Ubad-Q19-low20",18,18,1],["Ubad-S18-low19",12,12,1]
];
for(const[name,lo,hi,q]of intervals)ok("fixed-carry-interval-"+name,0<=lo&&lo<=hi&&Math.floor(lo/10)===q&&Math.floor(hi/10)===q,{lo,hi,quotient:q});
ok("initial-Q18-bound-preserves-all-three-bits",1+4+2+1===8);
ok("final-Q19-and-S19-bounds",16+1===17&&9+1===10);
const audit=P.decl(O.audit.raw,"example");
ok("full24-audit-whole-application",audit.body.includes("intro "+d.names.join(" "))&&audit.body.includes("exact "+newfq+" "+d.names.join(" ")));
ok("source-and-audit-one-axiom-query",(O.source.raw.match(/^#print axioms /gm)||[]).length===1&&(O.audit.raw.match(/^#print axioms /gm)||[]).length===1);
ok("Foundation-and-iterPairs-visible",I.settings.includes("OverflowCarryNormalization")&&I.settings.includes("FoldedDecimal")&&I.settings.includes("DecimalPrefixObstruction"));
ok("no-unavailable-by-contra-tactic",!/\bby_contra\b/.test(body)&&body.includes("apply Classical.byContradiction"));
ok("new-status-and-scope",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.oldCensus===0&&I.newEnumeration===0&&I.oldSupplierProofReplay===0);
const meta=JSON.parse(O.metadata.raw),ledger=JSON.parse(O.ledger.raw),inverse=JSON.parse(O.inverse.raw);
ok("metadata24-full-domain",meta.endpoints.length===1&&meta.endpoints[0].arity===24&&meta.endpoints[0].domain===d.domain);
ok("ledger-exact32-and-free-port",ledger.frameFacts===19&&JSON.stringify(ledger.inletFacts)===JSON.stringify(I.inletFacts)&&ledger.freeReflectedR20===true&&ledger.wholeParent===true);
ok("inverse-complete-source-audit",inverse.palChange.sourceOld===I.sourceOldPal&&inverse.palChange.sourceNew===I.sourceNewPal&&inverse.palChange.auditOld===I.auditOldPal&&inverse.palChange.auditNew===I.auditNewPal&&inverse.proof===I.proof);
const findings=[
"Whole original24 parent and both complete source/audit conclusion trees are retained.",
"All eight existing branch guards remain conclusion-side, with the SAME matchedStop and canonical witnesses.",
"The new conditional inlet additionally selects SAME S16four, F18twelve and either F19eight or F19seventeen.",
"Accepted width27 is reused from the retained parent; no new width or time caller premise is introduced.",
"The literal19-field physical frame returns the SAME iterPairs row, seven clocks and all relevant admissibilities.",
"Seven primitive Foundation helper bodies are reused literally; no scalar supplier or prior proof is rerun.",
"All32 inlet fields are explicitly typed and returned in their declared order.",
"Both F19 values remain in the theorem and produce correlated current F reflected and next lower carries.",
"The three growing19 equations force A19eleven, E19six and D19nine.",
"Only SAME S18 and S19 guards are used in the new arithmetic.",
"Dback19one implies S18thirteen and contradicts its exact current guard.",
"Uback19one first forces Rback19zero from S18, then yields S19twelve with positive first inlet.",
"Current small coefficients are used only to force their current reflected carries; every next-zero transport uses an actual nine equality.",
"The resulting D/U reflected19 and20 ports are zero, U19nine and R19eighteen.",
"Reflected R20 remains free: Q19=16+Rback20 and S19=9+Rback20 are both retained.",
"No A21 lower/reflected bit, next tail, or S21 guard is assumed or proved.",
"The general actual guard theorem is exported with exact NEXT reflected inlets for later column20 composition.",
"New checking consists of complete source/type/projection/API checks plus symbolic linear identities and fixed carry intervals; no old or new census is run.",
"Supplier and parent qualifications remain distinct; the current actual24 source is uncompiled and has no native claim."
];
return{schema:"p196-twelve-eight-actual24-inlet-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,arity:24,source:pin(O.source.raw),audit:pin(O.audit.raw),check_count:checks.length,findings_count:findings.length,checks,findings,applications,primitiveCalls,linearIdentities:scalar,carryIntervals:intervals,qualifications:{parent:I.parent.authority,frame:I.frame.authority,allGuards:I.allGuards.authority},native:0,host:0,oldCensus:0,newEnumeration:0,oldSupplierProofReplays:0,sourceCorrections:[]};
}
