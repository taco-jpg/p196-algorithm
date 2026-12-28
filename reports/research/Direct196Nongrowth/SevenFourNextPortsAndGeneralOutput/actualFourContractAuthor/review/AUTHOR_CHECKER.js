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
for(const[n,x]of Object.entries({parentSource:I.parent.source,parentAudit:I.parent.audit,small17:I.small17.source,smallAudit:I.small17.audit,upper20:I.upper20.source,upperAudit:I.upper20.audit,five27:I.five27.source,fiveAudit:I.five27.audit,double:I.double,foundation:I.foundation}))vp(n,x);
for(const[n,x]of Object.entries(A.history))vp("history-"+n,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body;
ok("complete-original24-domain",d.names.length===24&&d.domain===old.domain&&d.names.join(" ")===old.names.join(" "));
ok("complete-new-proof-literal",body===I.proof.trim());
ok("no-new-private-proof-copy",(O.source.raw.match(/^private theorem /gm)||[]).length===0);
ok("exact-imports",JSON.stringify(O.source.raw.match(/^import .+$/gm))===JSON.stringify(I.imports.map(x=>"import "+x)));
ok("same-settings",O.source.raw.includes(I.settings));
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
const oldPal=P.prop(I.sourceOldPal),newPal=P.prop(I.sourceNewPal);
ok("same-future-palindrome-guard",P.compact(oldPal.left.raw)===P.compact(newPal.left.raw));
ok("whole-parent-conclusion-first",newPal.right.kind==="and"&&P.compact(newPal.right.left.raw)===P.compact(oldPal.right.raw));
ok("new-extra-exact-second",P.compact(newPal.right.right.raw)===P.compact(P.prop(I.extra).raw));
ok("source-header-exact-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===old.header);
const auditInverse=O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal);
ok("whole-expanded-audit-exact-inverse",auditInverse===I.parent.audit.raw);
const repair=JSON.parse(A.history.repair.raw);let inverse=O.source.raw;
for(const r of [...repair.replacements].reverse())inverse=inverse.split(r.new).join(r.old);
ok("preflight-proof-only-inverse",inverse===A.history.originalSource.raw);
ok("preflight-audit-identical",O.audit.raw===A.history.originalAudit.raw);
ok("preflight-no-native-failure",repair.native_failure===false&&repair.public_type_changed===false);
ok("residue-exact-proof-leaf",body.includes("exact hResidue (by omega)")&&!body.includes("rw [hEight]"));
ok("same-eight-witnesses-reconstructed",body.includes("⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&body.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩"));
ok("same-matched-stop",body.includes("⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&body.includes("hNine,hRoomF,hSelected,?_⟩"));
ok("whole-parent-value-returned",body.includes("refine ⟨hExisting,?_⟩"));
const callParent=body.slice(body.indexOf("ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourProfiles."+I.parent.endpoint)+("ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourProfiles."+I.parent.endpoint).length,body.indexOf("\n  refine ⟨hParent.1")).trim();
ok("all24-parent-arguments",args(callParent).length===24&&args(callParent).join(" ")===old.names.join(" "));
function projected(name){return P.project(oldPal.right,I.paths[name]);}
function leaf(n,guards=I.guards,more=["ss 16=4","ff 18=4"]){n=P.afterArrows(n,guards);n=P.prop(strip(n.raw));return P.afterArrows(n,more);}
const inlet=P.spine(leaf(projected("inlet"))),profiles=P.spine(leaf(projected("profiles")));
ok("retained-inlet-six-components",inlet.length===6);
ok("retained-profiles-three-components",profiles.length===3);
ok("parent-output-bound",nf(profiles[1].raw)==="ff20≤9");
ok("width27-exact-parent-projection",nf(projected("width27").raw)==="27≤N");
for(const[name,path]of Object.entries(I.paths))ok("exact-parent-projection-"+name,body.includes("hExisting"+path.map(x=>"."+x).join("")));
const extra=leaf(P.prop(I.extra)),resultFields=P.spine(extra);
ok("complete-nine-result-fields",resultFields.length===9&&P.compact(extra.raw)===P.compact(I.result));
ok("only-existing-eight-guards",body.includes("intro hF17 hF9 hF11One hF12Four hF13Five hF14Two hF15Ten hF16Seven"));
ok("only-existing-S16-and-F18-conditions",body.includes("intro hSFour hF18Four"));
const frame=P.spine(inlet[0]),older=P.spine(inlet[1]),growing=P.spine(inlet[2]),guardAll=inlet[5];
ok("complete19-frame",frame.length===19);
ok("complete10-older-inlet",older.length===10);
ok("complete8-growing-inlet",growing.length===8);
const local={},frameNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","_hSA","_hVA","_hSNG","_hVNG","_hWNG"];
frameNames.forEach((n,i)=>local[n]=frame[i].raw);
const olderNames=["_hC19","_hB19","hF19","_hKL20","_hCL20","_hBL20","_hJB20","_hCB20","_hBB20","_hOldChoices"];
olderNames.forEach((n,i)=>local[n]=older[i].raw);
const growNames=["hFL20","hAB19","hAL20","hEL20","_hA19Eq","_hE19Eq","_hFBackEq","hCases"];
growNames.forEach((n,i)=>local[n]=growing[i].raw);
const frameExpected={hFG:"carry ff U=1",hAG:"carry aa (U+1)=1",hEG:"carry ee (U+2)=1",hDNG:"carry dd (U+3)=0",hUNG:"carry uu (U+3)=0",hRNG:"carry rr (U+3)=0",hQG:"carry qq (U+3)=1",hAA:"Admissible (U+1) aa",hEA:"Admissible (U+2) ee",hDA:"Admissible (U+3) dd",hUA:"Admissible (U+3) uu",hRA:"Admissible (U+3) rr",hQA:"Admissible (U+3) qq"};
for(const[n,t]of Object.entries(frameExpected))ok("SAME-frame-"+n,nf(local[n])===nf(t));
for(const[n,t]of Object.entries({hF19:"ff 19=9",hFL20:"carry ff 20=0",hAB19:"backCarry aa (U+1) 19=1",hAL20:"carry aa 20=1",hEL20:"carry ee 20=1"}))ok("retained-current-inlet-"+n,nf(local[n])===nf(t));
const cases=ors(growing[7]),cf=cases.map(P.spine);
ok("three-old-growing-cases",cases.length===3&&JSON.stringify(cf.map(x=>x.length))==="[6,6,5]");
const expectedCases=[
["aa19=13","ee19=9","dd19=3","backCarryffU19=0","backCarryeeU+219=0","backCarryeeU+220=0"],
["aa19=13","ee19=9","dd19=4","backCarryffU19=0","backCarryeeU+219=1","backCarryeeU+220=1"],
["aa19=14","ee19=10","dd19=5","backCarryffU19=1","backCarryeeU+219=1"]];
cf.forEach((row,i)=>row.forEach((x,j)=>ok("old-growing-case-"+i+"-"+j,nf(x.raw)===expectedCases[i][j])));
const noThree=P.spine(leaf(projected("noThree"),I.guards,["ss 16=4"])),noThreeCases=ors(noThree[1]),four18=P.spine(noThreeCases[1]);
ok("retained-F18-three-case-layout",noThreeCases.length===3&&nf(four18[0].raw)==="ff18=4");
ok("retained-D18-eleven",nf(four18[3].raw)==="dd18=11");
ok("D18-projection-index",body.includes("exact hFour.2.2.2.1"));
ok("other-F18-cases-contradict-known-four",nf(P.spine(noThreeCases[0])[0].raw)==="ff18=12"&&nf(P.spine(noThreeCases[2])[0].raw)==="ff18=13"&&12!==4&&13!==4);
const seventhGuards=I.guards.slice(0,7).concat(["columnSum f U 16=6 ∨ columnSum f U 16=7"]);
const seventh=P.spine(leaf(projected("low18"),seventhGuards,[])),at17=P.spine(P.afterArrows(seventh[2],["ff 16=7","ss 16=4"]));
ok("retained-seventh-three-components",seventh.length===3);
ok("retained-current17-nine-components",at17.length===9);
const lowNames=["_hD17","_hU17","_hR17","hDL18","hUL18","hRL18","_hDB18","_hUB18","_hQ17"];
lowNames.forEach((n,i)=>local[n]=at17[i].raw);
for(const[n,t]of Object.entries({hDL18:"carry dd 18=0",hUL18:"carry uu 18=0",hRL18:"carry rr 18=1"}))ok("actual-previous-lower18-"+n,nf(local[n])===nf(t));
ok("seven-arm-selected-from-existing-disjunction",body.includes("(Or.inr hF16Seven)")&&body.includes("hSeventh.2.2 hF16Seven hSFour"));
ok("SAME-all-index-guard",guardAll.kind==="forall"&&guardAll.binders==="i"&&guardAll.body.kind==="arrow");
const actualGuard=sub(guardAll.body.right.raw,{i:"19"});
const wantedGuard="_root_.Direct196Nongrowth.DoubleLowGuard (ss 19) (carry ss 19+backCarry ss ((U+3)+1) 20) (carry vv 19+backCarry vv ((U+3)+1) 20)";
ok("actual-S19-guard",nf(actualGuard)===nf(wantedGuard));
ok("guard19-exact-projection",body.includes("hInlet.2.2.2.2.2 19 (by omega)"));
function binder(D,name){const g=D.groups.find(x=>x.names.includes(name));if(!g)throw Error("binder "+name);return g.type;}
function haveType(name){const m=new RegExp("\\bhave "+name+"\\s*:\\s*").exec(body);if(!m)throw Error("typed have "+name);const a=m.index+m[0].length,b=body.indexOf(":=",a);return body.slice(a,b).trim();}
for(const[n,t]of Object.entries({hN27:"27≤N",hFBound:"ff 20≤9",hNoEight:"ss 19≠8",hD18:"dd 18=11",hNoD5:"dd 19≠5",hFiveCase:"aa 19=14 ∧ ee 19=10 ∧ backCarry ff U 19=1 ∧ backCarry ee (U+2) 19=1",hD20:"dd 20=5",hCommon:"aa 19=13 ∧ ee 19=9 ∧ backCarry ff U 19=0"})){local[n]=haveType(n);ok("typed-local-"+n,nf(local[n])===nf(t));}
const GD=P.decl(I.double.raw,"theorem double_guard_excludes_three");
ok("existing-Double-API-full4",GD.names.length===4&&nf(GD.result)==="a%5≠3");
ok("Double-exact-definition-excludes-residue-three",I.double.raw.includes("a % 5 = 0 ∨")&&I.double.raw.includes("a % 5 = 1 ∧")&&I.double.raw.includes("a % 5 = 2 ∧")&&I.double.raw.includes("a % 5 = 4 ∧")&&!I.double.raw.slice(I.double.raw.indexOf("def DoubleLowGuard"),I.double.raw.indexOf("theorem double_image_small_iff")).includes("a % 5 = 3"));
ok("eight-has-forbidden-residue",8%5===3);
const D17=P.decl(I.small17.source.raw,"theorem "+I.small17.endpoint),D20=P.decl(I.upper20.source.raw,"theorem "+I.upper20.endpoint),D27=P.decl(I.five27.source.raw,"theorem "+I.five27.endpoint);
const specs=[
["small17",D17,I.small17.module.split(".").pop()+"."+I.small17.endpoint,"\n  obtain ⟨hFL21"],
["upper20",D20,I.upper20.module.split(".").pop()+"."+I.upper20.endpoint,"\n    have hD20"],
["five27",D27,I.five27.module.split(".").pop()+"."+I.five27.endpoint,"\n    exact hNoEight"],
["guard4",GD,"_root_.Direct196Nongrowth.double_guard_excludes_three","\n    exact hResidue"]];
let total=0;for(const[n,D,needle,end]of specs){const a=body.indexOf(needle),b=body.indexOf(end,a+needle.length),actual=args(body.slice(a+needle.length,b).trim());ok("single-complete-call-"+n,a>=0&&b>a&&body.split(needle).length===2&&D.names.length===I.calls[n].length&&actual.length===D.names.length);actual.forEach((x,i)=>ok(n+"-argument-"+i,P.compact(x)===P.compact(I.calls[n][i]),{formal:D.names[i],argument:x}));total+=actual.length;}
ok("all64-primary-and4-guard-arguments",total===68);
const m17={f:"ff",a:"aa",e:"ee",N:"U",i:"20"};
const want17={hf:"Admissible U ff",ha:local.hAA,he:local.hEA,hRoom:"0<20 ∧ 20<U",hFG:local.hFG,hAG:local.hAG,hFA:"nextColumns ff U 20=aa 20",hAE:"nextColumns aa (U+1) 20=ee 20",hPrevious:"ff 19=9 ∧ aa 19=13",hLow:local.hFL20+" ∧ "+local.hAL20,hBackPrevious:"backCarry ff U 19=0 ∧ "+local.hAB19,hSmall:local.hFBound};
for(const[n,t]of Object.entries(want17))ok("full17-instantiated-"+n,nf(sub(binder(D17,n),m17))===nf(t),{expected:sub(binder(D17,n),m17),supplied:t});
const m20={f:"ff",a:"aa",e:"ee",d:"dd",N:"U",i:"20"};
const want20={hf:"Admissible U ff",ha:local.hAA,he:local.hEA,hRoom:"0<20 ∧ 20<U",hFG:local.hFG,hAG:local.hAG,hEG:local.hEG,hFA:"∀ r, r<U → nextColumns ff U r=aa r",hAE:"nextColumns aa (U+1) 20=ee 20",hED:"nextColumns ee (U+2) 20=dd 20",hPrevious:"ff 19=9 ∧ aa 19=14 ∧ ee 19=10",hLow:local.hFL20+" ∧ "+local.hAL20+" ∧ "+local.hEL20,hBackPrevious:"backCarry ff U 19=1 ∧ "+local.hAB19+" ∧ backCarry ee (U+2) 19=1",hSmall:local.hFBound};
for(const[n,t]of Object.entries(want20))ok("full20-instantiated-"+n,nf(sub(binder(D20,n),m20))===nf(t),{expected:sub(binder(D20,n),m20),supplied:t});
const m27={d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",L:"(U+3)",i:"19"};
const want27={hd:local.hDA,hu:local.hUA,hr:local.hRA,hq:local.hQA,hRoom:"0<19 ∧ 20<U+3",hDNG:local.hDNG,hUNG:local.hUNG,hRNG:local.hRNG,hQG:local.hQG,hDUP:"nextColumns dd (U+3) 18=uu 18",hDU:"nextColumns dd (U+3) 19=uu 19",hDUN:"nextColumns dd (U+3) 20=uu 20",hURP:"nextColumns uu (U+3) 18=rr 18",hUR:"nextColumns uu (U+3) 19=rr 19",hURN:"nextColumns uu (U+3) 20=rr 20",hRQP:"nextColumns rr (U+3) 18=qq 18",hRQ:"nextColumns rr (U+3) 19=qq 19",hQS:"nextColumns qq (U+3) 19=ss 19",hD:"dd 18=11 ∧ dd 19=5 ∧ dd 20=5",hPreviousLow:local.hDL18+" ∧ "+local.hUL18+" ∧ "+local.hRL18};
for(const[n,t]of Object.entries(want27))ok("full27-instantiated-"+n,nf(sub(binder(D27,n),m27))===nf(t),{expected:sub(binder(D27,n),m27),supplied:t});
const aliases={ff:"columnSum f U",aa:"nextColumns ff U",ee:"nextColumns aa (U+1)",dd:"nextColumns ee (U+2)",uu:"nextColumns dd (U+3)",rr:"nextColumns uu (U+3)",qq:"nextColumns rr (U+3)",ss:"nextColumns qq (U+3)",vv:"nextColumns ss ((U+3)+1)"};
for(const[n,v]of Object.entries(aliases))ok("literal-SAME-row-alias-"+n,body.includes("let "+n+" := "+v));
ok("whole-FA-map-reflexive",body.includes("(by intro r hr; rfl)"));
ok("all-nine-following-physical-maps-reflexive",body.includes("rfl rfl rfl rfl rfl rfl rfl rfl rfl"));
const upperFields=P.spine(P.prop(sub(D20.result,m20))),fiveFields=P.spine(P.prop(sub(D27.result,m27))),smallFields=P.spine(P.prop(sub(D17.result,m17)));
ok("full20-twelve-results-retained-by-supplier",upperFields.length===12);
ok("D20-is-fourth-result",nf(upperFields[3].raw)==="dd20=5"&&body.includes("hUpper.2.2.2.1"));
ok("full27-ten-result-projection",fiveFields.length===10&&nf(fiveFields[9].raw)==="ss19=8"&&body.includes("hNoEight hEight.2.2.2.2.2.2.2.2.2"));
ok("five-branch-only-prior-correlation",body.includes("⟨hFive.1,hFive.2.1,hFive.2.2.2.1,hFive.2.2.2.2⟩"));
ok("D19-five-conflicts-with-first-two-cases",3!==5&&4!==5&&body.includes("have hD := hThree.2.2.1")&&body.includes("have hD := hFour.2.2.1"));
ok("D19-five-contradiction-closes-common-case",body.includes("False.elim (hNoD5 hFive.2.2.1)"));
ok("common-thirteen-nine-zero-extracted",body.includes("⟨hThree.1,hThree.2.1,hThree.2.2.2.1⟩")&&body.includes("⟨hFour.1,hFour.2.1,hFour.2.2.2.1⟩"));
ok("full17-six-results",smallFields.length===6);
for(let i=0;i<4;i++)ok("common-following-result-"+i,nf(resultFields[4+i].raw)===nf(smallFields[i].raw));
const branches=ors(resultFields[8]),bf=branches.map(P.spine);
ok("two-final-correlated-cases",bf.length===2&&bf.every(x=>x.length===4));
for(let i=0;i<2;i++){for(let j=0;j<3;j++)ok("final-branch-"+i+"-inherited-"+j,nf(bf[i][j].raw)===nf(cf[i][j===0?2:3+j].raw));ok("final-branch-"+i+"-bound",nf(bf[i][3].raw)===nf(smallFields[4+i].right.raw));ok("final-branch-"+i+"-reflected-guard",nf(bf[i][2].raw)===nf(smallFields[4+i].left.raw));}
ok("both-final-branches-returned",body.includes("Or.inl ⟨hD,hEB19,hEB20,hSmallZero hEB20⟩")&&body.includes("Or.inr ⟨hD,hEB19,hEB20,hSmallOne hEB20⟩"));
ok("complete-final-common-tuple",body.includes("⟨hNoD5,hFB0,hA13,hE9,hFL21,hA20,hAL21,hE20,?_⟩"));
for(const[name,n,w]of[["grow-current20",20,1],["NG-following20",20,4],["S19-guard",19,5]])ok("internal-room-"+name,27+w>n,{minimumMwidth:27,index:n,widthOffset:w});
ok("room-only-retained-width",body.includes("have hN27 : 27≤N :=")&&P.compact(old.result).includes("U=N+1"));
ok("no-S20-or-later-guard-use",!body.includes("hGuard20")&&!body.includes("hGuard21"));
ok("no-tail-or-after-bit-fixation",!I.result.includes("backCarry dd (U+3) 21=")&&!I.result.includes("backCarry uu (U+3) 21="));
for(const[n,D,x,arity]of[["17",D17,I.small17,17],["20",D20,I.upper20,20],["27",D27,I.five27,27]]){const a=P.decl(x.audit.raw,"example"),fq=x.module+"."+x.endpoint,at=x.audit.raw.indexOf("exact "+fq),tail=x.audit.raw.slice(at+"exact ".length+fq.length).split("\n#print")[0].trim();ok("full-imported-audit-"+n,a.domain===D.domain&&P.compact(a.result)===P.compact(D.result)&&args(tail).length===arity&&args(tail).join(" ")===D.names.join(" "));}
const auditD=P.decl(O.audit.raw,"example"),auditForall=P.prop(auditD.result),auditDomain=P.decl("theorem audit_domain "+auditForall.binders+" : True := by trivial","theorem audit_domain"),auditTail=O.audit.raw.slice(O.audit.raw.lastIndexOf("exact "+newfq)+"exact ".length+newfq.length).split("\n#print")[0].trim();
ok("complete-expanded24-audit",auditForall.kind==="forall"&&auditDomain.names.length===24&&auditDomain.names.join(" ")===d.names.join(" ")&&args(auditTail).join(" ")===d.names.join(" ")&&auditD.body.includes("intro "+d.names.join(" ")));
for(const[n,raw]of[["source",O.source.raw],["audit",O.audit.raw]])ok("no-holes-"+n,!/\b(sorry|admit|axiom)\b/.test(raw));
ok("both-axiom-queries",O.source.raw.includes("#print axioms "+I.endpoint)&&O.audit.raw.includes("#print axioms "+newfq));
ok("new-suppliers-author-only-qualified",[I.small17,I.upper20,I.five27].every(x=>x.authority.includes("AUTHOR")&&x.authority.includes("independent/native pending")));
ok("whole-parent-qualified",I.parent.authority.includes("AUTHOR245+14")&&I.parent.authority.includes("review pending"));
ok("source-only-no-replays",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.oldSuiteReplay===0&&I.newEnumeration===0);
const findings=[
"Complete original24 callers, SAME eight witnesses and matched stop remain unchanged. The whole d559 conclusion is the first conjunct.",
"The only branch premises remain the original eight coefficient guards plus SAME S16four/F18four; no carry, room, tail or guard premise is added.",
"Retained width27 and U=N+1 provide every current/following room required at19/20.",
"The inherited full19 frame supplies all admissibilities and exact FG/AG/EG/NG/NG/NG/QG clocks.",
"The exact older inlet gives F19nine, current growing lower011 and A19 reflected one.",
"The original three growing profiles retain D19three/four/five with their correlated A/E values and E reflected ports.",
"The preceding seven/S4 conclusion supplies actual lower D/U/R18=001, and retained F18four supplies D18eleven.",
"Under D19five, all20 arguments of the nine/fourteen supplier give SAME D20five; no later guard is used.",
"All27 arguments of the eleven/five/five point force SAME S19eight while preserving the free D/U reflected-after bits.",
"The existing all-index S guard at19 and public Double residue theorem exclude S19eight; hence D19five is impossible.",
"The surviving common A19/E19/Fback19 values are13/9/0. All17 arguments of the small-following supplier retain four next-column identities.",
"D19three retains Eback19/Eback20 zero and F20<=5; D19four retains both reflected bits one and F20>=5. Both cases remain.",
"All64 new physical supplier arguments, four guard arguments, imported full17/20/27 audits and the expanded full24 audit are checked.",
"The proof-only preflight repair has an exact inverse to its saved R0 and leaves the public type/audit unchanged. No native failure is asserted.",
"New supplier mathematical proofs and immediate d559 parent remain qualified by their frozen author-only labels; no transitive native promotion occurs.",
"No scalar producer, state enumeration, old suite, host, native tool or reference mutation was executed."
];
return{schema:"p196-seven-four-refined-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,primary_supplier_arguments:64,guard_arguments:4,qualified_dependencies:{parent:I.parent.authority,small17:I.small17.authority,upper20:I.upper20.authority,five27:I.five27.authority},activity:{native:0,host:0,old_suite_replay:0,new_enumeration:0}};
}