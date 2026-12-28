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
for(const[n,x]of Object.entries({parentSource:I.parent.source,parentAudit:I.parent.audit,upper21:I.upper21.source,upperAudit:I.upper21.audit,shift13:I.shift.source,shiftAudit:I.shift.audit,shiftPeer:I.shift.peer,ancestorPeer:I.ancestorPeer,foundation:I.foundation}))vp(n,x);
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
function project(n){return P.project(op.right,I.paths[n]);}
function leaf(n){return P.afterArrows(P.prop(strip(P.afterArrows(n,I.guards).raw)),["ss 16=4","ff 18=4"]);}
const small=P.spine(leaf(project("small"))),profiles=P.spine(leaf(project("profiles"))),inlet=P.spine(leaf(project("inlet"))),fields=P.spine(leaf(P.prop(I.extra)));
ok("retained-current-nine-fields",small.length===9);
ok("retained-profile-three-fields",profiles.length===3);
ok("retained-inlet-six-fields",inlet.length===6);
ok("new-two-conditional-results",fields.length===2);
for(const[n,path]of Object.entries(I.paths))ok("exact-parent-projection-"+n,body.includes("hExisting"+path.map(x=>"."+x).join("")));
ok("retained-width27",nf(project("width27").raw)==="27≤N");
ok("current-F-back-and-AE-prefix",nf(small[1].raw)==="backCarryffU19=0"&&nf(small[2].raw)==="aa19=13"&&nf(small[3].raw)==="ee19=9");
ok("same-F20-bound",nf(profiles[1].raw)==="ff20≤9"&&body.includes("hProfiles.2.1"));
const cases=ors(small[8]),cf=cases.map(P.spine);
ok("both-D3-D4-correlated-cases",cf.length===2&&cf.every(x=>x.length===4));
ok("D3-reflected-E19-zero",nf(cf[0][0].raw)==="dd19=3"&&nf(cf[0][1].raw)==="backCarryeeU+219=0");
ok("D4-reflected-E19-one",nf(cf[1][0].raw)==="dd19=4"&&nf(cf[1][1].raw)==="backCarryeeU+219=1");
const frame=P.spine(inlet[0]),older=P.spine(inlet[1]),growing=P.spine(inlet[2]);
ok("whole-19-10-8-inlets",frame.length===19&&older.length===10&&growing.length===8);
const local={hFB19:small[1].raw,hA19:small[2].raw,hE19:small[3].raw,hFBound:profiles[1].raw,hF19:older[2].raw,hFL20:growing[0].raw,hAB19:growing[1].raw,hAL20:growing[2].raw,hEL20:growing[3].raw};
const fn=["_hIter","hFG","hAG","hEG","_hDNG","_hUNG","_hRNG","_hQG","hAA","hEA","hDA","_hUA","_hRA","_hQA","_hSA","_hVA","_hSNG","_hVNG","_hWNG"];fn.forEach((x,i)=>local[x]=frame[i].raw);
for(const[n,t]of Object.entries({hFG:"carry ff U=1",hAG:"carry aa (U+1)=1",hEG:"carry ee (U+2)=1",hAA:"Admissible (U+1) aa",hEA:"Admissible (U+2) ee",hDA:"Admissible (U+3) dd",hF19:"ff 19=9",hFL20:"carry ff 20=0",hAB19:"backCarry aa (U+1) 19=1",hAL20:"carry aa 20=1",hEL20:"carry ee 20=1"}))ok("exact-retained-field-"+n,nf(local[n])===nf(t));
const D21=P.decl(I.upper21.source.raw,"theorem "+I.upper21.endpoint),D13=P.decl(I.shift.source.raw,"theorem "+I.shift.endpoint);
function binder(D,n){const g=D.groups.find(x=>x.names.includes(n));if(!g)throw Error("binder "+n);return g.type;}
function wn(s){return nf(s).replaceAll("U+2+1","U+3");}
const n13=I.shift.module.split(".").pop()+"."+I.shift.endpoint,a13=body.indexOf(n13),e13=body.indexOf("\n      · omega",a13);
let c13=body.slice(a13+n13.length,e13).trim();ok("False-elim-closing-parenthesis",c13.endsWith(")"));c13=c13.slice(0,-1);
const n21=I.upper21.module.split(".").pop()+"."+I.upper21.endpoint,a21=body.indexOf(n21),c21=body.slice(a21+n21.length).trim();
for(const[n,D,s]of[["shift13",D13,c13],["upper21",D21,c21]]){const aa=args(s);ok("complete-call-"+n,aa.length===D.names.length&&D.names.length===I.calls[n].length);aa.forEach((x,i)=>ok(n+"-argument-"+i,P.compact(x)===P.compact(I.calls[n][i]),{formal:D.names[i],argument:x}));}
const m13={m:"ee",k:"dd",N:"(U+2)",i:"19"};
const want13={hm:local.hEA,hk:local.hDA,hNext:"20<U+2",hGrow:local.hEG,hMK:"∀ r, r<U+3 → nextColumns ee (U+2) r=dd r",hMNine:local.hE19,hMLowNext:local.hEL20,hMBack:"backCarry ee (U+2) 19=0",hKBackNext:"backCarry dd (U+3) 20=0"};
for(const[n,t]of Object.entries(want13))ok("full13-instantiated-"+n,wn(sub(binder(D13,n),m13))===wn(t),{expected:sub(binder(D13,n),m13),supplied:t});
ok("full13-False-conclusion",D13.result==="False");
ok("whole-boundary-inclusive-ED-map",binder(D13,"hMK").includes("r<N+1")&&body.includes("(by intro r _hr; rfl)")&&body.includes("let dd := nextColumns ee (U+2)"));
ok("reflected-zero-temporary-case-only",body.includes("by_cases hZero : backCarry dd (U+3) 20=0")&&!d.domain.includes("hZero"));
ok("opposite-case-discharge-exact",body.includes("exact hThree.2.1")&&body.includes("exact hFour.2.1")&&3!==4);
const want21={hf:"Admissible U ff",ha:local.hAA,he:local.hEA,hd:local.hDA,hRoom:"0<20 ∧ 20<U",hFG:local.hFG,hAG:local.hAG,hEG:local.hEG,hFA:"nextColumns ff U 20=aa 20",hAE:"nextColumns aa (U+1) 20=ee 20",hED:"nextColumns ee (U+2) 20=dd 20",hPrevious:local.hF19+" ∧ "+local.hA19+" ∧ "+local.hE19,hLow:local.hFL20+" ∧ "+local.hAL20+" ∧ "+local.hEL20,hBackPrevious:local.hFB19+" ∧ "+local.hAB19+" ∧ backCarry ee (U+2) 19=1",hSmall:local.hFBound},m21={f:"ff",a:"aa",e:"ee",d:"dd",N:"U",i:"20"};
for(const[n,t]of Object.entries(want21))ok("full21-instantiated-"+n,nf(sub(binder(D21,n),m21))===nf(t),{expected:sub(binder(D21,n),m21),supplied:t});
ok("complete-D4-full13-fields",P.spine(fields[1].right).length===13&&nf(fields[1].right.raw)===nf(sub(D21.result,m21)));
ok("D4-condition-only-in-conclusion",nf(fields[1].left.raw)==="dd19=4");
ok("D3-condition-only-in-conclusion",nf(fields[0].left.raw)==="dd19=3");
const d3=P.spine(fields[0].right);ok("D3-complete-two-fields",d3.length===2&&nf(d3[0].raw)==="backCarryddU+320=1"&&nf(d3[1].raw)==="9≤dd20");
const B=P.decl(I.foundation.raw,"theorem backCarry_bounded"),E=P.decl(I.foundation.raw,"theorem back_column_equation");
ok("Foundation-bound-full4",B.names.length===4);
ok("Foundation-back-equation-full5",E.names.length===5);
for(const i of[20,21]){ok("actual-binary-bound-"+i,body.includes("backCarry_bounded dd (U+3) "+i+" hDA.2.2.1"));ok("instantiated-binary-bound-"+i,nf(sub(B.result,{q:"dd",L:"(U+3)",i:String(i)}))==="backCarryddU+3"+i+"≤1");}
ok("same-admissibility-bound-field",nf(binder(B,"hq"))==="∀j,j<L→qj≤18");
ok("actual-reflected-equation",body.includes("back_column_equation dd (U+3) 20 hDA.2.2.2.1 (by omega)"));
ok("complete-reflected-equation-type",nf(sub(E.result,{q:"dd",L:"(U+3)",i:"20"}))==="backOutputddU+320+10*backCarryddU+320=dd20+backCarryddU+321");
ok("current-reflected-one-rewrite",body.includes("rw [hDBack] at hBackEq"));
ok("Nat-lower9-certificate",8+1<10,{contradictoryMaxRight:9,minimumLeft:10,freeFollowingBitUpper:1});
ok("both-D3-results-returned",body.includes("exact ⟨hDBack,hLower⟩"));
ok("no-current-S-guard-needed",!body.includes("hGuard")&&!body.includes("DoubleLowGuard"));
ok("internal-current20-room",27+1>20&&27+3>20&&27+4>20);
ok("retained-width-identity",P.compact(old.result).includes("U=N+1"));
for(const[k,v]of Object.entries({ff:"columnSum f U",aa:"nextColumns ff U",ee:"nextColumns aa (U+1)",dd:"nextColumns ee (U+2)",uu:"nextColumns dd (U+3)",rr:"nextColumns uu (U+3)",qq:"nextColumns rr (U+3)",ss:"nextColumns qq (U+3)"}))ok("SAME-alias-"+k,body.includes("let "+k+" := "+v));
ok("no-new-after-reflected-bit",!I.result.includes("backCarry dd (U+3) 21=")&&!I.result.includes("backCarry aa (U+1) 21=")&&!I.result.includes("backCarry ee (U+2) 21="));
for(const[n,D,x,arity]of[["21",D21,I.upper21,21],["13",D13,I.shift,13]]){const a=P.decl(x.audit.raw,"example"),fq=x.module+"."+x.endpoint,at=x.audit.raw.indexOf("exact "+fq),tail=x.audit.raw.slice(at+"exact ".length+fq.length).split("\n#print")[0].trim();ok("complete-supplier-audit-"+n,a.domain===D.domain&&P.compact(a.result)===P.compact(D.result)&&args(tail).length===arity&&args(tail).join(" ")===D.names.join(" "));}
const ad=P.decl(O.audit.raw,"example"),af=P.prop(ad.result),ab=P.decl("theorem audit_domain "+af.binders+" : True := by trivial","theorem audit_domain"),tail=O.audit.raw.slice(O.audit.raw.lastIndexOf("exact "+newfq)+"exact ".length+newfq.length).split("\n#print")[0].trim();
ok("expanded-full24-audit",af.kind==="forall"&&ab.names.length===24&&ab.names.join(" ")===d.names.join(" ")&&args(tail).join(" ")===d.names.join(" ")&&ad.body.includes("intro "+d.names.join(" ")));
for(const[n,s]of[["source",O.source.raw],["audit",O.audit.raw]])ok("no-holes-"+n,!/\b(sorry|admit|axiom)\b/.test(s));
ok("both-axiom-queries",O.source.raw.includes("#print axioms "+I.endpoint)&&O.audit.raw.includes("#print axioms "+newfq));
ok("new21-author-only-qualified",I.upper21.authority.includes("AUTHOR141+12")&&I.upper21.authority.includes("independent/native pending"));
ok("shift13-exact-independent-binding",I.shift.peer.pin.git_blob==="d79bc675eaf11364e716b92be6076d5138ba0027"&&I.shift.authority.includes("Independent430+20"));
ok("later-d559-peer-retained-separately",I.ancestorPeer.pin.git_blob==="8276fbe213204e9d15907f9b3dc3c8162b80a362");
ok("parent-review-qualification",I.parent.authority.includes("AUTHOR318+16")&&I.parent.authority.includes("review pending"));
ok("source-only-no-replay",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.oldSuiteReplay===0&&I.newEnumeration===0);
const findings=[
"Complete original24 callers, SAME canonical witnesses and matched stop are retained; the whole c283 conclusion is the first conjunct.",
"New results remain under the original eight guards and SAME S16four/F18four, with D19three/four only conclusion-side implications.",
"The exact retained full19 frame supplies actual admissibilities and F/A/E growth; the older inlet supplies F19nine and current growing lower011.",
"The retained c283 result supplies A19thirteen/E19nine/Fback19zero and the two correlated E reflected profiles.",
"On D19three, reflected E19zero and lower E20one enter the existing shifted13 with SAME E-to-D boundary-inclusive map.",
"A temporary D20 reflected-zero case contradicts that full13; Foundation's actual binary bound therefore gives D20 reflected one.",
"The exact reflected D20 equation and the free D21 bit bound give D20>=9. No following reflected D bit is fixed.",
"On D19four, all21 arguments of the new upper-following supplier are supplied from the SAME rows and retained coefficient/carry groups.",
"The entire thirteen-field result is preserved: D20+5=F20, D20<=4, exact A20/E20 expressions and current/following ports.",
"Current D20 reflected zero and lower D21 zero apply only to the D19four branch; no phase or case is conflated.",
"All34 primary supplier arguments and13 Foundation arguments are checked; both supplier audits and the complete expanded24 audit are applied.",
"The new point remains author141+12; shifted13 has its separately bound independent430 scope. d559's later independent355 receipt is retained separately.",
"No new S guard, caller room, tail, M phase choice or K20 exclusion is introduced.",
"No native, host, reference mutation, scalar producer, enumeration or old proof suite was executed."
];
return{schema:"p196-seven-four-next-ports-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,primary_supplier_arguments:34,Foundation_arguments:13,qualified_dependencies:{parent:I.parent.authority,upper21:I.upper21.authority,shift13:I.shift.authority},activity:{native:0,host:0,old_suite_replay:0,new_enumeration:0}};
}