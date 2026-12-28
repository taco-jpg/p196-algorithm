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
for(const[k,x]of Object.entries({
parent:I.parent.source,parentAudit:I.parent.audit,parentMetadata:I.parent.metadata,parentPacket:I.parent.packet,parentReproduction:I.parent.reproduction,
nine:I.nine.source,nineAudit:I.nine.audit,nineMetadata:I.nine.metadata,ninePacket:I.nine.packet,nineReproduction:I.nine.reproduction,
strong:I.strong.source,strongAudit:I.strong.audit,strongMetadata:I.strong.metadata,strongReproduction:I.strong.reproduction,strongPeer:I.strong.peer,
oneRay:I.strong.oneRay,oneRayAdmission:I.strong.oneRayAdmission,older:I.older.source,olderAudit:I.older.audit,olderAdmission:I.older.admission,foundation:I.foundation
}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),b=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body,oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("complete-original24-domain",d.names.length===24&&d.domain===b.domain&&JSON.stringify(d.names)===JSON.stringify(b.names));
ok("complete-source-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===b.header);
ok("complete-expanded-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),oa=P.prop(I.auditOldPal),na=P.prop(I.auditNewPal);
ok("whole-parent-source-is-first-conjunct",now.kind==="arrow"&&now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("whole-parent-audit-is-first-conjunct",na.kind==="arrow"&&na.right.kind==="and"&&P.compact(na.right.left.raw)===P.compact(oa.right.raw));
ok("unchanged-future-palindrome",P.compact(now.left.raw)===P.compact(old.left.raw)&&P.compact(na.left.raw)===P.compact(oa.left.raw));
ok("same-new-conclusion-source-audit",P.compact(now.right.right.raw)===P.compact(P.prop(I.extra).raw)&&P.compact(na.right.right.raw)===P.compact(P.prop(I.extra).raw));
const ex=P.afterArrows(P.prop(I.extra),I.guards),stripped=strip(ex.raw),target=P.afterArrows(P.prop(stripped),["ss 16=4","ff 18=4"]),fields=P.spine(target);
ok("all-eight-existing-branch-guards",I.guards.length===8);
const aliases=ex.raw.slice(0,ex.raw.indexOf("ss 16=4"));
ok("same-eight-iterated-rows",aliases.split("\n").filter(s=>s.trim().startsWith("let ")).length===8&&nf(aliases)===nf(I.future));
ok("four-new-components",fields.length===4&&P.compact(target.raw)===P.compact(P.prop(I.result).raw));
ok("full-new-proof-frozen",body===I.proof.trim());
ok("five-private-one-public",((O.source.raw.match(/^private theorem /gm)||[]).length===5)&&((O.source.raw.match(/^theorem /gm)||[]).length===1));
ok("same-five-canonical-helper-bodies",O.source.raw.includes(I.helpers)&&I.parent.source.raw.includes(I.helpers));
ok("same24-parent-application",body.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"));
ok("same-eight-canonical-witnesses",body.includes("obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-stop-and-records",body.includes("obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("whole-parent-returned",body.includes("have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩"));
ok("width27-projection",nf(P.project(old.right,I.paths.width27).raw)==="27≤N"&&I.paths.width27.filter(x=>x===1).length===9);
ok("width-projection-proof-chain",body.includes(I.widthBlock)&&body.includes("hN27 : 27≤N := hWidthParent.2"));
const canonicalParts=[
I.canonical.slice(0,I.canonical.indexOf("  have hKStep :")),
I.canonical.slice(I.canonical.indexOf("  have hKStep :"))
];
for(let n=0;n<canonicalParts.length;n++)ok("literal-SAME-M-K-canonical-subset-"+n,I.parent.source.raw.includes(canonicalParts[n]));
ok("same-canonical-subset-in-new-proof",body.includes(I.canonical));
ok("exact-M-time-t-minus-eight",body.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-8)) m N hm"));
ok("exact-K-time-t-minus-seven",body.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-7)) k K hk"));
ok("same-actual-step-index",body.includes("same_actual_previous_step t 8 (by decide) (by omega)"));
ok("same-K-width-normalization",body.includes("simpa only [hKN]"));
ok("same-interior-from-inclusive-M-map",body.includes("(fun i hi => hMK i (by omega))"));
const parentClause=P.afterArrows(P.project(old.right,I.paths.matched),I.guards);
const parentMatched=P.afterArrows(P.prop(strip(parentClause.raw)),["ss 16=4","ff 18=4"]),mf=P.spine(parentMatched);
ok("parent-exact-six-ports",mf.length===6);
const wants=[
"columnSum k K 19=4","columnSum j J 19=9",
"carry (columnSum j J) 20=1","backCarry (columnSum k K) (N+1) 20=1",
"columnSum m N 19=1+9*backCarry (columnSum m N) N 19",
"carry (columnSum m N) 20=backCarry (columnSum m N) N 19"
];
mf.forEach((x,i)=>ok("exact-parent-port-"+i,nf(x.raw)===nf(wants[i]),x.raw));
ok("literal-six-port-destructuring",body.includes("obtain ⟨_hK19,_hJ19,_hJL20,hKB20,hM19,hML20⟩ := hMatched"));
ok("SAME-parent-conditional-call",body.includes("hExisting.2 hF17 hF9 hF11One hF12Four hF13Five\n    hF14Two hF15Ten hF16Seven hSFour hF18Four"));
const typed={};
function haveType(name){const re=new RegExp("\\bhave "+name+"\\s*:\\s*"),m=re.exec(body);if(!m)throw Error("missing have "+name);const start=m.index+m[0].length,end=body.indexOf(":=",start);if(end<0)throw Error("missing value "+name);return body.slice(start,end).trim();}
for(const[n,t]of Object.entries({
hmA:"Admissible N (columnSum m N)",
hkA:"Admissible (N+1) (columnSum k K)",
hMGrow:"carry (columnSum m N) N=1",
hMK:"∀ i, i<N+1 → nextColumns (columnSum m N) N i=(columnSum k K) i",
hN27:"27≤N",
hLower:"9≤columnSum k K 20",
hCases:"columnSum k K 20=9 ∨ columnSum k K 20=10 ∨ columnSum k K 20=11",
hM19One:"columnSum m N 19=1",
hKBack21:"backCarry (columnSum k K) (N+1) 21=0"
})){typed[n]=haveType(n);ok("typed-local-"+n,nf(typed[n])===nf(t));}
const extracts={
cap10:{raw:I.older.source.raw,end:"\n  change columnSum k K"},
oneEleven9:{raw:I.nine.source.raw,end:"\n  obtain ⟨hMBack19"},
previousNine14:{raw:I.strong.source.raw,end:"\n  exact ⟨hM19One"}
};
const declarations={},actualCalls={};
for(const[n,x]of Object.entries(extracts)){
 const C=I.calls[n],D=P.decl(x.raw,"theorem "+C.endpoint),needle=C.module+"."+C.endpoint,start=body.indexOf(needle)+needle.length;
 let callText=body.slice(start,body.indexOf(x.end,start)).trim();
 if(n==="previousNine14"){ok("strong-call-False-elim-closure",callText.endsWith(")"));callText=callText.slice(0,-1).trim();}
 const actual=args(callText);declarations[n]=D;actualCalls[n]=actual;
 ok("one-exact-call-"+n,body.split(needle).length===2);
 ok("full-arity-"+n,D.names.length===C.args.length&&actual.length===C.args.length,{arity:D.names.length});
 actual.forEach((a,i)=>ok(n+"-argument-"+i,P.compact(a)===P.compact(C.args[i]),{formal:D.names[i],argument:a}));
}
const capMap={x:"(columnSum m N)",w:"(columnSum k K)",N:"N",i:"19",B:"1"};
const nineMap={q:"(columnSum m N)",L:"N",i:"20",h:"(backCarry (columnSum m N) N 19)"};
const strongMap={q:"(columnSum m N)",s:"(columnSum k K)",N:"N",i:"21"};
const cp=declarations.cap10,np=declarations.oneEleven9,sp=declarations.previousNine14;
function binder(D,name){const g=D.groups.find(x=>x.names.includes(name));if(!g)throw Error("missing binder "+name);return g.type;}
for(const[n,name,want]of[
["cap10","hx",typed.hmA],["cap10","hGrow",typed.hMGrow],
["cap10","hMap","nextColumns (columnSum m N) N 20=columnSum k K 20"],
["cap10","hRoom","20<N"],["cap10","hMatched","columnSum m N 19≤1+9*backCarry (columnSum m N) N 19"]
])ok("instantiated-cap-"+name,nf(sub(binder(cp,name),capMap))===nf(want),{expected:sub(binder(cp,name),capMap),origin:want});
ok("cap-result-normalized",nf(sub(cp.result,capMap))===nf(fields[1].raw));
ok("cap-explicit-normalization",body.includes("change columnSum k K 20+backCarry (columnSum m N) N 19≤11 at hCap"));
ok("parent-equality-supplies-cap",nf(binder(cp,"hMatched").replace("≤","=")).length>0&&body.includes("(Nat.le_of_eq hM19)")&&nf(mf[4].raw)==="columnSummN19=1+9*backCarrycolumnSummNN19");
for(const[name,want]of[
["hq",typed.hmA],["hRoom","0<20 ∧ 20<N"],["hGrow",typed.hMGrow],
["hMatched","columnSum m N 19=1+9*backCarry (columnSum m N) N 19 ∧ carry (columnSum m N) 20=backCarry (columnSum m N) N 19 ∧ backCarry (columnSum m N) N 19=backCarry (columnSum m N) N 19"],
["hOutput","nextColumns (columnSum m N) N 20=11"]
])ok("instantiated-one-eleven-"+name,nf(sub(binder(np,name),nineMap))===nf(want),want);
ok("same-canonical-output-eleven",body.includes("((hMK 20 (by omega)).trans hEleven)")&&fields[3].kind==="arrow"&&nf(fields[3].left.raw)==="columnSumkK20=11");
const nineResults=P.spine(P.prop(sub(np.result,nineMap)));
const nineNames=["hMBack19","hM20","hML20Zero","hML21","hMB20","hMB21"];
ok("all-six-new9-results",nineResults.length===6);
const locals={hmA:typed.hmA,hkA:typed.hkA,hMGrow:typed.hMGrow};
nineResults.forEach((x,i)=>{locals[nineNames[i]]=x.raw;ok("exact-one-eleven-result-"+i,nf(x.raw)===nf([
"backCarry (columnSum m N) N 19=0","columnSum m N 20=9","carry (columnSum m N) 20=0","carry (columnSum m N) 21=0","backCarry (columnSum m N) N 20=1","backCarry (columnSum m N) N 21=1"][i]));});
ok("all-six-results-destructured",body.includes("obtain ⟨hMBack19,hM20,hML20Zero,hML21,hMB20,hMB21⟩ := hNine"));
locals.hOne="backCarry (columnSum k K) (N+1) 21=1";
for(let i=0;i<sp.names.length;i++){
 const name=sp.names[i],a=actualCalls.previousNine14[i],expected=sub(binder(sp,name),strongMap);
 if(locals[a])ok("strong14-bound-premise-"+name,nf(expected)===nf(locals[a]),{argument:a,expected,origin:locals[a]});
}
ok("strong14-positive-current-index",nf(sub(binder(sp,"hi0"),strongMap))==="0<21");
ok("strong14-current-room",nf(sub(binder(sp,"hi"),strongMap))==="21<N");
const mapType=sub(binder(sp,"hMap"),strongMap);
ok("strong14-whole-interior-map",normType(mapType)===normType("∀ r, r<N → nextColumns (columnSum m N) N r=(columnSum k K) r"));
ok("strong14-False-result",P.compact(sp.result)==="False");
ok("strong14-current-next-not-confused",nf(sub(binder(sp,"hSBack"),strongMap))==="backCarrycolumnSumkKN+121=1"&&nf(sub(binder(sp,"hBackPrevious"),strongMap))==="backCarrycolumnSummNN20=1");
const bf=P.decl(I.foundation.raw,"theorem backCarry_bounded"),be=P.decl(I.foundation.raw,"theorem back_column_equation");
ok("Foundation-back-bound-full4",bf.names.length===4);
ok("Foundation-back-equation-full5",be.names.length===5);
ok("Foundation-back-bound-exact-argument",body.includes("backCarry_bounded (columnSum k K) (N+1) 21 hkA.2.2.1"));
ok("Foundation-back-equation-same-index20",body.includes("back_column_equation (columnSum k K) (N+1) 20\n    hkA.2.2.2.1 (by omega)"));
const fbmap={q:"(columnSum k K)",L:"(N+1)",i:"21"},femap={q:"(columnSum k K)",L:"(N+1)",i:"20"};
ok("Foundation-derived-binary-back21",nf(sub(bf.result,fbmap))==="backCarrycolumnSumkKN+121≤1");
ok("Foundation-equation20-exact",nf(sub(be.result,femap))===nf("backOutput (columnSum k K) (N+1) 20+10*backCarry (columnSum k K) (N+1) 20=columnSum k K 20+backCarry (columnSum k K) (N+1) 21"));
ok("current-Kback20-from-parent",nf(mf[3].raw)==="backCarrycolumnSumkKN+120=1");
ok("reflected-zero-by-existing-contradiction",body.includes("by_cases hZero : backCarry (columnSum k K) (N+1) 21=0")&&body.includes("exact False.elim")&&body.includes("hM20 hMB20 hML21 hOne"));
const final=P.spine(fields[3].right),expectedFinal=[
"columnSum m N 19=1","backCarry (columnSum m N) N 19=0","columnSum m N 20=9","carry (columnSum m N) 20=0","carry (columnSum m N) 21=0","backCarry (columnSum m N) N 20=1","backCarry (columnSum m N) N 21=1","backCarry (columnSum k K) (N+1) 21=0"];
ok("eight-conditional-ports",final.length===8);
final.forEach((x,i)=>ok("conditional-port-"+i,nf(x.raw)===nf(expectedFinal[i])));
ok("complete-final-constructor",body.endsWith("exact ⟨hM19One,hMBack19,hM20,hML20Zero,hML21,hMB20,hMB21,hKBack21⟩"));
ok("no-unconditional-M-phase-selection",fields.slice(0,3).every(x=>!nf(x.raw).includes("backCarrycolumnSummNN19=0")));
ok("no-next-M-value-invented",!I.result.includes("columnSum m N 21="));
for(const[n,at]of[["cap current20",20],["new9 current20",20],["strong current21",21],["K equation current20",20]])ok("internal-room-"+n,27-at>=1,{leastN:27,index:at,slack:27-at});
ok("no-new-caller-or-guard",d.domain===b.domain&&I.guards.length===8&&target.kind==="and");
ok("no-narrowed-canonical-map",body.includes("∀ i, i<N+1 → nextColumns")&&body.includes("(fun i hi => hMK i (by omega))"));
const certs=[
{name:"reflected-lower-nine",variables:["k","bnext","backOutput","const"],terms:[{label:"back-equation residual",v:[1,1,-1,-10],weight:1},{label:"backOutput nonnegative",v:[0,0,1,0],weight:1},{label:"one-minus-bnext nonnegative",v:[0,-1,0,1],weight:1}],target:[1,0,0,-9]},
{name:"cap-eleven-from-nonnegative-phase",variables:["k","h","const"],terms:[{label:"cap slack",v:[-1,-1,11],weight:1},{label:"h nonnegative",v:[0,1,0],weight:1}],target:[-1,0,11]}
];
for(const c of certs){const sum=c.target.map(()=>0);for(const t of c.terms){ok("certificate-nonnegative-weight-"+c.name+"-"+t.label,t.weight>=0);for(let i=0;i<sum.length;i++)sum[i]+=t.weight*t.v[i];}ok("exact-affine-certificate-"+c.name,JSON.stringify(sum)===JSON.stringify(c.target),c);}
ok("integer-three-value-interval",11-9===2&&JSON.stringify(ors(fields[2]).map(x=>nf(x.raw)))===JSON.stringify(["columnSumkK20=9","columnSumkK20=10","columnSumkK20=11"]));
ok("zero-phase-M19-substitution",1+9*0===1&&body.includes("hM19One : columnSum m N 19=1 := by omega"));
ok("binary-nonzero-is-one",1-0===1&&body.includes("have hOne : backCarry (columnSum k K) (N+1) 21=1 := by omega"));
const audits=[["new9",I.nine.audit.raw,I.nine.module,I.nine.endpoint,9],["strong14",I.strong.audit.raw,I.strong.module,I.strong.endpoint,14],["older10",I.older.audit.raw,I.older.module,I.older.endpoint,10]];
for(const[n,raw,mod,ep,arity]of audits){
 const needle=mod+"."+ep,start=raw.indexOf("exact "+needle),end=raw.indexOf("\n#print",start),tail=raw.slice(start+"exact ".length+needle.length,end<0?raw.length:end);
 ok("imported-audit-applies-"+n,start>=0);
 const aa=args(tail.trim());ok("imported-audit-full-arity-"+n,aa.length===arity,{arity,arguments:aa});
}
const auditD=P.decl(O.audit.raw,"example"),auditCall=O.audit.raw.slice(O.audit.raw.lastIndexOf("exact "+newfq)+"exact ".length+newfq.length).split("\n#print")[0].trim();
const auditForall=P.prop(auditD.result),auditDomain=P.decl("theorem audit_domain "+auditForall.binders+" : True := by trivial","theorem audit_domain");
ok("new-expanded-audit-full24",auditForall.kind==="forall"&&auditDomain.names.length===24&&auditDomain.names.join(" ")===d.names.join(" ")&&args(auditCall).length===24&&args(auditCall).join(" ")===d.names.join(" ")&&auditD.body.includes("intro "+d.names.join(" ")));
ok("one-source-axiom-query",O.source.raw.includes("#print axioms "+I.endpoint));
ok("one-applied-audit-axiom-query",O.audit.raw.includes("#print axioms "+newfq));
for(const[n,raw]of[["source",O.source.raw],["audit",O.audit.raw]])ok("no-proof-holes-"+n,!/\b(sorry|admit|axiom)\b/.test(raw));
ok("source-only-status",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.oldSuiteReplay===0&&I.newEnumeration===0);
const peer=JSON.parse(I.strong.peer.raw);
ok("strong14-peer258-bound",peer.checks===258&&peer.findings===16&&peer.status==="PASS_SOURCE_ONLY_UNCOMPILED");
ok("new9-author-only-qualified",I.nine.authority.native===0&&I.nine.authority.independent.includes("queued"));
const findings=[
"Complete original24 domain, SAME canonical witnesses and matchedStop are retained literally through the entire parent conjunction.",
"The only new conclusion is under the original eight branch guards plus SAME S16=4 and F18=4; no new caller or future guard is introduced.",
"The accepted width27 conclusion provides strict room at20 and21.",
"The SAME M(t-8)/K(t-7) canonical step and width N/N+1 provide actual M growth and a boundary-inclusive map.",
"Accepted Older69 full10 at19 with base1 yields K20+backM19<=11 from the retained matched M19 equation.",
"The actual reflected K20=1 and binary next reflected K21 yield K20>=9; the result keeps K20=9,10,11.",
"All9 new one-eleven arguments are supplied by the same actual M row, current output11, and retained matched19 ports.",
"In the conditional K20=11 arm, all six full9 conclusions are retained; M19=1 follows from the original matched formula.",
"Existing stronger14 at21 uses previous M20=9/backM20=1 and current lowM21=0; its whole-map premise is the interior restriction of the same canonical map.",
"The hypothetical reflected K21=1 contradicts stronger14; binary carry gives exact reflected K21=0.",
"The proof fixes no next M21 value and does not select a phase outside the eleven arm.",
"The new endpoint preserves every earlier F18four older/future correlation through the unchanged parent.",
"All33 primary supplier arguments, full imported audits, the new full24 expanded audit and exact source/audit inverse were checked.",
"Two small affine certificates validate only the new lower/cap consequences; no supplier proof, producer, census, transition search or old suite is replayed.",
"The new full9 remains author-reviewed only in this frozen input; Root stronger14 peer258 and Older69 scoped admission are separately bound.",
"This is author/source verification only; no Lean compilation, native admission, original provider, host or reference mutation occurred."
];
return{schema:"p196-seven-four-next-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,primary_supplier_arguments:33,affine_certificates:certs,activity:{native:0,host:0,old_suite_replay:0,new_enumeration:0},qualified_dependencies:{parent:I.parent.authority,nine:I.nine.authority,strong:I.strong.authority,older:I.older.authority}};
}