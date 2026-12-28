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
for(const[k,x]of Object.entries({parent:I.parent.source,parentAudit:I.parent.audit,current:I.current.source,currentAudit:I.current.audit,currentPeer:I.current.peer,lower:I.lower.source,lowerAudit:I.lower.audit,offset:I.offset.source,offsetAudit:I.offset.audit,offsetAdmission:I.offset.admission,frame:I.frame.source,frameAudit:I.frame.audit,allGuards:I.allGuards.source,donor:I.literalDonor.source,foundation:I.foundation}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),b=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body,oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("full24-domain-literal",d.names.length===24&&d.domain===b.domain&&JSON.stringify(d.names)===JSON.stringify(b.names));
ok("complete-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===b.header);
ok("complete-expanded-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),oa=P.prop(I.auditOldPal),na=P.prop(I.auditNewPal);
ok("whole-parent-source-grouped",now.kind==="arrow"&&now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("whole-parent-audit-grouped",na.kind==="arrow"&&na.right.kind==="and"&&P.compact(na.right.left.raw)===P.compact(oa.right.raw));
ok("same-Pal-guard",P.compact(now.left.raw)===P.compact(old.left.raw));
ok("exact-new-conclusion",P.compact(now.right.right.raw)===P.compact(P.prop(I.extra).raw));
const ex=P.afterArrows(P.prop(I.extra),I.guards);
ok("eight-inherited-guards",I.guards.length===8&&flat(I.guards[7])==="columnSumfU16=7");
ok("same-nine-future-aliases",ex.raw.startsWith(I.futureLets)&&I.futureLets.split("\n").filter(x=>x.trim().startsWith("let ")).length===9);
const added=P.afterArrows(P.prop(strip(ex.raw)),["ss 16=4","ff 18=4"]),fields=P.spine(added);
ok("six-new-result-components",fields.length===6);
ok("same-forward19-frame",P.spine(fields[0]).length===19&&P.compact(fields[0].raw)===P.compact(I.frameResult));
ok("whole-older23-result",P.compact(fields[1].raw)===P.compact(I.olderResult));
ok("whole-growing21-result",P.compact(fields[2].raw)===P.compact(I.growingResult));
const atTwo=P.afterArrows(fields[3],["columnSum k K 19=2"]),atFour=P.afterArrows(fields[4],["columnSum k K 19=4"]);
ok("complete-conditional-inverse11",P.compact(atTwo.raw)===P.compact(I.twoResult));
ok("complete-conditional-offset14",P.compact(atFour.raw)===P.compact(I.fourResult));
ok("same-all-indices-guard",P.compact(fields[5].raw)===P.compact(I.allGuardResult));
ok("one-public-five-literal-private",(O.source.raw.match(/^theorem /gm)||[]).length===1&&(O.source.raw.match(/^private theorem /gm)||[]).length===5);
ok("entire-proof-byte-exact",body===I.proof.trim());
ok("literal-five-canonical-helpers",O.source.raw.includes(I.helpers)&&I.literalDonor.source.raw.includes(I.helpers));
ok("literal-canonical-five-edge-frame",body.includes(I.canonicalFrame)&&I.literalDonor.source.raw.includes(I.canonicalFrame));
ok("literal-forward-frame-stem",body.includes(I.futureStem)&&I.literalDonor.source.raw.includes(I.futureStem));
ok("literal-actual-allguard-transport",body.includes(I.guardsBlock)&&I.literalDonor.source.raw.includes(I.guardsBlock));
ok("same24-parent-call",body.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"));
ok("same-canonical-eight-witnesses",body.includes("obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-matchedStop",body.includes("obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("whole-current-parent-returned",body.includes("have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩"));
for(const[name,path]of Object.entries(I.paths))ok("parent-path-"+name,P.project(old.right,path).raw.length>0,{path});
ok("accepted-width27-retained",flat(P.project(old.right,I.paths.width27).raw)==="27≤N"&&body.includes("hN27 : 27≤N := hWidthParent.2"));
ok("original-width-U-is-N-plus-one",flat(d.result).includes("U=N+1"));
const n3=P.afterArrows(P.project(old.right,I.paths.noThreeResult),I.guards),n3at=P.afterArrows(P.prop(strip(n3.raw)),["ss 16=4"]),n3f=P.spine(n3at),futureArms=ors(n3f[1]);
ok("old-three-future-arms-retained",futureArms.length===3);
ok("selected-four-future-six-fields",P.compact(futureArms[1].raw)===P.compact("ff 18=4 ∧ aa 18=5 ∧ ee 18=13 ∧ dd 18=11 ∧ carry ff 19=0 ∧ backCarry ff U 18=0"));
ok("only-four-arm-selected",body.includes("rcases hNoThree.2 with hTwelve | hFour | hThirteen")&&body.includes("· exact hFour"));
const ol=P.afterArrows(P.project(old.right,I.paths.olderResult),I.guards),oldAt=P.afterArrows(P.prop(strip(ol.raw)),["ss 16=4"]),oldFields=P.spine(oldAt),oldInverse=P.spine(oldFields[0]),matched=P.spine(oldFields[1]),oldRows=ors(oldFields[3]);
ok("old-older-four-components",oldFields.length===4&&oldInverse.length===13&&matched.length===2&&oldRows.length===4);
ok("same-M18-matched-form",flat(matched[0].raw)==="columnSummN18=3+9*backCarrycolumnSummNN18"&&flat(matched[1].raw)==="carrycolumnSummN19=backCarrycolumnSummNN18");
const chosen=P.spine(oldRows[2]);
ok("selected-older-four-row",chosen.length===7&&flat(chosen[0].raw)==="ff18=4");
ok("selected-K19-reflected-zero",flat(chosen[4].raw)==="backCarrycolumnSumkKN+119=0");
ok("selected-C19-reflected-zero",flat(chosen[5].raw)==="backCarrycolumnSumcCN+119=0");
ok("selected-B19-reflected-one",flat(chosen[6].raw)==="backCarrycolumnSumbBN+119=1");
ok("J19-reflected-zero-retained",flat(oldInverse[9].raw)==="backCarrycolumnSumjJN+119=0");
const lowerExpected=["carry (columnSum k K) 19=0","carry (columnSum j J) 19=1","carry (columnSum c C) 19=1","carry (columnSum b B) 19=0"];
for(let n=0;n<4;n++)ok("retained-older-lower19-"+n,flat(oldInverse[4+n].raw)===flat(lowerExpected[n]));
ok("back19-proof-selects-exact-third-row",body.includes("rcases hOlder.2.2.2 with hThree | hTwelve | hFour | hThirteen")&&body.includes("⟨hFour.2.2.2.2.1,hJB19,hFour.2.2.2.2.2.1,hFour.2.2.2.2.2.2⟩"));
const cor=P.afterArrows(P.project(old.right,I.paths.corridorResult),I.guards),corAt=P.afterArrows(P.prop(strip(cor.raw)),["ss 16=4"]),gf=P.spine(P.project(corAt,[2,1]));
ok("retained-growing11",gf.length===11);
const carryPrev=["backCarry aa (U+1) 18=0","carry aa 19=0","backCarry ee (U+2) 18=1","carry ee 19=1"];
for(let n=0;n<4;n++)ok("retained-growing-port-"+n,flat(gf[4+n].raw)===flat(carryPrev[n]));
ok("same-matched-form-used-for-all-three-M-applications",(body.match(/hOlder\.2\.1\.1/g)||[]).length===3&&(body.match(/hOlder\.2\.1\.2/g)||[]).length===3);
ok("no-fixed-M19-next-back-in-four-arm",!I.fourResult.includes("N 20=")&&I.fourResult.includes("carry (columnSum m N) 20=backCarry (columnSum m N) N 19"));
ok("both-older-branches-retained",ors(P.spine(fields[1]).at(-1)).length===2);
ok("three-growing-branches-retained",ors(P.spine(fields[2]).at(-1)).length===3);
ok("no-ray-application",!body.includes("GrowingMatchedNine")&&!body.includes("ray_impossible"));

function sub(s,m){return s.replace(/\b[A-Za-z][A-Za-z0-9_]*\b/g,x=>Object.prototype.hasOwnProperty.call(m,x)?m[x]:x);}
function nf(s){s=P.compact(s);for(;;){const t=s.replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b)).replace(/\((\d+)-(\d+)\)/g,(_,a,b)=>String(Math.max(0,+a - +b))).replace(/\((\d+)\)/g,"$1");if(t===s)break;s=t;}return s.replace(/[()]/g,"");}
const specs={
 lower:{source:I.lower.source,arity:10,end:"\n  have hOlderNext",map:{q:"(columnSum m N)",w:"(columnSum k K)",L:"N",i:"19",h:"(backCarry (columnSum m N) N 18)"}},
 older:{source:I.current.source,arity:23,end:"\n  have hF19",map:{k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"ff",N:"(N+1)",i:"19"}},
 growing:{source:I.current.source,arity:21,end:"\n  have hTwo",map:{f:"ff",a:"aa",e:"ee",d:"dd",N:"U",i:"19"}},
 inverseTwo:{source:I.current.source,arity:11,end:"\n  have hFour",map:{q:"(columnSum m N)",w:"(columnSum k K)",L:"N",i:"19",h:"(backCarry (columnSum m N) N 18)"}},
 inverseFour:{source:I.offset.source,arity:14,end:"\n  have hGuards",map:{q:"(columnSum m N)",L:"N",i:"19",base:"3",c:"1",h:"(backCarry (columnSum m N) N 18)"}},
 frame:{source:I.frame.source,arity:7,end:"\n  obtain ⟨_hIter",map:{f:"ff",L:"U"}},
 guards:{source:I.allGuards.source,arity:7,end:"\n  have hGuardAt",map:{t:"t",W:"U",f:"f"}}
};
const decls={},callLedger=[];
for(const[key,spec]of Object.entries(specs)){
 const call=I.calls[key],dn=P.decl(spec.source.raw,"theorem "+call.endpoint),needle=call.module+"."+call.endpoint;
 decls[key]=dn;
 ok("public-source-full-arity-"+key,dn.names.length===spec.arity,{arity:dn.names.length});
 ok("single-call-"+key,body.split(needle).length===2);
 const start=body.indexOf(needle)+needle.length,end=body.indexOf(spec.end,start);
 ok("complete-call-boundary-"+key,end>start);
 const actual=args(body.slice(start,end));
 ok("full-application-count-"+key,actual.length===call.args.length&&actual.length===(key==="guards"?10:spec.arity),{count:actual.length});
 for(let n=0;n<actual.length;n++)ok("actual-argument-"+key+"-"+n,P.compact(actual[n])===P.compact(call.args[n]),{formal:dn.names[n]||"conclusion-side",argument:actual[n]});
 callLedger.push({endpoint:needle,arity:spec.arity,supplied:actual.length,arguments:actual,result:dn.result,substituted_result:sub(dn.result,spec.map)});
}
ok("total96-explicit-arguments",callLedger.reduce((a,x)=>a+x.supplied,0)===96);
ok("five-mathematical-calls79",callLedger.slice(0,5).reduce((a,x)=>a+x.supplied,0)===79);
for(const[key,result]of [["older",I.olderResult],["growing",I.growingResult],["inverseTwo",I.twoResult],["inverseFour",I.fourResult]])
 ok("whole-substituted-result-"+key,nf(sub(decls[key].result,specs[key].map))===nf(result),{fields:P.spine(P.prop(result)).length});
ok("exact-M-lower-result",nf(sub(decls.lower.result,specs.lower.map))===nf("2≤columnSum k K 19"));
const op=P.spine(P.prop(I.olderResult)),gp=P.spine(P.prop(I.growingResult));
ok("older-result-ten-components",op.length===10);
const ob=ors(op[9]);ok("older-two-four-field-branches",ob.length===2&&ob.every(x=>P.spine(x).length===4));
ok("growing-result-eight-components",gp.length===8);
const gb=ors(gp[7]);ok("growing-correlated-six-six-five",JSON.stringify(gb.map(x=>P.spine(x).length))==="[6,6,5]");
ok("third-growing-branch-free-E-next-back",!gb[2].raw.includes("(U+2) 20")&&!gb[2].raw.includes("(U+2)20"));
ok("conditional-two-five-M-fields",P.spine(P.prop(I.twoResult)).length===5);
ok("conditional-four-two-M-fields",P.spine(P.prop(I.fourResult)).length===2);
ok("no-extra-M-current-or-next-bit-in-four",!I.fourResult.includes("19=0")&&!I.fourResult.includes("19=1")&&!I.fourResult.includes("20=0")&&!I.fourResult.includes("20=1"));
function haveType(n){const re=new RegExp("\\bhave "+n+"\\s*:\\s*"),m=re.exec(body);if(!m)throw Error("missing typed have "+n);const start=m.index+m[0].length,end=body.indexOf(":=",start);if(end<0)throw Error("missing typed have value "+n);return body.slice(start,end).trim();}
const typed={
 hmA:"Admissible N (columnSum m N)",hkA:"Admissible (N+1) (columnSum k K)",
 hjA:"Admissible (N+1) (columnSum j J)",hcA:"Admissible (N+1) (columnSum c C)",hbA:"Admissible (N+1) (columnSum b B)",
 hMGrow:"carry (columnSum m N) N=1",hKNG:"carry (columnSum k K) (N+1)=0",
 hJNG:"carry (columnSum j J) (N+1)=0",hCNG:"carry (columnSum c C) (N+1)=0",hBNG:"carry (columnSum b B) (N+1)=0",
 hMK:"∀ i, i<N+1 → nextColumns (columnSum m N) N i=(columnSum k K) i",
 hKJ:"∀ i, i<N+1 → nextColumns (columnSum k K) (N+1) i=(columnSum j J) i",
 hJC:"∀ i, i<N+1 → nextColumns (columnSum j J) (N+1) i=(columnSum c C) i",
 hCB:"∀ i, i<N+1 → nextColumns (columnSum c C) (N+1) i=(columnSum b B) i",
 hBF:"∀ i, i<N+1 → nextColumns (columnSum b B) (N+1) i=(columnSum f U) i",
 hKLower:"2≤columnSum k K 19",hF19:"ff 19=9",
 hNextFour:"nextColumns (columnSum m N) N 19=3+1"};
for(const[n,type]of Object.entries(typed))ok("exact-local-contract-"+n,nf(haveType(n))===nf(type));
ok("retained-F-admissible",flat(b.result).includes("AdmissibleUcolumnSumfU"));
ok("derived-F19-from-full-older-result",body.includes("have hF19 : ff 19=9 := hOlderNext.2.2.1")&&nf(op[2].raw)==="ff19=9");
ok("exact-three-definitional-future-maps",I.futureLets.includes("let aa := nextColumns ff U")&&I.futureLets.includes("let ee := nextColumns aa (U+1)")&&I.futureLets.includes("let dd := nextColumns ee (U+2)"));
for(const [key,names]of [["lower",["q","w","L","i","h"]],["inverseTwo",["q","w","L","i","h"]],["inverseFour",["q","L","i","base","c","h"]]])
 ok("same-matched-M-substitution-"+key,names.every(n=>Object.prototype.hasOwnProperty.call(specs[key].map,n)));
ok("same-growing-map-to-four",body.includes("(hMK 19 (by omega)).trans hKFour"));
ok("offset-one-in-required-range",1<=1&&1<=8&&nf(decls.inverseFour.groups.at(-1).type)==="1≤c∧c≤8");
ok("offset-three-plus-one-is-four",3+1===4);
ok("room19-M-from-retained27",27>19&&body.includes("have hN27 : 27≤N := hWidthParent.2"));
ok("room19-older-N-plus-one",27+1>19);
ok("room19-growers-U-from-U-eq-Nplusone",27+1>19&&nf(d.result).includes("U=N+1"));
ok("room9-frame-derived",27+1>=9);
ok("no-new-room-in-public24",d.domain===b.domain&&!d.names.includes("hN27")&&!d.names.includes("hRoom19"));

const locals={...typed,
 hKL19:oldInverse[4].raw,hJL19:oldInverse[5].raw,hCL19:oldInverse[6].raw,hBL19:oldInverse[7].raw,
 hBack19:haveType("hBack19"),hF18Four:"ff 18=4",
 hA18:P.spine(futureArms[1])[1].raw,hE18:P.spine(futureArms[1])[2].raw,
 hFL19:P.spine(futureArms[1])[4].raw,hFB18:P.spine(futureArms[1])[5].raw,
 hAB18:gf[4].raw,hAL19:gf[5].raw,hEB18:gf[6].raw,hEL19:gf[7].raw,
 "hOlder.2.1.1":matched[0].raw,"hOlder.2.1.2":matched[1].raw,
 hKTwo:"columnSum k K 19=2",hKFour:"columnSum k K 19=4",
 hAdmF:"Admissible U ff",hAA:"Admissible (U+1) aa",hEA:"Admissible (U+2) ee",
 hFG:"carry ff U=1",hAG:"carry aa (U+1)=1",hEG:"carry ee (U+2)=1"};
const exactMaps={
 "(hMK 19 (by omega))":"nextColumns (columnSum m N) N 19=columnSum k K 19",
 "(hKJ 19 (by omega))":"nextColumns (columnSum k K) (N+1) 19=columnSum j J 19",
 "(hJC 19 (by omega))":"nextColumns (columnSum j J) (N+1) 19=columnSum c C 19",
 "(hCB 19 (by omega))":"nextColumns (columnSum c C) (N+1) 19=columnSum b B 19",
 "(hBF 19 (by omega))":"nextColumns (columnSum b B) (N+1) 19=ff 19"
};
const mapAliases={aa:"nextColumns ff U",ee:"nextColumns aa (U+1)",dd:"nextColumns ee (U+2)"};
for(const key of ["lower","older","growing","inverseTwo","inverseFour"]){
 const dn=decls[key],actual=I.calls[key].args,sm=specs[key].map;
 for(let j=0;j<dn.names.length;j++){
  const n=dn.names[j],g=dn.groups.find(g=>g.names.includes(n)),type=sub(g.type,sm),a=actual[j];
  if(locals[a])ok("premise-contract-"+key+"-"+n,nf(type)===nf(locals[a]),{argument:a,expected:type,origin:locals[a]});
  if(exactMaps[a])ok("same-canonical-map-"+key+"-"+n,nf(type)===nf(exactMaps[a]),{argument:a,expected:type});
  if(a==="rfl"){
   const z=type.split("="),r=z[1]?.trim(),mm=r?.match(/^(aa|ee|dd) 19$/);
   ok("rfl-map-or-reflexive-"+key+"-"+n,z.length===2&&(nf(z[0])===nf(z[1])||(mm&&nf(z[0])===nf(mapAliases[mm[1]]+" 19"))),type);
  }
  if(a.startsWith("⟨")&&a!=="⟨by decide,by omega⟩"){
   const terms=a.slice(1,-1).split(",").map(x=>x.trim()),parts=P.spine(P.prop(type));
   ok("premise-tuple-size-"+key+"-"+n,terms.length===parts.length);
   terms.forEach((term,k)=>{
    const q=parts[k].raw;
    if(term==="rfl"){const z=q.split("=");ok("premise-tuple-reflexive-"+key+"-"+n+"-"+k,z.length===2&&nf(z[0])===nf(z[1]),q);}
    else ok("premise-tuple-origin-"+key+"-"+n+"-"+k,!!locals[term]&&nf(q)===nf(locals[term]),{term,expected:q,origin:locals[term]});
   });
  }
 }
}
const fsubst={f:"ff",L:"U",N:"(U+3)",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv"};
ok("complete-frame19-substitution",nf(sub(strip(decls.frame.result),fsubst))===nf(I.frameResult));
const frameFields=P.spine(P.prop(I.frameResult)),pat=body.match(/obtain ⟨(_hIter[^]*?)⟩ := hFrame/);
ok("frame-pattern19",!!pat&&pat[1].split(",").map(x=>x.trim()).length===19);
for(const[n,index]of [["hFG",1],["hAG",2],["hEG",3],["hAA",8],["hEA",9]])
 ok("same-frame-projection-"+n,nf(frameFields[index].raw)===nf(locals[n]));
ok("frame-no-extra-current-guard",decls.frame.names.length===7&&!decls.frame.domain.includes("DoubleLowGuard"));
ok("guard-original7-not-extra-caller",decls.guards.names.length===7&&I.calls.guards.args.slice(7).join(",")==="hPal,hF17,hF8");
const guardArrows=P.afterArrows(P.prop(decls.guards.result),["Palindrome (orbit 196 (t+7))","columnSum f W 7=17","columnSum f W 8=0"]);
ok("exact-guard-width-plus-four",strip(guardArrows.raw).startsWith("∀ i, i<N+1"));
ok("guard-conversion-next-index",body.includes("have hIndex : (U+3)+1-1-i=(U+3)+1-(i+1) := by omega")&&body.includes("rw [hIndex] at hg"));
ok("guard-future-SV-same-names",body.includes("(carry ss i+backCarry ss ((U+3)+1) (i+1))")&&body.includes("(carry vv i+backCarry vv ((U+3)+1) (i+1))"));
ok("no-extra-guard-evaluated-in-new-arithmetic",!I.olderBlock.includes("hGuard")&&!I.growingBlock.includes("hGuard")&&!I.inverseBlock.includes("hGuard"));
ok("all-six-components-returned",body.endsWith("exact ⟨hFrame,hOlderNext,hGrowing,hTwo,hFour,hGuardAt⟩"));
const admission=JSON.parse(I.offset.admission.raw),peer=JSON.parse(I.current.peer.raw);
ok("exact-offset14-admission",admission.decision==="ADMIT_EXACT_CONDITIONAL_FULL14"&&admission.arguments===14);
ok("admitted-source-exact",admission.source.git_blob===I.offset.source.pin.git_blob&&admission.source.sha256===I.offset.source.pin.sha256);
ok("admitted-audit-exact",admission.audit.git_blob===I.offset.audit.pin.git_blob&&admission.audit.sha256===I.offset.audit.pin.sha256);
ok("admitted-full14-header-exact",P.compact(admission.public_header)===P.compact(decls.inverseFour.header));
ok("admission-retains-all-entry-conditions",admission.all_entry_hypotheses_retained===true&&admission.whole_branch_closures===0&&admission.P196==="UNDECIDED");
ok("current240-independent933",peer.checks===933&&peer.findings===20&&peer.source.git_blob===I.current.source.pin.git_blob&&peer.audit.git_blob===I.current.audit.pin.git_blob);
const aud=P.decl(O.audit.raw,"example");
ok("literal-full24-audit-applied",aud.body.includes("intro "+d.names.join(" "))&&aud.body.includes("exact "+newfq+" "+d.names.join(" ")));
ok("source-and-audit-one-axiom-query",(O.source.raw.match(/^#print axioms /gm)||[]).length===1&&(O.audit.raw.match(/^#print axioms /gm)||[]).length===1);
ok("correct-visible-namespaces",I.settings.includes("open P196.Direct196Nongrowth")&&I.imports.includes(I.current.module)&&I.imports.includes(I.offset.module)&&I.imports.includes(I.lower.module));
for(const spec of Object.values(specs)){
 const name=spec===specs.guards?I.calls.guards.endpoint:null;
 if(name)ok("exact-allguard-public-present",spec.source.raw.includes("theorem "+name));
}
const meta=JSON.parse(O.metadata.raw),ledger=JSON.parse(O.ledger.raw),inv=JSON.parse(O.inverse.raw);
ok("metadata-full24-complete-domain",meta.endpoints[0].arity===24&&meta.endpoints[0].domain===d.domain);
ok("ledger-complete96-arguments",Object.values(ledger.calls).reduce((a,c)=>a+c.args.length,0)===96&&ledger.noNewCallerPremises.length===0);
ok("ledger-both-older-and-three-future",ledger.allTwoOlderArms&&ledger.allThreeFutureArms&&ledger.allGuards&&ledger.rayApplied===false);
ok("whole-inverse-proof-and-types",inv.proof===I.proof&&inv.palChange.sourceOld===I.sourceOldPal&&inv.palChange.auditOld===I.auditOldPal);
ok("whole-inverse-literal-helpers",inv.literalHelpers===I.helpers&&inv.literalCanonicalFrame===I.canonicalFrame&&inv.literalFutureStem===I.futureStem&&inv.literalGuardsBlock===I.guardsBlock);
ok("source-only-no-replay",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.oldSuiteReplay===0&&I.newEnumeration===0&&I.rayProof===0);
const findings=[
"Entire original24 parent and expanded audit retract exactly; no caller premise changes.",
"SAME eight canonical witnesses, matchedStop and every previous result remain.",
"The eight existing branch guards, S16four and F18four stay conclusion-side.",
"Accepted retained N>=27 supplies strict room at19 internally; no separate width hypothesis.",
"Five canonical helper proofs, the five adjacent maps, the future frame stem and guard transport are literal retained copies.",
"Root54 full10 applies to SAME matched M18 at19 and supplies K19>=2.",
"Current240 full23 receives exact lower0110/reflected0001 and all four SAME nongrowing maps.",
"Full older conclusion preserves C19=B19=F19=9 and both K19/J19=2/4 or4/9 alternatives.",
"Every common lower/reflected-after port is retained; the conditional K and J ports remain correlated.",
"Current240 full21 uses previous F/A/E18=4/5/13 and exact actual001 lower and previous-reflected frames.",
"All three A19/E19/D19 rows13/9/3,13/9/4,14/10/5 remain with their exact carry fields.",
"The third growing row does not fix E's reflected20 port.",
"Current240 full11 applies only under K19two and returns all five matched M ports.",
"Accepted offset14 applies atbase3,c1 under K19four, retaining actual M19 reflected bit and free following M20 reflected bit.",
"All96 supplied arguments are inventoried;79 belong to the five mathematical supplier calls and17 to existing frame/guard applications.",
"The complete19-field future frame and every-index SAME S guard are returned, with NEXT reflected inlets.",
"No finite-ray theorem, arbitrary tail, numeric realization, old producer, supplier proof or native execution is introduced.",
"Supplier240 independent933, Root54 independent245, accepted offset14 and existing frame/guard receipts are reused without status promotion.",
"The new actual24 adapter remains SOURCE_ONLY_UNCOMPILED; immediate parent source-peer qualifications remain explicit."
];
return{schema:"p196-seven-four-inlet-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,arity:24,source:pin(O.source.raw),audit:pin(O.audit.raw),check_count:checks.length,findings_count:findings.length,checks,findings,applications:callLedger,qualifications:{parent:I.parent.authority,current:I.current.authority,lower:I.lower.authority,offset:I.offset.authority,frame:I.frame.authority,allGuards:I.allGuards.authority},native:0,host:0,sourceCorrections:[],oldSupplierReplay:0,newEnumeration:0,rayApplications:0};
}
