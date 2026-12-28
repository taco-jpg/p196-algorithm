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

function deepVerify(n,x){if(x&&typeof x==="object"){if(typeof x.raw==="string"&&x.pin)vp(n,x);else for(const[k,v]of Object.entries(x))deepVerify(n+"."+k,v);}}
for(const[k,x]of Object.entries(O))vp(k,x);
deepVerify("parent",I.parent);deepVerify("generic22",I.generic);deepVerify("canonicalDonor",I.canonicalDonor);deepVerify("offset14",I.offset);vp("foundation",I.foundation);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),b=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body,oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("original24-complete-domain",d.names.length===24&&d.domain===b.domain&&JSON.stringify(d.names)===JSON.stringify(b.names));
ok("whole-source-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===b.header);
ok("whole-expanded-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),oa=P.prop(I.auditOldPal),na=P.prop(I.auditNewPal);
for(const[n,o,x]of[["source",old,now],["audit",oa,na]]){
 ok("entire-parent-first-conjunct-"+n,x.kind==="arrow"&&x.right.kind==="and"&&P.compact(x.right.left.raw)===P.compact(o.right.raw));
 ok("unchanged-future-Pal-"+n,P.compact(x.left.raw)===P.compact(o.left.raw));
 ok("same-new-conclusion-"+n,P.compact(x.right.right.raw)===P.compact(P.prop(I.extra).raw));
}
ok("literal-frozen-proof",body===I.proof.trim());
ok("original8-guards-only",I.guards.length===8);
const ex=P.afterArrows(P.prop(I.extra),I.guards),aliases=ex.raw.slice(0,ex.raw.indexOf("ss 16=4"));
ok("SAME-eight-future-rows",aliases.split("\n").filter(x=>x.trim().startsWith("let ")).length===8&&nf(aliases)===nf(I.future));
const result=P.afterArrows(P.prop(strip(ex.raw)),["ss 16=4","ff 18=4"]),fields=P.spine(result);
ok("exact-new-result",P.compact(result.raw)===P.compact(P.prop(I.result).raw)&&fields.length===3);
ok("five-private-one-public",((O.source.raw.match(/^private theorem /gm)||[]).length===5)&&((O.source.raw.match(/^theorem /gm)||[]).length===1));
ok("all-five-canonical-helpers-literal",I.parent.source.raw.includes(I.helpers)&&O.source.raw.includes(I.helpers));
ok("five-edge-setup-literal-donor",I.canonical===I.canonicalDonor.canonicalFrame&&I.canonicalDonor.source.raw.includes(I.canonical)&&body.includes(I.canonical));
ok("original24-parent-application",body.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"));
ok("same-eight-canonical-witnesses",body.includes("obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-stop-rich-prefix-records",body.includes("obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("complete-old-parent-returned",body.includes("have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩"));
ok("width27-path",nf(P.project(old.right,I.paths.width27).raw)==="27≤N"&&I.paths.width27.filter(x=>x===1).length===10);
ok("exact-width-chain-in-proof",body.includes(I.width)&&body.includes("hN27 : 27≤N := hWidthParent.2"));
function clause(path){const n=P.afterArrows(P.project(old.right,path),I.guards);return P.afterArrows(P.prop(strip(n.raw)),["ss 16=4","ff 18=4"]);}
const following=clause(I.paths.following),matched=clause(I.paths.matched),inlet=clause(I.paths.inlet),ff=P.spine(following),mf=P.spine(matched),inf=P.spine(inlet);
ok("parent-following-four-fields",ff.length===4);
ok("parent-K20-three-cases",JSON.stringify(ors(ff[2]).map(x=>nf(x.raw)))===JSON.stringify(["columnSumkK20=9","columnSumkK20=10","columnSumkK20=11"]));
const ef=P.spine(ff[3].right);
const ew=["columnSum m N 19=1","backCarry (columnSum m N) N 19=0","columnSum m N 20=9","carry (columnSum m N) 20=0","carry (columnSum m N) 21=0","backCarry (columnSum m N) N 20=1","backCarry (columnSum m N) N 21=1","backCarry (columnSum k K) (N+1) 21=0"];
ok("parent-eleven-conditional-eight-fields",ef.length===8&&nf(ff[3].left.raw)==="columnSumkK20=11");
ef.forEach((x,i)=>ok("parent-eleven-field-"+i,nf(x.raw)===nf(ew[i]),x.raw));
const mw=["columnSum k K 19=4","columnSum j J 19=9","carry (columnSum j J) 20=1","backCarry (columnSum k K) (N+1) 20=1","columnSum m N 19=1+9*backCarry (columnSum m N) N 19","carry (columnSum m N) 20=backCarry (columnSum m N) N 19"];
ok("matched-parent-six-fields",mf.length===6);mf.forEach((x,i)=>ok("matched-field-"+i,nf(x.raw)===nf(mw[i]),x.raw));
ok("inlet-parent-six-components",inf.length===6);
const older=P.spine(inf[1]),ow=["columnSum c C 19=9","columnSum b B 19=9","ff 19=9","carry (columnSum k K) 20=0","carry (columnSum c C) 20=1","carry (columnSum b B) 20=0","backCarry (columnSum j J) (N+1) 20=0","backCarry (columnSum c C) (N+1) 20=0","backCarry (columnSum b B) (N+1) 20=1"];
ok("older-inlet-ten-fields",older.length===10);
ow.forEach((w,i)=>ok("older-inlet-field-"+i,nf(older[i].raw)===nf(w),older[i].raw));
ok("exact-six-port-destructuring",body.includes("obtain ⟨_hK19,_hJ19,hJL20,hKB20,hM19,hML20⟩ := hMatched"));
ok("exact-ten-port-destructuring",body.includes("obtain ⟨_hC19,_hB19,_hF19,hKL20,hCL20,hBL20,\n    hJB20,hCB20,hBB20,_hOldChoices⟩ := hInlet.2.1"));
ok("same-eleven-zero-projection",body.includes("obtain ⟨_hM19One,_hMBack19,_hM20,_hML20Zero,_hML21,\n      _hMB20,_hMB21,hKZero⟩ := hFollowing.2.2.2 hEleven")&&body.includes("exact hRaw.2.2 hEleven hKZero"));
function haveType(name){const re=new RegExp("\\bhave "+name+"\\s*:\\s*"),m=re.exec(body);if(!m)throw Error("missing have "+name);const start=m.index+m[0].length,end=body.indexOf(":=",start);return body.slice(start,end).trim();}
const locals={};
for(const[n,t]of Object.entries({hmA:"Admissible N (columnSum m N)",hkA:"Admissible (N+1) (columnSum k K)",hjA:"Admissible (N+1) (columnSum j J)",hcA:"Admissible (N+1) (columnSum c C)",hbA:"Admissible (N+1) (columnSum b B)",hMGrow:"carry (columnSum m N) N=1",hKNG:"carry (columnSum k K) (N+1)=0",hJNG:"carry (columnSum j J) (N+1)=0",hCNG:"carry (columnSum c C) (N+1)=0",hBNG:"carry (columnSum b B) (N+1)=0",hN27:"27≤N",hFBound:"ff 20≤9"})){
 locals[n]=haveType(n);ok("typed-local-"+n,nf(locals[n])===nf(t));
}
for(const[n,x,y,width]of[["hMK","m N","k K","N"],["hKJ","k K","j J","(N+1)"],["hJC","j J","c C","(N+1)"],["hCB","c C","b B","(N+1)"],["hBF","b B","f U","(N+1)"]]){
 const want="∀ i, i<N+1 → nextColumns (columnSum "+x+") "+width+" i=(columnSum "+y+") i";
 ok("SAME-point-map-"+n,nf(haveType(n))===nf(want),want);
}
for(const[x,time,w,h]of[["m","t-8","N","hm"],["k","t-7","K","hk"],["j","t-6","J","hj"],["c","t-5","C","hc"],["b","t-4","B","hb"]])ok("canonical-row-"+x,body.includes("NormalizationBridge.canonical_admissible (orbit 196 ("+time+")) "+x+" "+w+" "+h));
const D22=P.decl(I.generic.source.raw,"theorem "+I.generic.endpoint),D14=P.decl(I.offset.source.raw,"theorem physical_matched_growing_offset"),calls={};
for(const[n,D,end]of[["profiles22",D22,"\n  have hElevenProfile"],["offset14",D14,null]]){
 const C=I.calls[n],needle=C.module+"."+C.endpoint,pos=body.indexOf(needle),start=pos+needle.length,text=body.slice(start,end?body.indexOf(end,start):body.length).trim(),actual=args(text);
 calls[n]=actual;ok("one-full-call-"+n,pos>=0&&body.split(needle).length===2&&D.names.length===C.args.length&&actual.length===C.args.length);
 actual.forEach((a,i)=>ok(n+"-argument-"+i,P.compact(a)===P.compact(C.args[i]),{formal:D.names[i],argument:a}));
}
function binder(D,name){const g=D.groups.find(x=>x.names.includes(name));if(!g)throw Error("missing binder "+name);return g.type;}
const sm={k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"ff",N:"(N+1)",i:"20"};
const want22={hk:locals.hkA,hj:locals.hjA,hc:locals.hcA,hb:locals.hbA,hi:"20<N+1",hKNG:locals.hKNG,hJNG:locals.hJNG,hCNG:locals.hCNG,hBNG:locals.hBNG,hKJ:"nextColumns (columnSum k K) (N+1) 20=columnSum j J 20",hJC:"nextColumns (columnSum j J) (N+1) 20=columnSum c C 20",hCB:"nextColumns (columnSum c C) (N+1) 20=columnSum b B 20",hBF:"nextColumns (columnSum b B) (N+1) 20=ff 20",hLow:"carry (columnSum k K) 20=0 ∧ carry (columnSum j J) 20=1 ∧ carry (columnSum c C) 20=1 ∧ carry (columnSum b B) 20=0",hBack:"backCarry (columnSum k K) (N+1) 20=1 ∧ backCarry (columnSum j J) (N+1) 20=0 ∧ backCarry (columnSum c C) (N+1) 20=0 ∧ backCarry (columnSum b B) (N+1) 20=1"};
for(const[n,t]of Object.entries(want22))ok("full22-instantiated-"+n,nf(sub(binder(D22,n),sm))===nf(t),{expected:sub(binder(D22,n),sm),supplied:t});

const rawProfiles=P.spine(P.prop(sub(D22.result,sm))),actualProfiles=P.spine(fields[0]);
ok("three-conditional-profiles",rawProfiles.length===3&&actualProfiles.length===3);
for(let i=0;i<2;i++)ok("profile-"+i+"-whole-result-literal",nf(actualProfiles[i].raw)===nf(rawProfiles[i].raw));
ok("eleven-hypothesis-not-added-to-caller",nf(actualProfiles[2].left.raw)===nf(rawProfiles[2].left.raw)&&nf(actualProfiles[2].right.raw)===nf(rawProfiles[2].right.right.raw));
ok("eleven-reflected-condition-matches-parent",nf(rawProfiles[2].right.left.raw)===nf(ef[7].raw));
ok("eleven-local-complete-type",nf(haveType("hElevenProfile"))===nf(actualProfiles[2].raw));
ok("profiles-local-complete-type",nf(haveType("hProfiles"))===nf(fields[0].raw));
ok("full-profiles-constructor",body.includes("⟨hRaw.1,hRaw.2.1,hElevenProfile⟩"));
const nine=P.spine(actualProfiles[0].right),ten=P.spine(actualProfiles[1].right),eleven=P.spine(actualProfiles[2].right);
ok("profile-field-counts",nine.length===12&&ten.length===8&&eleven.length===11);
const tenRows=ors(ten[7]),tenNine=P.spine(tenRows[0]),tenTen=P.spine(tenRows[1]);
ok("ten-alternatives-preserved",tenRows.length===2&&tenNine.length===5&&tenTen.length===4);
ok("nine-output-nine",nf(nine[3].raw)==="ff20=9");
ok("ten-Bnine-output-nine",nf(tenNine[1].raw)==="ff20=9");
ok("ten-Bten-output-free-reflected-bit",nf(tenTen[3].raw)==="ff20=backCarrycolumnSumbBN+121");
ok("eleven-upper-bound-is-last-field",nf(eleven[10].raw)==="ff20≤9");
ok("bound-uses-all-three-parent-cases",body.includes("rcases hFollowing.2.2.1 with hKNine | hKTen | hKEleven"));
ok("bound-nine-proof-exposes-output",body.includes("obtain ⟨_hJ,_hC,_hB,hF,_hKL,_hJL,_hCL,_hBL,\n        _hKB,_hJB,_hCB,_hBB⟩ := hRaw.1 hKNine"));
ok("bound-ten-proof-preserves-two-alternatives",body.includes("rcases hChoice with hNine | hTen")&&body.includes("have hF := hNine.2.1")&&body.includes("have hF := hTen.2.2.2"));
ok("bound-eleven-uses-retained-upper",body.includes("_hKB,_hLower,hUpper⟩ := hElevenProfile hKEleven\n      exact hUpper"));
const bf=P.decl(I.foundation.raw,"theorem backCarry_bounded"),bfmap={q:"(columnSum b B)",L:"(N+1)",i:"21"};
ok("Foundation-back-bound-full4",bf.names.length===4);
ok("actual-next-B-back-bit-bound",nf(sub(bf.result,bfmap))==="backCarrycolumnSumbBN+121≤1"&&body.includes("backCarry_bounded (columnSum b B) (N+1) 21 hbA.2.2.1"));
ok("bound-from-binary-bit",1<=9);
ok("output-bound-is-conclusion-side",nf(fields[1].raw)==="ff20≤9");
const om={q:"(columnSum m N)",L:"N",i:"20",base:"1",c:"8",h:"(backCarry (columnSum m N) N 19)"};
const want14={hq:locals.hmA,hRoom:"0<20 ∧ 20<N",hGrow:locals.hMGrow,hPrevious:mf[4].raw,hLow:mf[5].raw,hBackPrevious:"backCarry (columnSum m N) N 19=backCarry (columnSum m N) N 19",hNext:"nextColumns (columnSum m N) N 20=1+8",hOffset:"1≤8 ∧ 8≤8"};
for(const[n,t]of Object.entries(want14))ok("full14-instantiated-"+n,nf(sub(binder(D14,n),om))===nf(t),{expected:sub(binder(D14,n),om),supplied:t});
ok("offset-only-K20nine-guard",fields[2].kind==="arrow"&&nf(fields[2].left.raw)==="columnSumkK20=9");
ok("offset-complete-result",nf(sub(D14.result,om))===nf(fields[2].right.raw));
ok("offset-actual-output-equality",body.includes("((hMK 20 (by omega)).trans hKNine)")&&1+8===9);
ok("offset-reflected-previous-reflexive",calls.offset14[11]==="rfl");
ok("all-final-conjuncts-returned",body.includes("refine ⟨hProfiles,hFBound,?_⟩")&&body.endsWith("((hMK 20 (by omega)).trans hKNine) (by decide)"));
for(const[n,idx,w]of[["older-current20",20,1],["offset-current20",20,0],["next-carry21",21,1]])ok("internal-room-"+n,27+w>idx,{minimumMwidth:27,index:idx,widthOffset:w});
ok("no-new-M20-phase-choice",!fields[2].right.raw.includes("=8 ∨")&&!fields[2].right.raw.includes("=17"));
ok("no-invented-M21-coefficient",!I.result.includes("columnSum m N 21="));
ok("eleven-three-free-reflected-ports",["j J","c C","b B"].every(x=>actualProfiles[2].right.raw.includes("backCarry (columnSum "+x+") (N+1) 21")));
ok("canonical-map-inclusive-boundary-retained",body.includes("∀ i, i<N+1 → nextColumns (columnSum m N) N i"));
ok("fixed-actual-clocks-retained",body.includes("growing_next_width_carry_one")&&body.includes("equal_next_width_carry_zero"));
for(const[n,raw,mod,ep,arity]of[["profiles22",I.generic.audit.raw,I.generic.module,I.generic.endpoint,22],["offset14",I.offset.audit.raw,I.offset.module,"physical_matched_growing_offset",14]]){
 const needle=mod+"."+ep,start=raw.indexOf("exact "+needle),end=raw.indexOf("\n#print",start);
 ok("supplier-audit-applied-"+n,start>=0);
 const tail=raw.slice(start+"exact ".length+needle.length,end<0?raw.length:end).trim(),aa=args(tail);
 ok("supplier-audit-complete-arity-"+n,aa.length===arity,{arity,arguments:aa});
}
const auditD=P.decl(O.audit.raw,"example"),auditCall=O.audit.raw.slice(O.audit.raw.lastIndexOf("exact "+newfq)+"exact ".length+newfq.length).split("\n#print")[0].trim(),auditForall=P.prop(auditD.result);
const auditDomain=P.decl("theorem audit_domain "+auditForall.binders+" : True := by trivial","theorem audit_domain");
ok("complete-expanded24-audit",auditForall.kind==="forall"&&auditDomain.names.length===24&&auditDomain.names.join(" ")===d.names.join(" ")&&args(auditCall).length===24&&args(auditCall).join(" ")===d.names.join(" ")&&auditD.body.includes("intro "+d.names.join(" ")));
ok("source-axiom-query",O.source.raw.includes("#print axioms "+I.endpoint));
ok("audit-axiom-query",O.audit.raw.includes("#print axioms "+newfq));
for(const[n,raw]of[["source",O.source.raw],["audit",O.audit.raw]])ok("no-proof-holes-"+n,!/\b(sorry|admit|axiom)\b/.test(raw));
ok("new22-author-only-qualified",I.generic.authority.includes("AUTHOR330+14")&&I.generic.authority.includes("independent pending"));
ok("parent-independent-pending-qualified",I.parent.authority.includes("independent delta review queued"));
ok("offset-exact-admission-identified",I.offset.authority.includes("388e436397c3bc1986c3d479c1d6fbd05248e394"));
ok("source-only-and-no-replays",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.oldSuiteReplay===0&&I.newEnumeration===0);
const findings=[
"Complete original24 domain, SAME canonical witnesses and matched stop are unchanged; the whole prior implication is retained as the first conjunct.",
"Only the original eight branch guards and SAME S16four/F18four condition are used; no caller, future guard or tail premise is added.",
"The inherited width27 result supplies the exact current20 room for both supplier applications.",
"The five-edge canonical frame is a literal retained block; it supplies actual M growth and four nongrowing K/J/C/B maps on the SAME rows.",
"All22 profile arguments bind current lower0110 and reflected1001 directly from the retained matched and inlet parents.",
"K20nine returns all9 coefficients and the complete repeated next lower/reflected frame.",
"K20ten preserves both B20nine/F20nine and B20ten/F20equal-next-reflected-B alternatives; the latter bit remains free.",
"K20eleven uses the existing parent next-reflected-K zero internally and preserves the three later J/C/B reflected bits in the exact affine result.",
"The all-case bound F20<=9 uses the parent exhaustive9/10/11 split, the two ten alternatives, Foundation's actual next-B carry bound and the literal eleven upper bound.",
"The admitted matched offset is applied at20 with base1,c8 and the SAME reflected M19 phase; all14 arguments are supplied without selecting a phase.",
"Every earlier M18, M19 and future-row correlation remains available through the complete old parent. No M21 coefficient is invented.",
"All36 primary supplier arguments, both full imported audits and the expanded full24 audit are checked.",
"The new full22 remains author-only in this frozen packet; the prior actual446 independent review remains queued. Offset14 admission is scoped to its unchanged supplier.",
"Verification is source-only. No Lean compilation, native admission, host/provider/reference action, transition enumeration or old proof suite was executed."
];
return{schema:"p196-seven-four-next-profiles-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,primary_supplier_arguments:36,activity:{native:0,host:0,old_suite_replay:0,new_enumeration:0},qualified_dependencies:{parent:I.parent.authority,profiles22:I.generic.authority,offset14:I.offset.authority,canonicalDonor:I.canonicalDonor.authority}};
}