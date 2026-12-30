function check(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,spine,afterArrows,compact};")(),checks=[];
 const ok=(name,test,details)=>{if(!test)throw Error("FAILED "+name+(details===undefined?"":" "+JSON.stringify(details)));checks.push({name,pass:true,...(details===undefined?{}:{details})});};
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 function vp(name,x){const p=pin(x.raw);ok("whole-pin-"+name,["git_blob","bytes","sha256"].every(k=>p[k]===x.pin[k]));}
 for(const[k,v]of Object.entries(O))vp(k,v);
 for(const[k,v]of Object.entries({parent:I.parent.source,parent_audit:I.parent.audit,frame:I.frame.source,all_guards:I.all_guards.source,Foundation:I.foundation,Double:I.double,following:I.following.source,eight:I.eight.source,canonical_donor:I.canonical_donor.source}))vp(k,v);
 for(const[k,p]of Object.entries(I.points))for(const z of["source","audit","packet","reproduction","ledger"])vp(k+"-"+z,p[z]);
 const S=O.source.raw,T=O.audit.raw,d=P.decl(S,"theorem "+I.endpoint),old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
 ok("original24-domain",d.names.length===24&&d.domain===old.domain&&JSON.stringify(d.names)===JSON.stringify(old.names));
 ok("whole-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===old.header);
 const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
 ok("whole-audit-inverse",T.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
 ok("whole-proof",d.body===I.proof);ok("one-public",(S.match(/^theorem /gm)||[]).length===1);
 const op=P.prop(I.sourceOldPal),np=P.prop(I.sourceNewPal),oa=P.prop(I.auditOldPal),na=P.prop(I.auditNewPal);
 ok("same-Pal-guard",P.compact(op.left.raw)===P.compact(np.left.raw));ok("whole-old-Pal",P.compact(op.right.raw)===P.compact(np.right.left.raw));ok("whole-old-audit-Pal",P.compact(oa.right.raw)===P.compact(na.right.left.raw));
 ok("new-conclusion-only",P.compact(np.right.right.raw)===P.compact(I.extra));
 const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=8"],result=P.afterArrows(P.prop(I.extra),guards);
 ok("new-four-five-exclusions",P.compact(result.left.raw)==="columnSumfU19≠4∧columnSumfU19≠5");
 const exit=P.decl(I.points.exit.source.raw,"theorem "+I.points.exit.endpoint),subst={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",N:"N",i:"19"},instantiated=exit.result.replace(/\b(m|k|j|c|b|f|N|i)\b/g,x=>subst[x]);
 ok("entire227-result-retained",P.compact(result.right.raw)===P.compact(instantiated));
 const branches=[];let q=P.prop(instantiated);while(q.kind==="or"){branches.push(q.left);q=q.right;}branches.push(q);
 ok("all-four-K-exits",branches.length===4&&branches.every((b,i)=>P.compact(b.left.raw)==="(columnSumkK)19="+[2,3,4,9][i]));
 ok("literal-five-private-helper-copy",I.canonical_donor.source.raw.includes(I.helpers)&&S.includes(I.helpers)&&(S.match(/^private theorem /gm)||[]).length===5);
 ok("literal-existing-canonical-frame",I.following.source.raw.includes(I.canonical_frame)&&d.body.includes(I.canonical_frame));
 const oldCall=old.body.match(/have hParent :=\s+([A-Za-z0-9_.]+)/)[1],newCall=I.parent.module.split(".").pop()+"."+I.parent.endpoint,guardLine="  intro hF17 hF9 hF11One hF12Four hF13Five hF14Two hF15Ten hF16\n";
 let prefix=old.body.slice(0,old.body.indexOf("  have hZero :=")).replace(oldCall,newCall).replaceAll("hExisting.","hBeforeZero.");
 prefix=prefix.replace(guardLine,guardLine+"  have hBeforeZero := hExisting.1\n");
 ok("literal225-caller-frame-prefix",d.body.startsWith(prefix));
 ok("same-canonical-witnesses",d.body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
 ok("same-stop",d.body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩"));
 const z=P.afterArrows(op.right.right,guards);
 ok("retained-F19-bound",P.compact(P.project(z,[2,2]).raw)==="columnSumfU19≤9");
 ok("bound-projection-exact",d.body.includes("have hF19Bound : columnSum f U 19≤9 := hZero.2.2"));
 ok("guard18-same-future-S",d.body.includes("hGuards 18 (by omega)")&&d.body.includes("(carry ss 18+carry ss ((U+3)+1-1-18))")&&d.body.includes("(carry vv 18+carry vv ((U+3)+1-1-18))"));
 ok("guard18-no-new-caller",!d.domain.includes("DoubleLowGuard")&&d.body.includes("simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hEight] using hGuard18"));
 ok("eight-residue-three",8%5===3&&I.double.raw.includes("a % 5 = 4")&&!I.double.raw.includes("a % 5 = 3"));
 ok("older-room19-derived",d.body.includes("have hRoom19 : 19<N := by")&&!d.domain.includes("19<N"));
 ok("width20-exact-index",20-1-2===17&&d.body.includes("have hUEq : U=20 := by omega")&&d.body.includes("have hIndex : U-1-2=17 := by omega"));
 ok("width20-conflict-existing-values",13!==10&&d.body.includes("have hF17Ten : columnSum f U 17=10")&&d.body.includes("have hF2 : columnSum f U 2=13"));

 const following=P.afterArrows(P.project(op.right,I.paths.following),guards),norm=x=>P.compact(x).replaceAll("(17+1)","18").replaceAll("(17+2)","19");
 const phase=P.project(following,[2,2,2,2,2,2,1]),lowList=P.project(following,[2,2,2,2,2,2,2,1]),backList=P.project(following,[2,2,2,2,2,2,2,2]);
 ok("both-M18-phases",phase.kind==="or");
 for(const[n,arm]of[[3,phase.left],[12,phase.right]]){const f=P.spine(arm);ok("M18-value-"+n,norm(f[0].raw)==="(columnSummN)18="+n);ok("M18-back-"+n,norm(f[1].raw)==="backCarry(columnSummN)N18="+(n===3?0:1));ok("M19-low-"+n,norm(f[2].raw)==="carry(columnSummN)19="+(n===3?0:1));}
 ok("low19-list1100",norm(lowList.raw)==="[carry(columnSumkK)19,carry(columnSumjJ)19,carry(columnSumcC)19,carry(columnSumbB)19]=[1,1,0,0]");
 ok("back19-list0011",norm(backList.raw)==="[backCarry(columnSumkK)(N+1)19,backCarry(columnSumjJ)(N+1)19,backCarry(columnSumcC)(N+1)19,backCarry(columnSumbB)(N+1)19]=[0,0,1,1]");
 for(const[value,bit]of[[3,0],[12,1]])ok("both-M-phase-linear-identities-"+value,value===3+9*bit);
 ok("phase-proof-both-arms",d.body.includes("rcases hM18Cases with hThree | hTwelve")&&d.body.includes("hMPhase.1 hMPhase.2"));
 for(const[n,field,want]of[["K","k K",1],["J","j J",1],["C","c C",0],["B","b B",0]])ok("actual-low-list-projection-"+n,d.body.includes("have h"+n+"L19 : carry (columnSum "+field+") 19="+want));
 for(const[n,field,want]of[["K","k K",0],["J","j J",0],["C","c C",1],["B","b B",1]])ok("actual-back-list-projection-"+n,d.body.includes("have h"+n+"B19 : backCarry (columnSum "+field+") (N+1) 19="+want));
 function args(s){let out=[],token="",depth=0;for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(token){out.push(token);token="";}}else token+=c;}if(token)out.push(token);if(depth)throw Error("arguments unbalanced");return out;}
 const small=P.decl(I.points.small.source.raw,"theorem "+I.points.small.endpoint),sm="ThreeGrowingTenNineSmallExits."+I.points.small.endpoint,em="MatchedThreePhaseGuardedExit."+I.points.exit.endpoint;
 const sa=d.body.indexOf(sm)+sm.length,se=d.body.indexOf("\n  have hZero :=",sa),ea=d.body.indexOf(em)+em.length;
 const gotSmall=args(d.body.slice(sa,se)),gotExit=args(d.body.slice(ea));
 const expectedSmall=["ff","aa","ee","dd","uu","rr","qq","ss","U","17","hAdmF","hAA","hEA","hDA","hUA","hRA","hQA","⟨by decide,by omega⟩","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","⟨rfl,rfl⟩","⟨rfl,rfl⟩","⟨rfl,rfl⟩","⟨rfl,rfl,rfl⟩","⟨rfl,rfl,rfl⟩","⟨rfl,rfl⟩","⟨rfl,rfl⟩","⟨hF17Ten,hA17E17D17.1,hA17E17D17.2.1,hA17E17D17.2.2⟩","⟨hAL17,hDL17,hUL17,hRL17⟩","hAB17","hQ16","hF18","⟨hSNotThree,hSNotEight⟩"];
 const expectedExit=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","19","hmA","hkA","hjA","hcA","hbA","⟨by decide,hRoom19⟩","hMGrow","hKNG","hJNG","hCNG","hBNG","(hMK 19 (by omega))","(hKJ 19 (by omega))","(hJC 19 (by omega))","(hCB 19 (by omega))","(hBF 19 (by omega))","hMPhase.1","hMPhase.2","⟨hKL19,hJL19,hCL19,hBL19⟩","⟨hKB19,hJB19,hCB19,hBB19⟩","hF19Bound","hExclusions"];
 const applications=[];
 for(const[label,decl,got,wanted]of[["small38",small,gotSmall,expectedSmall],["exit30",exit,gotExit,expectedExit]]){ok(label+"-arity",decl.names.length===wanted.length&&got.length===wanted.length);const bindings=[];for(let i=0;i<wanted.length;i++){ok(label+"-"+decl.names[i],P.compact(got[i])===P.compact(wanted[i]));bindings.push({name:decl.names[i],actual:got[i]});}applications.push({label,arguments:bindings});}
 ok("small38-public-result",P.compact(small.result)==="f(i+2)≠4∧f(i+2)≠5");
 ok("small38-room-F-width",P.compact(small.domain).includes("(hRoom:0<i∧i+2<N)"));
 ok("exit30-room-M-width",P.compact(exit.domain).includes("(hRoom:0<i∧i<N)"));
 for(const[k,p]of Object.entries(I.points)){const de=P.decl(p.source.raw,"theorem "+p.endpoint);ok(k+"-literal-applied-audit",p.audit.raw.includes(p.module+"."+p.endpoint+" "+de.names.join(" ")));}
 ok("fully-applied-original24-audit",T.includes("exact "+newfq+" "+d.names.join(" ")));
 ok("source-and-audit-axioms",S.includes("#print axioms "+I.endpoint)&&T.includes("#print axioms "+newfq));
 ok("no-new-canonical-selection",!d.body.includes("canonical_exists"));ok("no-added-selected-frame",!I.extra.includes("FullProfiledRun"));
 ok("no-unsupported-tactic-placeholder-native",!/(?:\bsorry\b|\badmit\b|native_decide|^axiom |by_contra|set_option linter|set_option warningAsError false)/m.test(S+T));

 const findings=[
 "The original24 domain and wholeca3c parent retract literally from both current source and expanded audit.",
 "The canonical eight-row witnesses, every previous branch conclusion and SAME matchedStop remain unchanged.",
 "The common225 actual-caller proof is copied literally after the one additional parent projection; no earlier mathematical suite is replayed.",
 "The same actual S17 andS18 guards supply the two226 exclusions without adding guard or width callers.",
 "Every38 argument of226 is mapped at i17 and the SAME Fwidth U, including all exact coordinates through19.",
 "Room19<U is inherited from the internally derived18<olderN and U=N+1.",
 "The stronger227 room19<olderN follows internally: N19 implies U20 and symmetry F2=F17 contradicts13=10.",
 "The five canonical bridge helpers and the complete actual adjacency/clock block are literal copies of retained earlier source.",
 "The entire224 result supplies bothM18=3/12 phases, their exact lower/reflected correlation and the original low19=1100/back19=0011 frame.",
 "Every30 argument of227 is supplied at i19 with the olderM widthN, distinct from226's FwidthU.",
 "The complete227 result is retained, including all K19=2/3/4/9 alternatives and every after-carry correlation; no perpetual-nine inference is made.",
 "The source preserves all free later reflected bits and both originalM phases; it asserts no finite realization or actual branch occurrence.",
 "226 and227 remain author-only at input freeze; later224/225 source review and actualEightTen review are separately recorded, without transitive or native promotion.",
 "All code and complete input parts were remotely saved before two builds and two author checks. No native, old census or old producer run is claimed."
 ];
 return{schema:"p196-following-exits-actual24-author-report-v1",status:"AUTHOR_PASS_SOURCE_ONLY_UNCOMPILED",checks_count:checks.length,findings_count:findings.length,source:O.source.pin,audit:O.audit.pin,checks,findings,applications,authority:{parent:I.parent.authority,small:I.points.small.authority,exit:I.points.exit.authority,update:A.authority_update},native:0};
}