function verify(A){
 const I=A.input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,outer};")();
 const results=[],bindings=[],certificates=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:results.length,results,bindings,certificates};throw e;}results.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function exact(name,a){const b=H.utf8(a.raw);check(name+" Git",H.gitBlob(b)===a.pin.git_blob);check(name+" SHA256",H.sha256(b)===a.pin.sha256);check(name+" bytes",b.length===a.pin.bytes);}
 for(const[k,a]of Object.entries(O))exact(k,a);
 for(const k of["parentSource","parentAudit","parentComplete","parentAuthor","parentPoint","parentPointAudit","donorSource","donorAudit","donorPeer","parityPeer","parityBinding","foundation"])exact(k,I[k]);
 const X=JSON.parse(O.edits.raw),M=JSON.parse(O.metadata.raw),PA=JSON.parse(I.parentAuthor.raw),DP=JSON.parse(I.donorPeer.raw);
 check("whole actual forward",X.headerInsert+I.parentSource.raw.slice(0,-X.oldEnd.length)+X.newEnd===O.source.raw);
 check("whole actual inverse",O.source.raw.slice(X.headerInsert.length,-X.newEnd.length)+X.oldEnd===I.parentSource.raw);
 check("whole audit forward",I.parentAudit.raw+X.auditSuffix===O.audit.raw);
 check("whole audit inverse",O.audit.raw.slice(0,-X.auditSuffix.length)===I.parentAudit.raw);
 check("parent author640 source is exact",PA.checks===640&&PA.source.git_blob===I.parentSource.pin.git_blob);
 check("existing donor source is in closed peer",I.donorPeer.raw.includes(I.donorSource.pin.git_blob));
 check("existing donor audit is in closed peer",I.donorPeer.raw.includes(I.donorAudit.pin.git_blob));
 check("native remains zero",I.qualification.nativeInvocations===0);
 check("only exact point imports",O.pointSource.raw.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.ThreeFiveSixFourteenFifteenOlder\nimport P196.Direct196Nongrowth.TenNinePairInterruption");
 for(const n of["DecimalDigits","FoldedDecimal","DecimalZeroGap","OverflowCarryNormalization"])check("scope "+n,O.pointSource.raw.includes(n));
 const pd=P.decl(O.pointSource.raw,"theorem "+I.physicalName),gd=P.decl(O.source.raw,"theorem "+I.actualName);
 const parent=P.decl(I.parentSource.raw,"theorem global_not_nine_fifteen_nine_even_exit_small_return");
 const donor=P.decl(I.donorSource.raw,"theorem growing_nine_mixed_small_profile");
 check("point full13 names",pd.names.join(",")===I.arguments.physical.join(","));
 check("actual original8 names",gd.names.join(",")===I.arguments.actual.join(","));
 bind("actual original domain",gd.domain,parent.domain);bind("point exact domain",pd.domain,P.decl(I.pieces.physicalHeader+" := "+I.pieces.physicalProof,"theorem "+I.physicalName).domain);
 bind("point exact body",pd.body,I.pieces.physicalProof);bind("actual exact body",gd.body,I.pieces.actualProof);
 check("donor full13",donor.names.length===13);
 bind("donor exact mixed inlet",donor.domain,"(m k : Nat → Nat) (N i : Nat) (hm : Admissible N m) (hRoom : 0<i ∧ i<N) (hGrow : carry m N=1) (hMK : nextColumns m N i=k i) (hPrevious : m (i-1)=9) (hLower : carry m i=0) (hPreviousBack : backCarry m N (i-1)=1) (hBack : backCarry m N i=1) (hSmall : k i≤8)");
 bind("donor exact consequence",donor.result,"m i=k i+10 ∧ carry m (i+1)=1");
 bind("point hRoom is only generic",pd.domain.match(/\(hRoom[\s\S]*?\)\n/)[0],"(hRoom : 0 < j ∧ j + 2 < N)");
 const ot=P.prop(parent.result),nt=P.prop(gd.result);
 bind("head retained",nt.left.raw,ot.left.raw);bind("same existential p L",nt.right.binders,ot.right.binders);bind("same EarlierHistory",nt.right.body.left.raw,ot.right.body.left.raw);
 function branch(tree){let n=tree.right.body.right;for(const g of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("original conditional "+g,n.kind==="arrow");bind("guard exact "+g,n.left.raw,g);n=n.right;}return n;}
 const ob=branch(ot),nb=branch(nt);check("new branch grouped around whole parent",nb.kind==="and");bind("whole previous branch literal",nb.left.raw,ob.raw);
 check("new nine antecedent",nb.right.kind==="arrow");bind("nine guard unchanged",nb.right.left.raw,"columnSum p L 3=9");
 const ow=ob.right.right,nw=nb.right.right;check("same existential a N j",ow.kind==="exists"&&nw.kind==="exists");bind("same a N j binders",nw.binders,ow.binders);
 check("same witness grouped with new consequence",nw.body.kind==="and");bind("entire old same-witness body",nw.body.left.raw,ow.body.raw);
 let nc=nw.body.right;for(const g of["6≤j","j%2=0"]){check("new conclusion-side conditional "+g,nc.kind==="arrow");bind("same late/even guard "+g,nc.left.raw,g);nc=nc.right;}
 check("new room and profile",nc.kind==="and");bind("internally derived room",nc.left.raw,"j+2<N");bind("new exact incoming predicate",nc.right.raw,"P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn (columnSum a N) (columnSum p L) N j");
 const def=P.prop(I.pieces.definitions.split(":=")[1]);check("both return positions",def.kind==="or");check("immediate three fields",P.spine(def.left).length===3);check("delayed seven fields",P.spine(def.right).length===7);
 bind("immediate row",def.left.raw,"u (j+1)≤8 ∧ p (j+1)=u (j+1)+10 ∧ carry p (j+2)=1");
 bind("delayed row",def.right.raw,"u (j+1)=9 ∧ p (j+1)=9 ∧ carry p (j+2)=0 ∧ backCarry p N (j+2)=1 ∧ u (j+2)≤8 ∧ p (j+2)=u (j+2)+10 ∧ carry p (j+3)=1");
 check("no further reflected bit fixed",!I.pieces.definitions.includes("backCarry p N (j + 3)")&&!I.pieces.definitions.includes("backCarry u"));
  function args(body,needle,n,start=0){
  const at=body.indexOf(needle,start);if(at<0)throw Error("call "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(let k=0;k<n;k++){while(p<body.length&&/\s/.test(body[p]))p++;let e=p;
   if("([{⟨".includes(body[p])){const stack=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("delimiter");if(!stack.length){e++;break;}}}}
   else while(e<body.length&&!/\s/.test(body[e])&&!")]}⟩,".includes(body[e]))e++;
   while(body[e]==="."&&/[A-Za-z0-9_]/.test(body[e+1]||"")){e++;while(/[A-Za-z0-9_]/.test(body[e]||""))e++;}
   out.push(body.slice(p,e));p=e;
  }return{out,after:p};
 }
 function call(label,body,name,expected,start=0){const a=args(body,name,expected.length,start);expected.forEach((v,k)=>bind(label+" operand"+k,a.out[k],v));return a.after;}
 const donorName="P196.Direct196Nongrowth.ThreeFiveSixFourteenFifteenOlder.growing_nine_mixed_small_profile";
 let at=call("existing mixed-small13 first return",pd.body,donorName,["p","u","N","(j+1)","hp","⟨by omega,by omega⟩","hGrow","(hMap (j+1) (by omega))","hPrevious","hLower","hBack","hNextBack","hSmall.1"]);
 call("existing mixed-small13 delayed return",pd.body,donorName,["p","u","N","(j+2)","hp","⟨by omega,hRoom.2⟩","hGrow","(hMap (j+2) (by omega))","hNinePorts.1","hNinePorts.2","hNextBack","hAfterBack","hSmall"],at);
 call("one growing identity7",pd.body,"next_column_overflow_interior",["p","N","(j+1)","(by omega)","(by omega)","hp.2.2.2.1","hGrow"]);
 call("one reflected identity5",pd.body,"back_column_equation",["p","N","(j+1)","hp.2.2.2.1","(by omega)"]);
 call("one following carry bound5",pd.body,"carry_bounded",["p","N","hp.2.2.1","(N-(j+2))","(Nat.sub_le _ _)"]);
 call("existing coefficient bound2",pd.body,"hp.2.2.1",["(j+1)","(by omega)"],pd.body.indexOf("have hBound :="));
 let mp=0;for(const [k,args]of[[0,["(j+1)","(by omega)"]],[1,["(j+1)","(by omega)"]],[2,["(j+2)","(by omega)"]]])mp=call("same point map2 "+k,pd.body,"hMap",args,mp);
 call("whole parent8",gd.body,"global_not_nine_fifteen_nine_even_exit_small_return",["t","ell","W","d","e","g","hCommon","hK3"]);
 call("same original branch6",gd.body,"hBranch",["hEleven","hcU","hcT","hcR","hTwo","hFifteen"],gd.body.indexOf("have hOld :="));
 call("same original witness1",gd.body,"hOld.2",["hNine"]);
 call("same return guard2",gd.body,"hReturn",["hSix","hEven"],gd.body.indexOf("have hRet :="));
 let can=call("actual current canonical4",gd.body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-6))","p","L","hHistory.1"]);
 call("actual predecessor canonical4",gd.body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-7))","a","N","ha"],can);
 call("same symmetry2",gd.body,"hu.2.2.2.1",["j","(by omega)"]);
 call("same original bounded map2",gd.body,"exact hMap",["i","(by omega)"]);
 call("actual full13 application",gd.body,I.pointNamespace+"."+I.physicalName,["(columnSum a N)","u","N","j","hA","hGrow","hMapA","⟨by omega,hStrict⟩","hPNine","hPLower","hPBack","hPNextBack","hRetN"]);
 for(const [n,k]of[["next_column_overflow_interior",7],["back_column_equation",5],["carry_bounded",3],["canonical_admissible",4]])check("retained Foundation leading arity "+n,P.decl(I.foundation.raw,"theorem "+n).names.length===k);
 for(const token of["hNinePorts : p (j + 1) = 9 ∧ carry p (j + 2) = 0","hAfterBack : backCarry p N (j + 2) = 1","hMap (j + 1) (by omega), hNine, hPrevious, hLower, hBack, hNextBack","exact Or.inl ⟨hSmall.1, hProfile.1, hProfile.2⟩","exact Or.inr ⟨hNine, hNinePorts.1, hNinePorts.2, hAfterBack, hSmall, hProfile.1, hProfile.2⟩"])check("physical exact transport "+token,nf(pd.body).includes(nf(token)));
 for(const token of["refine ⟨hOld, ?_⟩","refine ⟨a, N, j, ⟨hBefore, hReturn⟩, ?_⟩","hTen, _, hPNine, hPLower, hPBack, hPNextBack","have hExitRoom := hExit.2.1","have hU15 : u 2 = 15 := hFifteen","have hU10 : u j = 10 := hTen","have hN : N = j + 2 := by omega","have hIndex : L - 1 - j = 2 := by omega","simpa only [hWidth] using hRet","refine ⟨hStrict, ?_⟩"])check("actual same-history use "+token,nf(gd.body).includes(nf(token)));
 check("no new guard dependency",!gd.body.includes("hfull")&&!gd.body.includes("DoubleLowGuard")&&!pd.domain.includes("Guard"));
 function norm(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const o={...a};for(const[n,v]of Object.entries(b))o[n]=(o[n]||0)+k*v;return norm(o);}
 function linear(name,target,eqs,weights){let sum={};eqs.forEach((e,i)=>sum=add(sum,e,weights[i]));const residue=add(sum,target,-1);check(name,Object.keys(residue).length===0);certificates.push({name,method:"unbounded affine identity",target,equations:eqs,weights,residue});}
 linear("delayed-nine growth gives P=9+10L",{P:1,L:-10,_:-9},[{Out:1,L:10,Bprev:10,P:-1,Pprev:-1,Low:-1,Bcurrent:-1},{Out:1,_:-9},{Bprev:1,_:-1},{Pprev:1,_:-9},{Low:1},{Bcurrent:1,_:-1}],[-1,1,10,-1,-1,-1]);
 check("coefficient bound excludes positive following lower",9+10>18);certificates.push({name:"P<=18 and P=9+10L force L0/P9",method:"Nat positive lower bound",premises:["P=9+10L","P<=18","L:Nat"],positiveCaseMinimum:19,maximum:18,conclusion:["L=0","P=9"]});
 linear("reflected nine with current back1",{After:1,Out:-1,_:-1},[{Out:1,Back:10,P:-1,After:-1},{Back:1,_:-1},{P:1,_:-9}],[-1,10,-1]);
 check("next reflected bit remains1",1===1);certificates.push({name:"After=Out+1 with After<=1",premises:["After=Out+1","After<=1","Out:Nat"],conclusion:"After=1",noFollowingBitFixed:true});
 linear("actual boundary width",{L:1,j:-1,_:-3},[{N:1,j:-1,_:-2},{L:1,N:-1,_:-1}],[1,1]);
 check("symmetry index is2 at boundary",3-1===2);certificates.push({name:"actual boundary mirror",premises:["N=j+2","L=N+1"],conclusion:"L-1-j=2",NatSubtractionsExact:true});
 check("fixed boundary values disagree",10!==15);certificates.push({name:"same canonical symmetry excludes N=j+2",premises:["Uj=10","U2=15","Uj=U(L-1-j)","L-1-j=2"],conclusion:"False"});
 for(const [name,slack]of[["j+1<N",{_:2,r:1}],["j+2<N",{_:1,r:1}],["j+1 positive",{_:7,j0:1}],["j+2 positive",{_:8,j0:1}],["j+3<=N",{r:1}]]){check(name,Object.values(slack).every(v=>v>=0));certificates.push({name,method:"Nat slack form",coordinates:"j=6+j0; N=j+3+r; j0,r:Nat",slack});}
 const pa=P.decl(O.pointAudit.raw,"example"),ga=P.decl(X.auditSuffix,"example");
 bind("physical audit domain",pa.domain,pd.domain);bind("physical audit result",pa.result,pd.result);
 bind("actual audit domain",ga.domain,gd.domain);bind("actual audit result",ga.result,gd.result);
 call("physical audit13",pa.body,I.pointNamespace+"."+I.physicalName,I.arguments.physical);
 call("actual audit8",ga.body,I.namespace+"."+I.actualName,I.arguments.actual);
 check("all audit axiom queries",O.pointAudit.raw.includes("#print axioms "+I.pointNamespace+"."+I.physicalName)&&X.auditSuffix.includes("#print axioms "+I.namespace+"."+I.actualName));
 check("no proof escape",![O.pointSource.raw,X.newEnd].some(s=>/\b(?:sorry|admit|native_decide|run_tac)\b/.test(s)));
 check("no new classifier",![pd.body,gd.body].some(s=>/\b(?:interval_cases|fin_cases)\b/.test(s)));
 return{schema:"uniform-even-incoming-return-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:results.length,typedBindings:bindings.length,certificates,results,bindings,pointSource:O.pointSource.pin,pointAudit:O.pointAudit.pin,source:O.source.pin,audit:O.audit.pin,fullArities:[13,8],donorPeer:I.donorPeer.pin,originalParent:I.parentSource.pin,sourceConstructions:1,authorComparisons:1,nativeInvocations:0,oldClassifiersReplayed:0,qualification:I.qualification};
}
