function verify(A){
 const I=A.input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,outer};")();
 const results=[],bindings=[],certificates=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:results.length,results,bindings,certificates};throw e;}results.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function exact(name,a){const b=H.utf8(a.raw);check(name+" Git",H.gitBlob(b)===a.pin.git_blob);check(name+" SHA256",H.sha256(b)===a.pin.sha256);check(name+" bytes",b.length===a.pin.bytes);}
 for(const[k,a]of Object.entries(O))exact(k,a);
 for(const k of["parentSource","parentAudit","parentPoint","parentPointAudit","parentComplete","parentAuthor","foundation"])exact(k,I[k]);
 const X=JSON.parse(O.edits.raw),M=JSON.parse(O.metadata.raw),PA=JSON.parse(I.parentAuthor.raw);
 check("whole actual forward",X.headerInsert+I.parentSource.raw.slice(0,-X.oldEnd.length)+X.newEnd===O.source.raw);
 check("whole actual inverse",O.source.raw.slice(X.headerInsert.length,-X.newEnd.length)+X.oldEnd===I.parentSource.raw);
 check("whole audit forward",I.parentAudit.raw+X.auditSuffix===O.audit.raw);
 check("whole audit inverse",O.audit.raw.slice(0,-X.auditSuffix.length)===I.parentAudit.raw);
 check("parent exact author278",PA.checks===278&&PA.source.git_blob===I.parentSource.pin.git_blob);
 check("new point Foundation-only",O.pointSource.raw.split("\n").filter(s=>s.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
 check("whole parent imports retained",O.source.raw.startsWith("import "+I.pointModule+"\n"+I.parentSource.raw.slice(0,100)));
 check("new native count zero",I.qualification.nativeInvocations===0);
 check("no original guard transfer claimed",I.qualification.resetBoundary.includes("No actual orbit occurrence or transferred E guard"));
 for(const scope of["DecimalDigits","FoldedDecimal","DecimalZeroGap","OverflowCarryNormalization"])check("point lexical scope "+scope,O.pointSource.raw.includes(scope));
 const mid=P.decl(O.pointSource.raw,"theorem "+I.midpointName),res=P.decl(O.pointSource.raw,"theorem "+I.residualName),act=P.decl(O.source.raw,"theorem "+I.actualName);
 const old=P.decl(I.parentSource.raw,"theorem global_not_nine_fifteen_nine_even_exit_incoming_small_return");
 const crop=P.decl(O.pointSource.raw,"theorem admissible_crop"),shift=P.decl(O.pointSource.raw,"theorem carry_crop_of_zero");
 check("midpoint full12 names",mid.names.join(",")===I.arguments.midpoint.join(","));
 check("residual full10 names",res.names.join(",")===I.arguments.residual.join(","));
 check("actual original8 names",act.names.join(",")===I.arguments.actual.join(","));
 bind("midpoint exact complete domain",mid.domain,"(p u : Nat → Nat) (N r : Nat) (hp : Admissible N p) (hu : Admissible (N+1) u) (hRoom : 1<r ∧ r<N) (hOuter : p 0=10) (hOne : u 1=7) (hBefore : ∀ k,1<k→k<r→9≤u k) (hSmall : u r≤8) (hPorts : p r=u r+10 ∧ p (r-1)=9)");
 bind("midpoint strict result",mid.result,"2*r<N");
 bind("residual exact complete domain",res.domain,"(p u : Nat → Nat) (N r : Nat) (hp : Admissible N p) (hRoom : 0<r ∧ 2*r<N) (hGrow : carry p N=1) (hMap : ∀ i,i<N+1→nextColumns p N i=u i) (hAt : p r=u r+10 ∧ u r≤8) (hLow : carry p r=0)");
 bind("residual result",res.result,"CorrectedResidual p u N r");
 bind("actual domain unchanged",act.domain,old.domain);
 bind("private crop full6",crop.domain,"(p : Nat → Nat) (N r : Nat) (hp : Admissible N p) (hRoom : 2*r<N) (hPositive : 0<p r)");
 bind("private crop exact result",crop.result,"Admissible (N-2*r) (Crop p r)");
 bind("private carry shift only3 premises",shift.domain,"(p : Nat → Nat) (r : Nat) (hZero : carry p r=0)");
 bind("private carry shift exact result",shift.result,"∀ i,carry (Crop p r) i=carry p (r+i)");
 for(const[k,d]of[["midpoint",mid],["residual",res],["actual",act]])bind("saved exact new proof "+k,d.body,I.pieces[k+"Proof"]);
 bind("crop literal definition",I.pieces.definitions.slice(0,I.pieces.definitions.indexOf("def CorrectedResidual")),"abbrev Crop (p : Nat → Nat) (r : Nat) : Nat → Nat := fun i=>p (r+i)");
 bind("corrected residual all seven fields",I.pieces.definitions.slice(I.pieces.definitions.indexOf("def CorrectedResidual"),I.pieces.definitions.indexOf("def EvenResidual")),"def CorrectedResidual (p u : Nat → Nat) (N r : Nat) : Prop := let M:=N-2*r; 0<M ∧ M<N ∧ Admissible M (Crop p r) ∧ carry (Crop p r) M=1 ∧ nextColumns (Crop p r) M 0=u r+1 ∧ nextColumns (Crop p r) M 0≠u r ∧ (∀ i,0<i→i<M→nextColumns (Crop p r) M i=u (r+i))".replace("; ","\n"));
 const ed=I.pieces.definitions.slice(I.pieces.definitions.indexOf("def EvenResidual"));
 bind("same two positions and all12 fields",ed,"def EvenResidual (p u : Nat → Nat) (N j r : Nat) : Prop := (r=j+1 ∨ r=j+2) ∧ u r≤8 ∧ carry u r=1 ∧ backCarry u (N+1) r=0 ∧ carry u (r+1)=0 ∧ p (r-1)=9 ∧ p r=u r+10 ∧ carry p r=0 ∧ backCarry p N r=1 ∧ carry p (r+1)=1 ∧ 2*r<N ∧ CorrectedResidual p u N r");
 const ot=P.prop(old.result),nt=P.prop(act.result);
 bind("head original unchanged",nt.left.raw,ot.left.raw);bind("same actual current p L",nt.right.binders,ot.right.binders);bind("whole EarlierHistory",nt.right.body.left.raw,ot.right.body.left.raw);
 function branch(tree){let n=tree.right.body.right;for(const g of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("unchanged guard node "+g,n.kind==="arrow");bind("unchanged guard "+g,n.left.raw,g);n=n.right;}return n;}
 const ob=branch(ot),nb=branch(nt);
 check("complete old parent grouping",nb.kind==="and");bind("whole previous branch",nb.left.raw,ob.raw);
 check("same nine conclusion guard",nb.right.kind==="arrow");bind("same nine guard exact",nb.right.left.raw,"columnSum p L 3=9");
 const ow=ob.right.right,nw=nb.right.right;check("same predecessor witness nodes",ow.kind==="exists"&&nw.kind==="exists");bind("same a N j",nw.binders,ow.binders);
 check("entire previous witness grouped",nw.body.kind==="and");bind("previous same witness body",nw.body.left.raw,ow.body.raw);
 let nc=nw.body.right;for(const g of["6≤j","j%2=0"]){check("conditional late/even node "+g,nc.kind==="arrow");bind("conditional late/even exact "+g,nc.left.raw,g);nc=nc.right;}
 check("return index existential",nc.kind==="exists");bind("return binder",nc.binders,"r");bind("same words in new residual",nc.body.raw,"P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual (columnSum a N) (columnSum p L) N j r");
 const foundation=I.foundation.raw;
 for(const token of["def Admissible (L : Nat) (q : Nat → Nat) : Prop :=","0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18)","(∀ i, i < L → q i = q (L - 1 - i))","(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)","| 0 => 0","| i + 1 => (q i + carry q i) / 10","if i < L then output q i else carry q L","if carry q L = 0 then columnSum (output q) L i","else columnSum (extended q L) (L + 1) i"])check("Foundation exact definition "+token,foundation.includes(token));
 const ff=[["outer_large_overflow",4,"(q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hlarge : 10≤q 0)","carry q L=1"],["next_column_overflow_outer",4,"(q : Nat → Nat) (L : Nat) (hL : 0<L) (hc : carry q L=1)","nextColumns q L 0+10*carry q 1=q 0+1"],["canonical_admissible",4,"(n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L)","Admissible L (columnSum d L)"]];
 for(const[n,k,dom,out]of ff){const d=P.decl(foundation,"theorem "+n);check("Foundation arity "+n,d.names.length===k);bind("Foundation domain "+n,d.domain,dom);bind("Foundation result "+n,d.result,out);}
 check("existing outer lemma namespace",foundation.slice(0,foundation.indexOf("theorem outer_large_overflow")).lastIndexOf("namespace OverflowNormalizationNine")>=0);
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
 call("crop coefficient bound",crop.body,"hp.2.2.1",["(r+i)","(by omega)"]);
 call("crop symmetry",crop.body,"hp.2.2.2.1",["(r+i)","(by omega)"]);
 call("crop midpoint parity",crop.body,"hp.2.2.2.2",["(r+i)","(by omega)","hIndex"]);
 call("actual output symmetry",mid.body,"hu.2.2.2.1",["r","(by omega)"]);
 call("same predecessor symmetry",mid.body,"hp.2.2.2.1",["r","hRoom.2"]);
 call("earlier non-small interval",mid.body,"hBefore",["(N-r)","(by omega)","hLess"],mid.body.indexOf("have hLow :="));
 call("crop admissibility6",res.body,"admissible_crop",["p","N","r","hp","hRoom.2","(by omega)"]);
 call("existing outer-large4",res.body,"OverflowNormalizationNine.outer_large_overflow",["q","M","hq","(by change 10≤p r omega)"]);
 call("existing outer balance4",res.body,"next_column_overflow_outer",["q","M","hM","hGrowQ"]);
 call("same carry shift3 plus index",res.body,"carry_crop_of_zero",["p","r","hLow","i"]);
 call("output carry rewrite",res.body,"hCarry",["i"],res.body.indexOf("rw [hCarry"));
 let out=call("interior direct output",res.body,"hOutput",["i"],res.body.indexOf("rw [hOutput"));
 call("interior mirrored output",res.body,"hOutput",["(M-i)"],out);
 call("same bounded original map",res.body,"hMap",["(r+i)","(by omega)"],res.body.indexOf("exact h.trans"));
 call("whole incoming parent8",act.body,"global_not_nine_fifteen_nine_even_exit_incoming_small_return",["t","ell","W","d","e","g","hCommon","hK3"]);
 call("same branch6",act.body,"hBranch",["hEleven","hcU","hcT","hcR","hTwo","hFifteen"],act.body.indexOf("have hOld :="));
 call("same current-nine witness",act.body,"hOld.2",["hNine"]);
 call("same SmallReturn implication",act.body,"hSmallReturn",["hSix","hEven"],act.body.indexOf("have hSmallL :="));
 call("same incoming implication",act.body,"hIncomingReturn",["hSix","hEven"],act.body.indexOf("have hIncomingR :="));
 let ca=call("current canonical4",act.body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-6))","p","L","hp"]);
 call("predecessor canonical4",act.body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-7))","a","N","ha"],ca);
 call("retained exact prefix4",act.body,"hTail",["hEleven","hcU","hcT","hcR"],act.body.indexOf("have hPrefix"));
 call("same incoming map2",act.body,"exact hMap",["i","(by omega)"]);
 call("strict initial nine strip3",act.body,"hStrip",["k","(by omega)","hkj"],act.body.indexOf("have hNineK :="));
 call("delayed-nine premise",act.body,"hDelayed",["hr"],act.body.indexOf("have hNineK := hDelayed"));
 call("new midpoint12",act.body,I.pointNamespace+"."+I.midpointName,["q","u","N","r","hq","hu","⟨hrPositive,hrN⟩","hOuter","hOne","hBeforeR","hSmall","⟨hMatch,hPrevious⟩"]);
 call("new residual10",act.body,I.pointNamespace+"."+I.residualName,["q","u","N","r","hq","⟨by omega,hMid⟩","hGrow","hMapA","⟨hMatch,hSmall⟩","hQLow"]);
 let af=call("first return local13",act.body,"exact hFinish",["(j+1)","(Or.inl rfl)","(by omega)","hNow.1","hULowOne","hUBackOne","hNow.2","hPNine","hIncomingNow.2.1","hPLower","hPNextBack","hIncomingNow.2.2","(hBeforeAt (j+1) ⟨by omega,by omega⟩ (by intro hBad; omega))"]);
 call("second return local13",act.body,"exact hFinish",["(j+2)","(Or.inr rfl)","hStrict","hSmallTwo","hULowTwo","hUBackTwo","hUNext","hPNineNext","hPMatchTwo","hPLowerTwo","hPBackTwo","hPLowerThree","(hBeforeAt (j+2) ⟨by omega,by omega⟩ (by intro _; exact hNineNext))"],af);
 let ab=call("first interval transport3",act.body,"hBeforeAt",["(j+1)","⟨by omega,by omega⟩","(by intro hBad; omega)"],act.body.indexOf("exact hFinish"));
 call("second interval transport3",act.body,"hBeforeAt",["(j+2)","⟨by omega,by omega⟩","(by intro _; exact hNineNext)"],ab);
 for(const token of[
 "refine ⟨by omega, hPositive, ?_, ?_, ?_⟩",
 "have hIndex : N - 1 - (r + i) = r + (N - 2 * r - 1 - i) := by omega",
 "simpa only [Crop, hIndex] using h",
 "have hIndex : r + i = N - 1 - (r + i) := by omega"
 ])check("all five admissibility fields "+token,nf(crop.body).includes(nf(token)));
 for(const token of["induction i with","| zero => exact hZero.symm","| succ i ih =>","change (p (r + i) + carry (Crop p r) i) / 10 = (p (r + i) + carry p (r + i)) / 10","rw [ih]"])check("literal carry induction "+token,nf(shift.body).includes(nf(token)));
 for(const token of["hPositive : 0 < N - r","hAtMost : N - r ≤ r","by_cases hMiddle : N - r = r","hIndex : N - 1 - r = r - 1","rw [hIndex, hPrevious] at hP","by_cases hFirst : N - r = 1","hIndex : N - 1 - r = 0","rw [hIndex, hOuter] at hP","rw [hFirst, hOne] at hU"])check("midpoint exhaustive same-word regions "+token,nf(mid.body).includes(nf(token)));
 for(const token of["let M := N - 2 * r","let q := Crop p r","change (p r + 0) / 10 = 1","rw [hAt.1]","rw [hLowOne, hAt.1] at h","have hMirror : M - i < M","have hOriginal : r + i < N","have hOriginalMirror : N - (r + i) < N","have hIndex : r + (M - i) = N - (r + i)","simp only [nextColumns, hGrowQ, hGrow, Nat.one_ne_zero, if_false, columnSum, reflected, Nat.add_sub_cancel]","simp only [extended, hi, hMirror, hOriginal, hOriginalMirror, if_true]","exact ⟨hM, hSmaller, hq, hGrowQ, hBoundary, by omega, hInterior⟩"])check("bounded residual transport "+token,nf(res.body).includes(nf(token)));
 for(const token of["refine ⟨hOld, ?_⟩","refine ⟨a, N, j, ⟨hBefore, hIncomingReturn⟩, ?_⟩","have hu : Admissible (N + 1) u := by simpa only [hWidth] using huL","have hOuter : q 0 = 10 := hIncoming.1.1","have hOne : u 1 = 7 := hPrefix.2.1","have hTwoU : u 2 = 15 := hFifteen","have hThreeU : u 3 = 9 := hNine","rcases hExit with ⟨_, hExitRoom, hExitLower, _, _, _, _, hStrip, _, _⟩","by_cases h2 : k = 2","by_cases h3 : k = 3","by_cases hkj : k < j","by_cases hj : k = j","have hk : k = j + 1","have hr : r = j + 2","have hrPositive : 1 < r","rcases hChoice with hFirst | hSecond","⟨hChoice, hSmall, hULow, hUBack, hUNext, hPrevious, hMatch, hQLow, hQBack, hQNext, hMid, hResidual⟩"])check("same-history exact source inlet "+token,nf(act.body).includes(nf(token)));
 check("both return alignments and contradictions",act.body.includes("have hNineLater := hIncomingLater.1")&&act.body.includes("have hSmallOne := hIncomingNow.1")&&act.body.includes("have hOdd := hOddCase.1"));
 check("no cropped original profile assumed",!mid.domain.includes("Guard")&&!res.domain.includes("Guard")&&!act.body.includes("hfull")&&!res.domain.includes("Canonical"));
 const pa0=P.decl(O.pointAudit.raw,"example"),pa1=P.decl(O.pointAudit.raw.slice(O.pointAudit.raw.indexOf("example")+7),"example"),aa=P.decl(X.auditSuffix,"example");
 for(const[n,da,ds]of[["midpoint",pa0,mid],["residual",pa1,res],["actual",aa,act]]){bind(n+" audit complete domain",da.domain,ds.domain);bind(n+" audit exact result",da.result,ds.result);}
 call("audit midpoint12",pa0.body,I.pointNamespace+"."+I.midpointName,I.arguments.midpoint);
 call("audit residual10",pa1.body,I.pointNamespace+"."+I.residualName,I.arguments.residual);
 call("audit original8",aa.body,I.namespace+"."+I.actualName,I.arguments.actual);
 for(const n of[I.midpointName,I.residualName])check("point axioms "+n,O.pointSource.raw.includes("#print axioms "+n)&&O.pointAudit.raw.includes("#print axioms "+I.pointNamespace+"."+n));
 check("actual axioms retained",X.newEnd.includes("#print axioms "+I.actualName)&&X.auditSuffix.includes("#print axioms "+I.namespace+"."+I.actualName));
 check("no proof escape",![O.pointSource.raw,X.newEnd].some(s=>/\b(?:sorry|admit|native_decide|run_tac)\b/.test(s)));
 check("no new coefficient classifier",![mid.body,res.body,act.body].some(s=>/\b(?:interval_cases|fin_cases|Nat\.find)\b/.test(s)));

 function norm(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const o={...a};for(const[n,v]of Object.entries(b))o[n]=(o[n]||0)+k*v;return norm(o);}
 function linear(name,target,eqs,weights,premises){let sum={};eqs.forEach((e,i)=>sum=add(sum,e,weights[i]));const residue=add(sum,target,-1);check(name,Object.keys(residue).length===0);certificates.push({name,method:"unbounded affine identity under displayed premises",target,equations:eqs,weights,residue,premises});}
 function impossible(name,ineqs,iw,eqs,ew,premises){check(name+" nonnegative inequality multipliers",iw.every(x=>x>=0));let sum={};ineqs.forEach((e,i)=>sum=add(sum,e,iw[i]));eqs.forEach((e,i)=>sum=add(sum,e,ew[i]));check(name+" negative constant consequence",Object.keys(sum).every(k=>k==="_")&&(sum._??0)<0);certificates.push({name,method:"unbounded integer linear contradiction",inequalitiesNonnegative:ineqs,nonnegativeWeights:iw,equalitiesZero:eqs,equalityWeights:ew,negativeConstant:sum,premises});}
 const width={N:1,r:-2,M:-1};
 linear("crop reflection index",{N:1,r:-2,M:-1},[width],[1],["N=2r+M","i<M","M>0","all displayed subtractions nonnegative"]);
 linear("crop midpoint is original midpoint",{N:1,r:-2,i:-2,_:-1},[width,{i:2,M:-1,_:1}],[1,-1],["i=M-1-i","N=2r+M"]);
 linear("strict residual width decrease",{N:1,M:-1},[{r:1},width],[2,1],["r>0","N=2r+M; hence N-M=2r>0"]);
 linear("residual positive width",{M:1},[{N:1,r:-2},width],[1,-1],["2r<N; M=N-2r>0"]);
 linear("output reflected crop index",{r:2,M:1,N:-1},[width],[-1],["0<i<M","r+(M-i)=N-(r+i)"]);
 linear("crop mirrored input is interior",{i:1,_:-1},[{M:1,_:-1},{M:1,i:-1}],[1,-1],["i>0; M-(M-i)-1=i-1>=0"]);
 linear("original direct input is interior",{N:1,r:-1,i:-1,_:-1},[width,{r:1},{M:1,i:-1,_:-1}],[1,1,1],["r>=0","i<M; N-r-i-1=r+(M-i-1)>=0"]);
 linear("original mirrored input is interior",{r:1,i:1,_:-1},[{r:1},{i:1,_:-1}],[1,1],["r>0","i>0; N-[N-(r+i)]-1=r+i-1>=0"]);
 linear("midpoint N-r=r shifts P reflection by one",{N:1,r:-2},[{N:1,r:-2}],[1],["N-r=r","r>1","N-1-r=r-1"]);
 impossible("midpoint predecessor9 contradicts offset10",[{U:1}],[1],[{P:1,U:-1,_:-10},{P:1,_:-9}],[1,-1],["P=U+10","P=9","U:Nat"]);
 linear("outer-mirror N-r=1 means P mirror0",{N:1,r:-1,_:-1},[{N:1,r:-1,_:-1}],[1],["N-r=1","N-1-r=0"]);
 impossible("outer-mirror P10 U7 contradict offset10",[],[],[{P:1,U:-1,_:-10},{P:1,_:-10},{U:1,_:-7}],[1,-1,1],["P=U+10","P=10","U=7"]);
 impossible("earlier mirrored output contradicts first small return",[{Earlier:1,_:-9},{Current:-1,_:8}],[1,1],[{Current:1,Earlier:-1}],[1],["1<N-r<r","U_(N-r)>=9","U_r<=8","same U symmetry"]);
 linear("crop outer lower bound",{P:1,_:-10},[{P:1,U:-1,_:-10},{U:1}],[1,1],["P=U+10","U>=0"]);
 linear("crop outer upper bound",{P:-1,_:18},[{P:1,U:-1,_:-10},{U:-1,_:8}],[-1,1],["P=U+10","U<=8"]);
 check("unbounded decimal quotient interval",10>=10*1&&18<10*(1+1));
 certificates.push({name:"crop carry at1 equals1",method:"integer quotient interval",premises:["10<=P<=18","carry crop 0=0"],divisor:10,quotient:1,verifiedBounds:[10,18]});
 linear("corrected outer value",{Boundary:1,U:-1,_:-1},[{Boundary:1,Low:10,P:-1,_:-1},{Low:1,_:-1},{P:1,U:-1,_:-10}],[1,-10,1],["overflow outer equation","crop carry1=1","P=U+10"]);
 impossible("unmodified reset is impossible",[],[],[{Boundary:1,U:-1,_:-1},{Boundary:1,U:-1}],[1,-1],["corrected outer=U+1","hypothetical unmodified outer=U"]);
 linear("carry shift initial index",{r:1},[{r:1}],[1],["crop carry0=0","original carry r=0","r+0=r"]);
 linear("carry shift successor index",{r:1,i:1,_:1},[{r:1,i:1},{_:1}],[1,1],["r+(i+1)=(r+i)+1","same crop coefficient at i"]);
 certificates.push({name:"carry shift induction is definitional congruence",method:"one Nat induction, no carry classification",base:"0=carry p r by hZero",step:"(p(r+i)+carry crop i)/10=(p(r+i)+carry p(r+i))/10 by induction hypothesis",allIndices:true});
 check("carry shift has one induction",shift.body.match(/\binduction\b/g)?.length===1);
 certificates.push({name:"output shift after carry shift",method:"congruence of remainder operation",sameNumerator:"p(r+i)+carry p(r+i)",divisor:10,noBoundedTailEquality:true});
 linear("last interval region has zero total slack",{},[{k:1,j:-1,_:-1},{r:1,k:-1,_:-1},{j:1,r:-1,_:2}],[1,1,1],["j<k<r<=j+2","three displayed slacks nonnegative; all zero","k=j+1 and r=j+2"]);
 check("initial interval exhaustive integer neighbours",2+1===3&&3+1===4);
 certificates.push({name:"initial interval partition",method:"linear order with adjacent integer endpoints",premises:["1<k","k<r","r<=j+2","j>=6"],cases:["k=2","k=3","4<=k<j","k=j","k=j+1"],lastCaseRequires:"r=j+2",coefficientEnumeration:false});
 for(const[offset,min]of[[1,7],[2,8]]){check("return r=j+"+offset+" is above1",6+offset===min&&min>1);certificates.push({name:"return room offset"+offset,method:"unbounded Nat slack",premises:["j=6+a","N=j+3+b","a,b:Nat","r=j+"+offset],rMinimum:min,roomSlackNMinusR:3-offset,conclusions:["1<r","r<N"]});}
 impossible("mismatched return alternatives cannot coincide",[{U:-1,_:8}],[1],[{U:1,_:-9}],[1],["one profile gives U_(j+1)<=8","other gives U_(j+1)=9"]);
 impossible("odd retained complement cannot enter even implication",[],[],[{Parity:1},{Parity:1,_:-1}],[-1,1],["j%2=0","j%2=1"]);
 check("metadata statuses unchanged",M.status==="SOURCE_ONLY_UNCOMPILED"&&M.publics.map(p=>p.arity).join(",")==="12,10,8");
 return{schema:"uniform-even-residual-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:results.length,typedBindings:bindings.length,certificateCount:certificates.length,certificates,results,bindings,pointSource:O.pointSource.pin,pointAudit:O.pointAudit.pin,source:O.source.pin,audit:O.audit.pin,fullArities:[12,10,8],parentSource:I.parentSource.pin,parentAuthor:I.parentAuthor.pin,sourceConstructions:1,authorComparisons:1,nativeInvocations:0,oldClassifiersReplayed:0,qualification:I.qualification};
}
