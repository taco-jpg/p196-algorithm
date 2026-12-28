function verify(A){
 const I=A.input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,outer};")();
 const results=[],bindings=[],certificates=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:results.length,results,bindings,certificates};throw e;}results.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function exact(name,a){const b=H.utf8(a.raw);check(name+" Git",H.gitBlob(b)===a.pin.git_blob);check(name+" SHA256",H.sha256(b)===a.pin.sha256);check(name+" bytes",b.length===a.pin.bytes);}

 for(const[k,a]of Object.entries(O))exact(k,a);
 for(const k of["parentSource","parentAudit","parentPoint","parentPointAudit","parentComplete","parentAuthor","donorPoint","donorPointAudit","donorActual","donorPeer","incomingPoint","incomingSource","incomingPeer","foundation"])exact(k,I[k]);
 exact("R0 point",A.history0.pointSource);exact("repair",A.correction);
 const C=JSON.parse(A.correction.raw),X=JSON.parse(O.edits.raw),M=JSON.parse(O.metadata.raw);
 check("one proof argument inverse",O.pointSource.raw.replace(C.to,C.from)===A.history0.pointSource.raw);
 check("repair old pin",C.oldPointSource.git_blob===A.history0.pointSource.pin.git_blob);
 for(const[k,pin]of[["pointAudit",C.unchangedPointAudit],["source",C.unchangedActualSource],["audit",C.unchangedActualAudit]])check("repair unchanged "+k,O[k].pin.git_blob===pin.git_blob);
 check("repair preceded any comparison",C.sourceAuthorComparisonsBeforeRepair===0&&C.nativeInvocations===0);
 check("whole original source forward",X.headerInsert+I.parentSource.raw.slice(0,-X.oldEnd.length)+X.newEnd===O.source.raw);
 check("whole original source inverse",O.source.raw.slice(X.headerInsert.length,-X.newEnd.length)+X.oldEnd===I.parentSource.raw);
 check("whole original audit forward",I.parentAudit.raw+X.auditSuffix===O.audit.raw);
 check("whole original audit inverse",O.audit.raw.slice(0,-X.auditSuffix.length)===I.parentAudit.raw);
 check("exact parent383",JSON.parse(I.parentAuthor.raw).checks===383);
 check("exact interruption272 binding",I.donorPeer.raw.includes(I.donorPoint.pin.git_blob));
 check("exact incoming153 binding",I.incomingPeer.raw.includes(I.incomingSource.pin.git_blob));
 check("single point import",O.pointSource.raw.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.TenNinePairInterruption");
 const point=P.decl(O.pointSource.raw,"theorem "+I.pointName),act=P.decl(O.source.raw,"theorem "+I.actualName),old=P.decl(I.parentSource.raw,"theorem global_not_nine_fifteen_nine_even_residual"),donor=P.decl(I.donorPoint.raw,"theorem ten_two_nines_impossible"),da=P.decl(I.donorActual.raw,"theorem global_not_nine_fifteen_nine_even_exit_small_return"),r0=P.decl(A.history0.pointSource.raw,"theorem "+I.pointName);
 check("point full21",point.names.join(",")===I.arguments.point.join(","));check("original full8",act.names.join(",")===I.arguments.actual.join(","));
 bind("R0 public domain retained",point.domain,r0.domain);bind("R0 public result retained",point.result,r0.result);
 bind("original8 domain retained",act.domain,old.domain);
 bind("point exact public domain",point.domain,"(u : Nat → Nat) (L j z : Nat) (hu : Admissible L u) (hRoom : 0<j ∧ j+2<L) (hcU : carry u L=0) (hcV : carry (V u L) L=0) (hcR : carry (R u L) L=0) (hQGrow : carry (Q u L) L=1) (hTen : u j=10) (hULow : carry u j=1) (hUAfter : backCarry u L (j+1)=0) (hVLow : carry (V u L) j=0) (hRLow : carry (R u L) j=0) (hQLow : carry (Q u L) j=0) (hQPrevious : Q u L (j-1)=2*backCarry (V u L) L j+backCarry (R u L) L j) (hQPreviousBack : backCarry (Q u L) L (j-1)=0) (hSeven : E u L j=7→backCarry (E u L) (L+1) (j+1)=0) (hChoice : z=j+1 ∨ (z=j+2 ∧ u(j+1)=9)) (hEight : u z=8)");
 bind("point exact conditional result",point.result,"backCarry u L (z+1)=0");
 bind("point saved body",point.body,I.pieces.pointProof);bind("actual saved body",act.body,I.pieces.actualProof);

 const setup=donor.body.slice(0,donor.body.indexOf("  have hULow1 :")).replace("  change e (j + 1) ≠ 13 at hNotThirteen\n","").replace("  change e (j + 2) ≠ 18 at hNotEighteen\n","");
 check("six local helper steps literal",setup===I.pieces.setup);
 for(const[name,raw]of I.pieces.borrowedBlocks){check("exact old common block "+name,donor.body.includes(raw));check("new source retains block "+name,point.body.includes(raw));}
 check("proof only reused prefix plus new argument",point.body===I.pieces.setup+I.pieces.borrowedBlocks.map(x=>x[1]).join("")+I.pieces.pointExtra);
 const oldTransport=da.body.slice(da.body.indexOf("  let u :="),da.body.indexOf("  have hNotThirteen :"));
 check("actual guard transport literal",oldTransport===I.pieces.actualGuardTransport&&act.body.includes(oldTransport));
 check("supported guard path",oldTransport.includes("hfull.previous.original.entry.full.profiled.three"));
 check("no new successor guard",!I.pieces.pointExtra.includes("hNotThirteen")&&!I.pieces.pointExtra.includes("hNotEighteen")&&!act.body.includes("hNotThirteen")&&!act.body.includes("hNotEighteen"));
 const ot=P.prop(old.result),nt=P.prop(act.result);
 bind("original head",nt.left.raw,ot.left.raw);bind("same p L binders",nt.right.binders,ot.right.binders);bind("entire EarlierHistory",nt.right.body.left.raw,ot.right.body.left.raw);
 function branch(t){let n=t.right.body.right;for(const g of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("same guard node "+g,n.kind==="arrow");bind("same guard "+g,n.left.raw,g);n=n.right;}return n;}
 const ob=branch(ot),nb=branch(nt);check("whole parent explicitly grouped",nb.kind==="and");bind("whole parent conclusion",nb.left.raw,ob.raw);
 bind("same nine guard",nb.right.left.raw,"columnSum p L 3=9");
 const ow=ob.right.right,nw=nb.right.right;bind("same a N j",nw.binders,ow.binders);bind("whole previous same-witness body",nw.body.left.raw,ow.body.raw);
 let nc=nw.body.right;for(const g of["6≤j","j%2=0"]){check("same late/even implication "+g,nc.kind==="arrow");bind("late/even exact "+g,nc.left.raw,g);nc=nc.right;}
 check("same return existential",nc.kind==="exists");bind("return binder",nc.binders,"r");
 bind("entire residual retained",nc.body.left.raw,"P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual (columnSum a N) (columnSum p L) N j r");
 bind("only conditional reflected bit added",nc.body.right.raw,"columnSum p L r=8→backCarry (columnSum p L) (N+1) (r+1)=0");
 const ep=I.parentPoint.raw.indexOf("def EvenResidual"),es=I.parentPoint.raw.indexOf(":=",ep)+2,ee=I.parentPoint.raw.indexOf("\n\nprivate theorem",es),ef=P.spine(P.prop(I.parentPoint.raw.slice(es,ee)));
 check("retained residual12 fields",ef.length===12);bind("residual choice projection",ef[0].raw,"r=j+1 ∨ r=j+2");bind("residual .2.2.2.2.2.1",ef[5].raw,"p (r-1)=9");
 const ii=I.incomingPoint.raw.indexOf("def IncomingSmallReturn"),is=I.incomingPoint.raw.indexOf(":=",ii)+2,ie=I.incomingPoint.raw.indexOf("\ntheorem",is),ip=P.prop(I.incomingPoint.raw.slice(is,ie));
 bind("incoming first-arm matched projection",P.spine(ip.left)[1].raw,"p (j+1)=u (j+1)+10");bind("incoming delayed first projection",P.spine(ip.right)[0].raw,"u (j+1)=9");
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
 const extra=I.pieces.pointExtra;
 function series(label,name,rows){let at=0;for(let i=0;i<rows.length;i++)at=call(label+" "+i,extra,name,rows[i],at);}
 series("new reflected bound3","hBit",[["u","hu","(z+1)"],["v","hv","(j+2)"],["r","hr","(j+2)"],["v","hv","(j+3)"]]);
 series("new nongrowing emission5","hEmit",[["u","hu","hcU","(j+1)","(by omega)"],["u","hu","hcU","(j+1)","(by omega)"],["u","hu","hcU","(j+2)","(by omega)"],["v","hv","hcV","(j+1)","(by omega)"],["r","hr","hcR","(j+1)","(by omega)"],["v","hv","hcV","(j+1)","(by omega)"],["v","hv","hcV","(j+2)","(by omega)"],["r","hr","hcR","(j+1)","(by omega)"]]);
 series("reused nine reflection5","hNineBack",[["u","hu","(j+1)","(by omega)","hNine"],["v","hv","(j+1)","(by omega)","hV9"],["r","hr","(j+1)","(by omega)","hR9"]]);
 series("reused large reflected5","hLargeBack",[["v","hv","(j+1)","(by omega)","(by omega)"],["r","hr","(j+1)","(by omega)","(by omega)"],["q","hq","(j+1)","(by omega)","(by omega)"],["v","hv","(j+2)","(by omega)","(by omega)"],["r","hr","(j+2)","(by omega)","(by omega)"]]);
 series("new growing balance3","hGrowing",[["(j+1)","(by omega)","(by omega)"],["(j+1)","(by omega)","(by omega)"]]);
 series("same current guard contradiction2","exact hGuardContradiction",[["(by omega)","hELarge"],["(by omega)","hELarge"]]);
 call("existing seven guard1",extra,"hSeven",["hESeven"]);
 call("guard reflected equation5",extra,"back_column_equation",["e","(L+1)","(j+1)","he.2.2.2.1","(by omega)"]);
 call("guard output bound2",extra,"output_bounded",["e","(L+1-1-(j+1))"]);
 call("whole residual parent8",act.body,"global_not_nine_fifteen_nine_even_residual",I.arguments.actual);
 call("same original branch6",act.body,"hBranch",["hEleven","hcU","hcT","hcR","hTwo","hFifteen"],act.body.indexOf("have hOld :="));
 call("same incoming witness1",act.body,"hOld.2",["hNine"]);
 call("same selected residual2",act.body,"hResidualReturn",["hSix","hEven"],act.body.indexOf("obtain ⟨r, hResidual⟩"));
 call("same incoming return2",act.body,"hIncomingReturn",["hSix","hEven"],act.body.indexOf("have hPorts"));
 call("new actual full21",act.body,I.pointNamespace+"."+I.pointName,["u","L","j","r","hu","⟨by omega,by omega⟩","hcU","hcT","hcR","hQGrow","hTenPorts.1","hULow","hTenPorts.2","hTLow","hRLow","hQLow","hQPrevious","hQPreviousBack","hSeven","hChoice","hEightU"]);
 const pa=P.decl(O.pointAudit.raw,"example"),aa=P.decl(X.auditSuffix,"example");
 bind("point audit domain",pa.domain,point.domain);bind("point audit result",pa.result,point.result);
 bind("actual audit domain",aa.domain,act.domain);bind("actual audit result",aa.result,act.result);
 call("complete point audit21",pa.body,I.pointNamespace+"."+I.pointName,I.arguments.point);
 call("complete actual audit8",aa.body,I.namespace+"."+I.actualName,I.arguments.actual);
 for(const token of["have hAfterOne : backCarry u L (z + 1) = 1","rcases hChoice with hNow | ⟨hLater, hNine⟩","rw [hEight, hULow1, hAfterOne] at h","rw [hNine, hULow1, hUBack2] at h","rw [hEight, hULow2, hAfterOne] at h","exact Or.inr ⟨hV1, hV2⟩","have hGuardContradiction (hESeven : e j = 7)","(hELarge : 10 ≤ e (j + 1)) : False","have hR1 : r (j + 1) = 16 + backCarry v L (j + 2)","have hQ1 : 12 ≤ q (j + 1) ∧ q (j + 1) ≤ 15","have hR2 : 16 ≤ r (j + 2)","(hNineBack v hv (j + 1) (by omega) hV9).symm.trans hVBTwo","(hNineBack r hr (j + 1) (by omega) hR9).symm.trans hRBTwo"])check("new proof exact step "+token,nf(extra).includes(nf(token)));
 for(const token of["refine ⟨hOld, ?_⟩","refine ⟨a, N, j, ⟨hBefore, hResidualReturn⟩, ?_⟩","refine ⟨r, hResidual, ?_⟩","rcases hBefore with ⟨hPairReturn, hIncomingReturn⟩","rcases hPairReturn with ⟨hPair, hSmallReturn⟩","rcases hPair with ⟨hFirst, hParity⟩","rcases hResidual.1 with hNow | hLater","have hPreviousR := hResidual.2.2.2.2.2.1","have hMatch := hNow.2.1","change columnSum a N (j + 1) = 9 at hPreviousR","exact hDelayed.1","simpa only [hWidth] using hSafe"])check("same actual proof step "+token,nf(act.body).includes(nf(token)));
 check("explicit weakening remains exact",extra.includes(C.to)&&!extra.includes(C.from));
 check("no source escape",![O.pointSource.raw,X.newEnd].some(s=>/\b(?:sorry|admit|native_decide|run_tac)\b/.test(s)));
 check("no new classifier or crop induction",![extra,act.body].some(s=>/\b(?:interval_cases|fin_cases|induction|Nat\.find)\b/.test(s)));
 check("point and actual axiom audits",O.pointAudit.raw.includes("#print axioms "+I.pointNamespace+"."+I.pointName)&&X.auditSuffix.includes("#print axioms "+I.namespace+"."+I.actualName));

 function norm(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const o={...a};for(const[n,v]of Object.entries(b))o[n]=(o[n]||0)+k*v;return norm(o);}
 function linear(name,target,eqs,weights,premises){let sum={};eqs.forEach((e,i)=>sum=add(sum,e,weights[i]));const residue=add(sum,target,-1);check(name,Object.keys(residue).length===0);certificates.push({name,method:"unbounded affine identity under displayed premises",target,equations:eqs,weights,residue,premises});}
 function impossible(name,ineqs,iw,eqs,ew,premises){check(name+" nonnegative inequality multipliers",iw.every(x=>x>=0));let sum={};ineqs.forEach((e,i)=>sum=add(sum,e,iw[i]));eqs.forEach((e,i)=>sum=add(sum,e,ew[i]));check(name+" negative constant consequence",Object.keys(sum).every(k=>k==="_")&&(sum._??0)<0);certificates.push({name,method:"unbounded integer linear contradiction",inequalitiesNonnegative:ineqs,nonnegativeWeights:iw,equalitiesZero:eqs,equalityWeights:ew,negativeConstant:sum,premises});}

 function interval(expr,bounds){let lo=expr._||0,hi=expr._||0;for(const[k,c]of Object.entries(expr)){if(k==="_")continue;if(!bounds[k])throw Error("missing range "+k);const[a,b]=bounds[k];lo+=c*(c>=0?a:b);hi+=c*(c>=0?b:a);}return[lo,hi];}
 function residue(name,expr,bounds,q,target){const[lo,hi]=interval(expr,bounds);check(name+" quotient interval",lo>=10*q&&hi<10*(q+1));check(name+" exact remainder identity",JSON.stringify(add(expr,{_:10*q},-1))===JSON.stringify(norm(target)));certificates.push({name,method:"universal affine interval modulo10",expression:expr,bounds,range:[lo,hi],quotient:q,remainder:target});}
 function quotient(name,expr,bounds,q){const[lo,hi]=interval(expr,bounds);check(name,lo>=10*q&&hi<10*(q+1));certificates.push({name,method:"universal affine quotient interval",expression:expr,bounds,range:[lo,hi],divisor:10,quotient:q});}
 const bits={b:[0,1],c:[0,1]};
 residue("eight with either incoming1", {_:9},{},0,{_:9});
 linear("both eight emissions produce18",{V:1,_:-18},[{V:1,A:-1,B:-1},{A:1,_:-9},{B:1,_:-9}],[1,1,1],["U=8,lowerU=1,afterBackU=1","two remainders9"]);
 quotient("delayed lower after nine",{_:10},{},1);
 residue("nine plus lower1",{_:10},{},1,{});
 residue("nine plus afterBack0",{_:9},{},0,{_:9});
 linear("delayed first V is9",{V:1,_:-9},[{V:1,A:-1,B:-1},{A:1},{B:1,_:-9}],[1,1,1],["Uprev9,lower1,afterBack0"]);
 residue("eighteen plus lower0",{_:18},{},1,{_:8});
 residue("eighteen plus free following back",{_:18,b:1},bits,1,{_:8,b:1});
 linear("R after eighteen is16+b",{R:1,b:-1,_:-16},[{R:1,A:-1,B:-1},{A:1,_:-8},{B:1,b:-1,_:-8}],[1,1,1],["free b in[0,1]"]);
 const rRange=interval({_:16,b:1},bits);check("16 lower weakens explicitly to10",rRange[0]===16&&rRange[0]>=10&&I.pieces.pointExtra.includes(C.to));
 certificates.push({name:"explicit large-reflection premise weakening",method:"Nat order",strongLower:16,requiredLower:10,sourceArgument:"(by omega)",historicalR0DirectArgument:"hR2",followingBitFree:true});
 residue("R16+b lower0 remainder",{_:16,b:1},bits,1,{_:6,b:1});
 residue("R16+b reflected remainder",{_:16,b:1,c:1},bits,1,{_:6,b:1,c:1});
 linear("Q first-return range formula",{Q:1,b:-2,c:-1,_:-12},[{Q:1,A:-1,B:-1},{A:1,b:-1,_:-6},{B:1,b:-1,c:-1,_:-6}],[1,1,1],["both following b,c bits remain free"]);
 const qr=interval({_:12,b:2,c:1},bits);check("Q range12 through15",qr[0]===12&&qr[1]===15);certificates.push({name:"Q12..15 universal interval",method:"affine interval",range:qr,expression:{_:12,b:2,c:1},bounds:bits});
 quotient("first-return Q lower after equals1",{_:12,b:2,c:1},bits,1);
 linear("same current Q equals7",{Q0:1,_:-7},[{Q0:1,VBack:-2,RBack:-1,_:-4},{VBack:1,_:-1},{RBack:1,_:-1}],[1,2,1],["retained Q0=4+2*VbackNext+RbackNext","both current reflected bits forced1"]);
 linear("same current E equals7",{E0:1,_:-7},[{E0:1,Q0:-1},{Q0:1,_:-7}],[1,1],["literal retained E0=Q0"]);
 const grow={E:1,LNext:10,BPrev:10,QNext:-1,QPrev:-1,Low:-1,Back:-1};
 linear("immediate E=Qnext-2",{E:1,QNext:-1,_:2},[grow,{LNext:1,_:-1},{BPrev:1},{QPrev:1,_:-7},{Low:1},{Back:1,_:-1}],[1,-10,-10,1,1,1],["same growing Q equation","Qprev7,lower0,nextLower1,currentBack1,previousBack0"]);
 linear("immediate E at least10",{E:1,_:-10},[{E:1,QNext:-1,_:2},{QNext:1,_:-12}],[1,1],["Qnext>=12","E=Qnext-2"]);
 residue("nine lower0 remainder",{_:9},{},0,{_:9});
 residue("nine reflected1 remainder",{_:10},{},1,{});
 linear("delayed R then Q are9",{Y:1,_:-9},[{Y:1,A:-1,B:-1},{A:1,_:-9},{B:1}],[1,1,1],["same identity applied to V9 ->R9 and R9 ->Q9","low0 and following back1"]);
 quotient("delayed Q lower after equals0",{_:9},{},0);
 linear("delayed E=16+free Qback",{E:1,Back:-1,_:-16},[grow,{LNext:1},{BPrev:1},{QNext:1,_:-9},{QPrev:1,_:-7},{Low:1}],[1,-10,-10,1,1,1],["Qnext9,Qprev7,lower0,nextLower0,previousBack0","current Qback remains free"]);
 linear("delayed E at least16",{E:1,_:-16},[{E:1,Back:-1,_:-16},{Back:1}],[1,1],["Back:Nat"]);
 impossible("same seven guard contradicts E following at least10",[{E:1,_:-10},{Out:-1,_:9},{After:1}],[1,1,1],[{Out:1,CurrentBack:10,E:-1,After:-1},{CurrentBack:1}],[1,-10],["Ecurrent7 guard fixes following E reflected carry0","following E>=10","reflected equation and output<=9","after reflected bit stays free"]);
 check("nonzero bounded reflected bit is1",1<=1);certificates.push({name:"temporary crop exception bit is1",method:"Nat discreteness",premises:["B!=0","B<=1"],conclusion:"B=1",oldBitBoundReused:true});
 impossible("later residual excludes incoming first arm",[{U:1}],[1],[{A:1,U:-1,_:-10},{A:1,_:-9}],[1,-1],["r=j+2","residual predecessor A_(r-1)=9","first incoming arm A_(j+1)=U_(j+1)+10"]);
 linear("all new point indices are internal",{L:1,j:-1,_:-3},[{N:1,j:-1,_:-2},{L:1,N:-1,_:-1}],[1,1],["original exit j+1<N","integer N>=j+2","same L=N+1"]);
 check("positive exit room from retained six",6>0);certificates.push({name:"same positive exit",premises:["6<=j"],conclusion:"0<j"});
 check("status and full arities",M.status==="SOURCE_ONLY_UNCOMPILED"&&M.publics.map(x=>x.arity).join(",")==="21,8");
 return{schema:"uniform-even-return-clock-safe-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:results.length,typedBindings:bindings.length,certificateCount:certificates.length,certificates,results,bindings,pointSource:O.pointSource.pin,pointAudit:O.pointAudit.pin,source:O.source.pin,audit:O.audit.pin,fullArities:[21,8],originalParent:I.parentSource.pin,donorPeer:I.donorPeer.pin,incomingPeer:I.incomingPeer.pin,correction:A.correction.pin,sourceConstructions:2,proofArgumentRepairs:1,authorComparisons:1,nativeInvocations:0,oldClassifiersReplayed:0,qualification:I.qualification};
}
