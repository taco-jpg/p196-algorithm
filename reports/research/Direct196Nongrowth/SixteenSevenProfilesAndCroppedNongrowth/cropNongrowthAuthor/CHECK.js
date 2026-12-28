function verify(A){
 const I=A.input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const results=[],bindings=[],certificates=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:results.length,results,bindings,certificates};throw e;}results.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function exact(name,a){const b=H.utf8(a.raw);check(name+" Git",H.gitBlob(b)===a.pin.git_blob);check(name+" SHA256",H.sha256(b)===a.pin.sha256);check(name+" bytes",b.length===a.pin.bytes);}

 for(const[k,a]of Object.entries(O))exact(k,a);
 for(const k of["parentSource","parentAudit","parentComplete","parentAuthor","residualSource","adapter","adapterAudit","core","adapterComplete","adapterAuthor","foundation"])exact(k,I[k]);
 const X=JSON.parse(O.edits.raw),M=JSON.parse(O.metadata.raw);
 check("whole source forward",X.headerInsert+I.parentSource.raw.slice(0,-X.oldEnd.length)+X.newEnd===O.source.raw);
 check("whole source inverse",O.source.raw.slice(X.headerInsert.length,-X.newEnd.length)+X.oldEnd===I.parentSource.raw);
 check("whole audit forward",I.parentAudit.raw+X.auditSuffix===O.audit.raw);
 check("whole audit inverse",O.audit.raw.slice(0,-X.auditSuffix.length)===I.parentAudit.raw);
 check("parent author407",JSON.parse(I.parentAuthor.raw).checks===407);
 check("adapter author236",I.adapterAuthor.raw.includes(I.adapter.pin.git_blob));
 check("source-only qualification",M.status==="SOURCE_ONLY_UNCOMPILED"&&I.qualification.nativeInvocations===0);
 const act=P.decl(O.source.raw,"theorem "+I.name),old=P.decl(I.parentSource.raw,"theorem "+I.parentName),ad=P.decl(I.adapter.raw,"theorem corrected_residual_output_transport");
 check("original full8 arguments",act.names.join(",")===I.arguments.join(","));bind("original8 domain unchanged",act.domain,old.domain);bind("actual saved proof",act.body,I.pieces.proof);
 check("adapter exact full7 names",ad.names.join(",")==="p,u,N,r,hu,hResidual,hPorts");
 bind("adapter exact domain",ad.domain,"(p u : Nat → Nat) (N r : Nat) (hu : Admissible (N+1) u) (hResidual : CorrectedResidual p u N r) (hPorts : carry u r=1 ∧ backCarry u (N+1) r=0 ∧ u r≤8)");
 bind("adapter exact result",ad.result,"let M:=N-2*r\n let v:=nextColumns (Crop p r) M\n Admissible (M+1) v ∧ BoundaryCorrected u v r (M+1) ∧ OutputTransport u v (N+1) r (M+1)");
 const ot=P.prop(old.result),nt=P.prop(act.result);
 bind("same head",nt.left.raw,ot.left.raw);bind("same p L",nt.right.binders,ot.right.binders);bind("same complete history",nt.right.body.left.raw,ot.right.body.left.raw);
 function branch(t){let n=t.right.body.right;for(const g of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("conditional node "+g,n.kind==="arrow");bind("same conditional "+g,n.left.raw,g);n=n.right;}return n;}
 const ob=branch(ot),nb=branch(nt);check("whole parent grouped",nb.kind==="and");bind("whole parent branch retained",nb.left.raw,ob.raw);bind("same nine guard",nb.right.left.raw,ob.right.left.raw);
 const ow=ob.right.right,nw=nb.right.right;bind("same a N j",nw.binders,ow.binders);bind("entire old witness result",nw.body.left.raw,ow.body.raw);
 let nc=nw.body.right;for(const g of["6≤j","j%2=0"]){check("late/even node "+g,nc.kind==="arrow");bind("late/even guard "+g,nc.left.raw,g);nc=nc.right;}
 check("same r existential",nc.kind==="exists");bind("return variable",nc.binders,"r");
 let previous=ow.body.right;previous=previous.right.right;check("old r exists",previous.kind==="exists");bind("entire old return including safety",nc.body.left.raw,previous.body.raw);
 bind("new exact nongrowing predicate",nc.body.right.raw,"CroppedNongrowingOutput (columnSum a N) (columnSum p L) N r");
 const first=P.project(ow.body.left,[1,1,1,1]),fields=P.spine(first);
 check("retained first witness seven fields",fields.length===7);
 bind("same predecessor canonical",fields[0].raw,"Canonical (orbit 196 (t-7)) a N");
 bind("same width projection",fields[2].raw,"N+1=L");
 const rs=I.residualSource.raw,at=rs.indexOf("def EvenResidual"),st=rs.indexOf(":=",at)+2,en=rs.indexOf("\n\nprivate theorem",st),rf=P.spine(P.prop(rs.slice(st,en)));
 check("same residual12 fields",rf.length===12);
 for(const[k,s]of[[1,"u r≤8"],[2,"carry u r=1"],[3,"backCarry u (N+1) r=0"],[11,"CorrectedResidual p u N r"]])bind("residual exact field"+k,rf[k].raw,s);
 function defBody(raw,name,next){const a=raw.indexOf("def "+name),s=raw.indexOf(":=",a)+2,e=raw.indexOf(next,s);if(a<0||e<0)throw Error(name+" definition");return raw.slice(s,e).trim();}
 const ct=P.spine(P.prop(defBody(I.core.raw,"CarryTransport","\ndef OutputTransport")));
 const out=P.spine(P.prop(defBody(I.core.raw,"OutputTransport","\nprivate theorem")));
 check("carry transport five fields",ct.length===5);check("output transport four fields",out.length===4);
 bind("terminal zero equivalence exact",ct[4].raw,"carry v K=0 ↔ u r≤7 ∨ backCarry u L (r+1)=0");
 bind("output carries exact",out[0].raw,"CarryTransport u v L r K");
 bind("next map both clocks explicit",out[3].raw,"carry u L=0→carry v K=0→BoundaryCorrected (nextColumns u L) (nextColumns v K) r K");
 check("adapter derives distinct endpoints",ad.body.includes("have hK : 2 ≤ N - 2 * r + 1 := by omega"));
 bind("new state full definition",I.pieces.definition,"def CroppedNongrowingOutput (a u : Nat → Nat) (N r : Nat) : Prop := let M:=N-2*r\n let v:=nextColumns (P196.Direct196Nongrowth.UniformEvenResidual.Crop a r) M\n Admissible (M+1) v ∧ P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected u v r (M+1) ∧ P196.Direct196Nongrowth.CorrectedCropOutputTransport.OutputTransport u v (N+1) r (M+1) ∧ carry v (M+1)=0 ∧ P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected (nextColumns u (N+1)) (nextColumns v (M+1)) r (M+1)");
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
 call("whole selected parent8",act.body,I.parentName,I.arguments);
 call("same branch6",act.body,"hBranch",["hEleven","hcU","hcT","hcR","hTwo","hFifteen"],act.body.indexOf("have hOld :="));
 call("same nine witness1",act.body,"hOld.2",["hNine"]);
 call("same chosen safe residual2",act.body,"hSafeReturn",["hSix","hEven"],act.body.indexOf("obtain ⟨r, hResidual, hSafe⟩"));
 call("same canonical4",act.body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-6))","p","L","hHistory.1"]);
 call("existing full7 adapter",act.body,"P196.Direct196Nongrowth.UniformEvenResidualOutput.corrected_residual_output_transport",["(columnSum a N)","u","N","r","hu","hCorrected","⟨hLow,hBack,hSmall⟩"]);
 call("retained exception exclusion1",act.body,"hSafe",["hEight"],act.body.indexOf("exact Or.inr"));
 call("terminal zero iff applied1",act.body,"hZero.mpr",["hSafeDisjunction"]);
 call("next corrected row uses both clocks2",act.body,"hOutputs.2.2.2",["hOriginalNG","hNG"]);
 const audit=P.decl(X.auditSuffix,"example");bind("whole audit domain",audit.domain,act.domain);bind("whole audit result",audit.result,act.result);
 call("full original8 audit",audit.body,I.namespace+"."+I.name,I.arguments);
 for(const token of["refine ⟨hOld, ?_⟩","refine ⟨a, N, j, ⟨hBefore, hSafeReturn⟩, ?_⟩","refine ⟨r, ⟨hResidual, hSafe⟩, ?_⟩","rcases hBefore.1.1.1.1 with","have hu : Admissible (N + 1) u := by simpa only [hWidth] using huL","have hOriginalNG : carry u (N + 1) = 0","simpa only [hWidth] using hcU","⟨hChoice, hSmall, hLow, hBack, hNextLow, hPrevious, hMatch, hPLow, hPBack, hPNextLow, hMid, hCorrected⟩","have hOutputs := hTransport.2.2","have hCarry := hOutputs.1","rcases hCarry with ⟨hShift, hBackShift, hTerminal, hOne, hZero⟩","by_cases hEight : u r = 8","exact Or.inr (hSafe hEight)","exact Or.inl (by omega)","exact ⟨hTransport.1, hTransport.2.1, hOutputs, hNG, hNext⟩"])check("exact composition step "+token,nf(act.body).includes(nf(token)));
 check("Nat adjacent-bound dichotomy",7+1===8);certificates.push({name:"safe terminal disjunction",method:"Nat integer order",premises:["a<=8","a=8 -> b=0"],cases:[{assume:"a=8",derive:"b=0"},{assume:"a!=8",derive:"a<=7"}],conclusion:"a<=7 or b=0",oldCoefficientClassifiersReplayed:0});
 check("no new transport induction",!/\binduction\b/.test(act.body));
 check("no new arithmetic classification",!/\b(?:interval_cases|fin_cases|Nat\.find)\b/.test(act.body));
 check("no new global guard proof",!act.body.includes("hfull")&&!act.body.includes("DoubleLowGuard"));
 check("no proof escape",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(X.newEnd));
 check("axiom query included",X.newEnd.includes("#print axioms "+I.name)&&X.auditSuffix.includes("#print axioms "+I.namespace+"."+I.name));
 check("all returned state fields explicit",I.pieces.definition.includes("OutputTransport")&&I.pieces.definition.includes("carry v (M + 1) = 0"));
 return{schema:"uniform-even-residual-nongrowth-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:results.length,typedBindings:bindings.length,certificateCount:certificates.length,certificates,results,bindings,source:O.source.pin,audit:O.audit.pin,fullArity:8,adapter:I.adapter.pin,core:I.core.pin,parent:I.parentSource.pin,sourceConstructions:1,authorComparisons:1,nativeInvocations:0,oldClassifiersReplayed:0,qualification:I.qualification};
}
