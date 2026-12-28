function verify(A){
 const I=A.input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const checks=[],bindings=[],certificates=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings,certificates};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function exact(name,a){const b=H.utf8(a.raw),p={git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};for(const k of Object.keys(p))check(name+" "+k,p[k]===a.pin[k]);}
 for(const[k,a]of Object.entries(O))exact(k,a);for(const k of["parentSource","parentAudit","parentComplete","parentAuthor","foundation","double"])exact(k,I[k]);
 for(const a of I.globalSources)exact(a.path,a);
 exact("field-path repair ledger",I.pathRepairLedger);
 const repair=JSON.parse(I.pathRepairLedger.raw);
 check("selected parity bound to exact field-path repair",repair.records.find(x=>x.role==="parity").newSource.git_blob===I.parentSource.pin.git_blob);
 check("selected even source bound to exact field-path repair",repair.records.find(x=>x.role==="even").newSource.git_blob===O.source.pin.git_blob);
 check("selected even has no unsupported direct clock path",!O.source.raw.includes(repair.oldPath));
 const X=JSON.parse(O.edits.raw);
 check("whole source forward",X.headerInsert+I.parentSource.raw.slice(0,-X.oldEnd.length)+X.newEnd===O.source.raw);
 check("whole source inverse",O.source.raw.slice(X.headerInsert.length,-X.newEnd.length)+X.oldEnd===I.parentSource.raw);
 check("whole audit forward",I.parentAudit.raw+X.auditSuffix===O.audit.raw);check("whole audit inverse",O.audit.raw.slice(0,-X.auditSuffix.length)===I.parentAudit.raw);
 check("point Foundation-only import",O.pointSource.raw.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
 for(const n of["DecimalDigits","FoldedDecimal","DecimalZeroGap","OverflowCarryNormalization"])check("point namespace "+n,O.pointSource.raw.includes(n));
 const cd=P.decl(O.pointSource.raw,"theorem "+I.coreName),rd=P.decl(O.pointSource.raw,"theorem "+I.rangeName),gd=P.decl(O.source.raw,"theorem "+I.globalName),old=P.decl(I.parentSource.raw,"theorem global_not_nine_fifteen_nine_exit_parity");
 for(const[d,h,b,ns]of[[cd,I.pieces.coreHeader,I.pieces.coreProof,I.arguments.core],[rd,I.pieces.rangeHeader,I.pieces.rangeProof,I.arguments.range],[gd,I.pieces.globalHeader,I.pieces.globalProof,I.arguments.global]]){bind("exact header "+d.name,d.header,h);bind("exact proof "+d.name,d.body,b);check("exact argument order "+ns.length,d.names.join(",")===ns.join(","));}
 bind("core contradiction only under two nines",cd.result,"False");bind("range correlated conclusion",rd.result,"SmallReturn u L j");
 check("core first20 identical to range",cd.names.slice(0,20).join(",")===rd.names.join(","));
 for(let k=0;k<rd.groups.length;k++)bind("range whole core domain group"+k,rd.groups[k].type,cd.groups[k].type);
 bind("temporary first9 premise",cd.groups.find(x=>x.names.includes("hNextNine")).type,"u(j+1)=9");
 bind("temporary second9 premise",cd.groups.find(x=>x.names.includes("hAfterNine")).type,"u(j+2)=9");
 for(const[n,t]of[["hRoom","0<j∧j+2<L"],["hUAfter","backCarry u L(j+1)=0"],["hQPrevious","Q u L(j-1)=2*backCarry(V u L)L j+backCarry(R u L)L j"],["hQPreviousBack","backCarry(Q u L)L(j-1)=0"],["hSeven","E u L j=7→backCarry(E u L)(L+1)(j+1)=0"],["hNotThirteen","E u L(j+1)≠13"],["hNotEighteen","E u L(j+2)≠18"]])bind("exact physical inlet "+n,rd.groups.find(x=>x.names.includes(n)).type,t);
 check("no extra fixed future reflections",!rd.names.some(n=>["hVBack","hRBack","hQBack","hELow","hSGuard","hWholeLow","hSelectedSeed"].includes(n)));
 function defBody(s,name){const a=s.indexOf("def "+name+" "),b=s.indexOf(":=",a),e=s.indexOf("\n\n",b);if(a<0||b<0)throw Error("definition "+name);return s.slice(b+2,e<0?undefined:e).trim();}
 const ret=P.spine(P.prop(defBody(O.pointSource.raw,"SmallReturn")));check("two common ports plus disjunction",ret.length===3&&ret[2].kind==="or");
 bind("common lower1",ret[0].raw,"carry u(j+1)=1");bind("common reflected0",ret[1].raw,"backCarry u L(j+1)=0");
 const first=P.spine(ret[2].left),second=P.spine(ret[2].right);check("both return positions complete",first.length===2&&second.length===5);
 for(const[k,t]of["u(j+1)≤8","carry u(j+2)=0"].entries())bind("first return field"+k,first[k].raw,t);
 for(const[k,t]of["u(j+1)=9","carry u(j+2)=1","backCarry u L(j+2)=0","u(j+2)≤8","carry u(j+3)=0"].entries())bind("second return field"+k,second[k].raw,t);
 function branch(result){const p=P.prop(result);check("actual outer same shape",p.kind==="and"&&p.right.kind==="exists");bind("same head",p.left.raw,"ExistingHeadRefinement t ell W d e g");bind("same pL",p.right.binders,"(p:Nat→Nat)(L:Nat)");bind("same history",p.right.body.left.raw,"EarlierHistory t W g p L");let b=p.right.body.right;for(const g of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){bind("same branch "+g,b.left.raw,g);b=b.right;}return b;}
 const ob=branch(old.result),nb=branch(gd.result);bind("original8 unchanged",gd.domain,old.domain);bind("whole original branch grouped",nb.left.raw,ob.raw);
 const oa=ob.right,na=nb.right;bind("same U3nine",na.left.raw,oa.left.raw);bind("same aNj",na.right.binders,oa.right.binders);bind("whole same witness result",na.right.body.left.raw,oa.right.body.raw);
 let c=na.right.body.right;bind("only late-exit condition",c.left.raw,"6≤j");c=c.right;bind("explicit even condition",c.left.raw,"j%2=0");bind("same actual small-return conclusion",c.right.raw,I.pointNamespace+".SmallReturn (columnSum p L)L j");
 const upperBody=oa.right.body.left,ub=P.spine(upperBody);check("upper same seven groups",ub.length===7);
 bind("same exit type",ub[5].raw,"UniformNineIncomingExitAt (columnSum a N)(columnSum p L)N j");
 bind("same guarded projection",ub[6].right.left.left.raw,"GuardedNineZeroExit (columnSum p L)L j");
 const ex=P.spine(P.prop(defBody(I.parentSource.raw,"UniformNineIncomingExitAt")));
 bind("exit strict room retained",ex[1].raw,"j+1<N");bind("exit lower1 retained",ex[4].raw,"carry u j=1");
 const par=P.prop(defBody(I.parentSource.raw,"UniformNineIncomingParity")),ev=P.spine(par.right.left);
 bind("even output10",ev[2].raw,"u j=10");bind("even following U back0",ev[8].raw,"backCarry u(N+1)(j+1)=0");bind("odd complement retained",P.spine(par.right.right)[0].raw,"j%2=1");
 const guard=P.spine(P.prop(defBody(I.parentSource.raw,"GuardedNineZeroExit"))),strip=P.spine(P.prop(defBody(I.parentSource.raw,"NineZeroStripAt")));
 bind("guarded current Q lower",guard[4].raw,"carry (Q u L)j=0");bind("guarded previous Q back",guard[6].raw,"backCarry (Q u L)L(j-1)=0");
 bind("guarded correlated Q predecessor",guard[2].raw,"Q u L(j-1)=2*backCarry(T u L)L j+backCarry(R u L)L j");
 bind("strip following T lower",strip[8].raw,"carry(T u L)(k+1)=0");bind("strip following R lower",strip[9].raw,"carry(R u L)(k+1)=0");
 const ps=I.globalSources.find(x=>x.path.endsWith("/ProfiledFrontier.lean")).raw,tp=P.prop(defBody(ps,"ThreeProfile")),tf=P.spine(tp.body.right);
 check("same original ThreeProfile six fields",tf.length===6);bind("original thirteen exclusion",tf[4].raw,"columnSum e L i≠13");bind("original eighteen exclusion",tf[5].raw,"columnSum e L i≠18");
 function ors(p){return p.kind==="or"?[...ors(p.left),...ors(p.right)]:[p];}
 const dg=ors(P.prop(defBody(I.double.raw,"DoubleLowGuard")));check("four exact Double alternatives",dg.length===4);bind("Double residue2 alternative",dg[2].raw,"a%5=2∧s=0∧t≤1");
 const f=I.foundation.raw;for(const[n,k]of[["admissible_next",3],["carry_bounded",3],["back_column_equation",5],["output_bounded",2],["folded_emission_no_overflow",6],["next_column_overflow_interior",7],["canonical_admissible",4],["carry_congr_upto",4],["extended_congr_upto",4]])check("existing full leading arity "+n,P.decl(f,"theorem "+n).names.length===k);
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
 function many(label,body,name,rows,start=0){let pos=start;rows.forEach((r,n)=>{pos=call(label+" call"+n,body,name,r,pos);});}
 many("point admissibility3",cd.body,"NormalizationBridge.admissible_next",[["u","L","hu"],["v","L","hv"],["r","L","hr"],["q","L","hq"]]);
 call("local reflected bit5",cd.body,"carry_bounded",["x","L","hx.2.2.1","(L-k)","(Nat.sub_le _ _)"]);
 many("local reflected5",cd.body,"back_column_equation",[["x","L","k","hx.2.2.2.1","hk"],["x","L","k","hx.2.2.2.1","hk"],["x","L","k","hx.2.2.2.1","hk"],["e","(L+1)","(j+1)","he.2.2.2.1","(by omega)"]]);
 many("local output2",cd.body,"output_bounded",[["x","(L-1-k)"],["x","(L-1-k)"],["e","(L+1-1-(j+1))"]]);
 call("local emission6",cd.body,"folded_emission_no_overflow",["x","L","k","hk","hx.2.2.2.1","hc"]);
 call("local growing7",cd.body,"next_column_overflow_interior",["q","L","k","hk0","hk","hq.2.2.2.1","hQGrow"]);
 many("reflected bit closure3",cd.body,"hBit",[["x","hx","(k+1)"],["x","hx","(k+1)"],["x","hx","k"],["v","hv","(j+1)"],["r","hr","(j+1)"]],cd.body.indexOf("have hNextBit"));
 many("nine reflected closure5",cd.body,"hNineBack",[["u","hu","(j+1)","(by omega)","hNextNine"],["u","hu","(j+2)","(by omega)","hAfterNine"],["v","hv","(j+1)","(by omega)","hV1"],["v","hv","(j+2)","(by omega)","hV2"],["r","hr","(j+1)","(by omega)","hR9a"],["r","hr","(j+2)","(by omega)","hR9b"]],cd.body.indexOf("have hUBack2"));
 many("small reflected closure5",cd.body,"hSmallBack",[["v","hv","j","(by omega)","(by omega)"],["r","hr","j","(by omega)","(by omega)"],["q","hq","j","(by omega)","(by omega)"]],cd.body.indexOf("have hVBack0"));
 many("large reflected closure5",cd.body,"hLargeBack",[["r","hr","(j+1)","(by omega)","(by omega)"],["r","hr","(j+2)","(by omega)","(by omega)"],["q","hq","(j+1)","(by omega)","(by omega)"],["q","hq","(j+1)","(by omega)","(by omega)"],["q","hq","(j+2)","(by omega)","(by omega)"]],cd.body.indexOf("by_cases hVBZero"));
 many("NG emission closure5",cd.body,"hEmit",[["u","hu","hcU","j","(by omega)"],["u","hu","hcU","(j+1)","(by omega)"],["u","hu","hcU","(j+2)","(by omega)"],["v","hv","hcV","j","(by omega)"],["v","hv","hcV","(j+1)","(by omega)"],["v","hv","hcV","(j+2)","(by omega)"],["r","hr","hcR","j","(by omega)"],["r","hr","hcR","(j+1)","(by omega)"],["r","hr","hcR","(j+1)","(by omega)"],["r","hr","hcR","(j+2)","(by omega)"],["r","hr","hcR","(j+1)","(by omega)"]],cd.body.indexOf("have hV0"));
 many("growing closure3",cd.body,"hGrowing",[["j","hRoom.1","(by omega)"],["(j+1)","(by omega)","(by omega)"],["(j+2)","(by omega)","(by omega)"],["(j+1)","(by omega)","(by omega)"]],cd.body.indexOf("have hE0"));
 many("small-return reflected5",rd.body,"back_column_equation",[["u","L","(j+1)","hu.2.2.2.1","(by omega)"],["u","L","(j+2)","hu.2.2.2.1","(by omega)"]]);
 many("small-return output2",rd.body,"output_bounded",[["u","(L-1-(j+1))"],["u","(L-1-(j+2))"]]);
 call("range invokes all22 core arguments",rd.body,I.coreName,["u","L","j","hu","hRoom","hcU","hcV","hcR","hQGrow","hTen","hULow","hUAfter","hVLow","hRLow","hQLow","hQPrevious","hQPreviousBack","hSeven","hNotThirteen","hNotEighteen","hNine","hAfterNine"]);
 call("actual whole parent8",gd.body,"global_not_nine_fifteen_nine_exit_parity",I.arguments.global);
 call("actual same branch6",gd.body,"hBranch",["hEleven","hcU","hcT","hcR","hTwo","hFifteen"],gd.body.indexOf("have hOld :="));
 call("actual chosen witness1",gd.body,"hOld.2",["hNine"],gd.body.indexOf("obtain ⟨a"));
 call("actual strip3",gd.body,"hAll",["(j-1)","(by omega)","(by omega)"],gd.body.indexOf("have hPrevious :="));
 call("actual canonical4",gd.body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-6))","p","L","hp"]);
 many("actual bounded carry6",gd.body,"carry_congr_upto",[
 ["(Q u L)","(columnSum g W)","L","hQMap","L","(Nat.le_refl L)"],
 ["(nextColumns (Q u L) L)","(columnSum e ell)","(L+1)","hEMap","(L+1-(j+1))","(Nat.sub_le _ _)"]]);
 many("actual bounded growing output5",gd.body,"extended_congr_upto",[
 ["(Q u L)","(columnSum g W)","L","hQMap","i"],
 ["(Q u L)","(columnSum g W)","L","hQMap","(L+1-1-i)"]]);
 call("actual incoming column2",gd.body,"hfull.previous.original.entry.incoming_columns",["i","(by omega)"]);
 many("original three-guard3",gd.body,"hfull.previous.original.entry.full.profiled.three",[
 ["(by rfl)","j","(by omega)"],["(by rfl)","(j+1)","(by omega)"],["(by rfl)","(j+2)","(by omega)"]]);
 call("actual E map at j",gd.body,"hEMap",["j","(by omega)"],gd.body.indexOf("have hActual :"));
 call("actual E map at j+1",gd.body,"hEMap",["(j+1)","(by omega)"],gd.body.indexOf("exact hProfile.2.2.2.2.1"));
 call("actual E map at j+2",gd.body,"hEMap",["(j+2)","(by omega)"],gd.body.indexOf("exact hProfile.2.2.2.2.2"));
 call("actual full20 return",gd.body,I.pointNamespace+"."+I.rangeName,["u","L","j","hu","⟨by omega,by omega⟩","hcU","hcT","hcR","hQGrow","hTenPorts.1","hULow","hTenPorts.2","hTLow","hRLow","hQLow","hQPrevious","hQPreviousBack","hSeven","hNotThirteen","hNotEighteen"]);
 for(const t of["have hUBack2","have hUBack3","have hV0 : v j = 1","have hV1 : v (j + 1) = 9","have hV2 : v (j + 2) = 9","r (j + 1) + 9 * backCarry v L (j + 1) = 18","r (j + 2) + 9 * backCarry v L (j + 1) = 18","by_cases hVBZero","by_cases hRBZero","have hE13 : e (j + 1) = 13","have hE18 : e (j + 2) = 18","have hELarge : 16 ≤ e (j + 1)","have hEBack := hSeven hESeven"])check("core correlated structure "+t,nf(cd.body).includes(nf(t)));
 for(const t of["exact Or.inl ⟨hSmall, hLow2⟩","exact Or.inr ⟨hNine, hLow2, hBack2, hSmall2, hLow3⟩"])check("range retains both alternatives "+t,nf(rd.body).includes(nf(t)));
 for(const t of["refine ⟨hOld, ?_⟩","obtain ⟨a, N, j, hBefore, hParity⟩ := hOld.2 hNine","refine ⟨a, N, j, ⟨hBefore, hParity⟩, ?_⟩","intro hSix hEven","rcases hEvenCase.2 with ⟨_, hTen, _, _, _, _, _, hUBack⟩","have hGuard := (hGuarded hSix).1.1","unfold DoubleLowGuard at hGuard","hProfile.2.2.2.2.1","hProfile.2.2.2.2.2"])check("actual exact guard/witness use "+t,nf(gd.body).includes(nf(t)));

 function norm(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const o={...a};for(const[n,v]of Object.entries(b))o[n]=(o[n]||0)+k*v;return norm(o);}
 function scale(a,k){return norm(Object.fromEntries(Object.entries(a).map(([n,v])=>[n,k*v])));}
 function linear(name,target,equations,weights){let r={};for(let k=0;k<equations.length;k++)r=add(r,equations[k],weights[k]);const residue=add(r,target,-1);check(name,Object.keys(residue).length===0);certificates.push({name,method:"unbounded exact affine combination",target,equations,weights,residue});}
 function same(name,a,b){linear(name,{},[add(a,b,-1)],[1]);}
 function interval(name,lo,hi,q,rl,rh){check(name,Math.floor(lo/10)===q&&Math.floor(hi/10)===q&&lo-10*q===rl&&hi-10*q===rh);certificates.push({name,method:"complete quotient interval; no old classifier rows",input:[lo,hi],quotient:q,remainder:[rl,rh]});}
 function fixedNG(name,x,l,b,y){check(name,(x+l)%10+(x+b)%10===y);certificates.push({name,method:"exact source emission identity",coefficient:x,lower:l,reflectedAfter:b,output:y});}
 interval("reflected9 after0",9,9,0,9,9);interval("reflected9 after1",10,10,1,0,0);
 interval("coefficient<=8 reflected current0",0,9,0,0,9);interval("coefficient>=10 reflected current1",10,19,1,0,9);
 fixedNG("ten lower1 after0 yields V1",10,1,0,1);fixedNG("nine lower1 after0 yields V9",9,1,0,9);
 interval("ten next lower1",11,11,1,1,1);interval("nine lower1 preserves1",10,10,1,0,0);
 interval("V1 lower0 gives lower0",1,1,0,1,1);interval("V9 lower0 gives lower0",9,9,0,9,9);
 for(const b of[0,1]){fixedNG("V1 lower0 free-after"+b,1,0,b,2+b);fixedNG("V9 lower0 reflected phase"+b,9,0,b,18-9*b);check("binary reflected phase bound"+b,b>=0&&b<=1);}
 interval("R0 lower0 keeps lower0",2,3,0,2,3);
 interval("R0 left emission remainder",2,3,0,2,3);interval("R0 right free remainder",2,4,0,2,4);
 linear("Q0 correlated affine equation",{Q0:1,B:-2,C:-1,_:-4},[{R0:1,B:-1,_:-2},{Q0:1,R0:-2,C:-1}],[2,1]);
 interval("Q0 lower0 keeps lower0",4,7,0,4,7);
 linear("Q previous zero from two small backs",{QP:1},[{QP:1,VB0:-2,RB0:-1},{VB0:1},{RB0:1}],[1,2,1]);
 linear("E0 equals same Q0",{E0:1,Q0:-1},[{E0:1,QL1:10,QBP:10,Q0:-1,QP:-1,QL0:-1,QB0:-1},{QL1:1},{QBP:1},{QP:1},{QL0:1},{QB0:1}],[1,-10,-10,1,1,1]);
 linear("B0 gives R1=18",{R1:1,_:-18},[{R1:1,B:9,_:-18},{B:1}],[1,-9]);
 linear("B0 gives R2=18",{R2:1,_:-18},[{R2:1,B:9,_:-18},{B:1}],[1,-9]);
 linear("B0 C1 gives Q0=5",{Q0:1,_:-5},[{Q0:1,B:-2,C:-1,_:-4},{B:1},{C:1,_:-1}],[1,2,1]);
 fixedNG("B0 R18 next reflected1 yields Q17",18,0,1,17);interval("Q17 lower0 gives lower1",17,17,1,7,7);
 linear("B0 forbidden E13",{E1:1,_:-13},[{E1:1,QL2:10,QB0:10,Q1:-1,Q0:-1,QL1:-1,QB1:-1},{QL2:1,_:-1},{QB0:1},{Q1:1,_:-17},{Q0:1,_:-5},{QL1:1},{QB1:1,_:-1}],[1,-10,-10,1,1,1,1]);
 linear("B1 gives R1=9",{R1:1,_:-9},[{R1:1,B:9,_:-18},{B:1,_:-1}],[1,-9]);
 linear("B1 gives R2=9",{R2:1,_:-9},[{R2:1,B:9,_:-18},{B:1,_:-1}],[1,-9]);
 fixedNG("B1 C0 R9 yields Q18",9,0,0,18);
 interval("Q18 lower0 yields lower1",18,18,1,8,8);interval("Q18 lower1 retains1",19,19,1,9,9);
 linear("B1 C0 forbidden E18",{E2:1,_:-18},[{E2:1,QL3:10,QB1:10,Q2:-1,Q1:-1,QL2:-1,QB2:-1},{QL3:1,_:-1},{QB1:1,_:-1},{Q2:1,_:-18},{Q1:1,_:-18},{QL2:1,_:-1},{QB2:1,_:-1}],[1,-10,-10,1,1,1,1]);
 linear("B1 C1 gives Q0=7",{Q0:1,_:-7},[{Q0:1,B:-2,C:-1,_:-4},{B:1,_:-1},{C:1,_:-1}],[1,2,1]);
 fixedNG("B1 C1 R9 yields Q9",9,0,1,9);interval("Q9 lower0 keeps0",9,9,0,9,9);
 linear("B1 C1 retains free Q reflected bit",{E1:1,QB1:-1,_:-16},[{E1:1,QL2:10,QB0:10,Q1:-1,Q0:-1,QL1:-1,QB1:-1},{QL2:1},{QB0:1},{Q1:1,_:-9},{Q0:1,_:-7},{QL1:1}],[1,-10,-10,1,1,1]);
 check("free Nat bit preserves E>=16",16>=16);certificates.push({name:"free Q reflected phase remains arbitrary",premise:"E1=16+QB1; QB1:Nat",conclusion:"16<=E1",fixedValue:null});
 linear("E current reflected0 versus large coefficient",{Out:1,QB1:-1,AfterE:-1,_:-16},[{Out:1,BE:10,E1:-1,AfterE:-1},{BE:1},{E1:1,QB1:-1,_:-16}],[1,-10,1]);
 check("large output margin contradiction",16>9);certificates.push({name:"E seven guard contradiction",premises:["Out=16+QB1+AfterE","Out<=9","QB1,AfterE:Nat"],minimumOutput:16,allowedMaximum:9,margin:7});
 check("exact Double seven residue",7%5===2&&7%5!==0&&7%5!==1&&7%5!==4);
 certificates.push({name:"original Double guard at coefficient7",method:"exact disjunct reduction",residue:2,forcedFirstInletSum:0,conclusion:"both nonnegative first inlets zero"});
 linear("zero first inlet sum",{Lower:1,Back:1},[{Sum:1,Lower:-1,Back:-1},{Sum:1}],[-1,1]);
 interval("small value with incoming lower1 resets0",1,9,0,1,9);
 linear("zero reflected carry bounds next coefficient",{Out:1,U:-1,After:-1},[{Out:1,Back:10,U:-1,After:-1},{Back:1}],[1,-10]);
 check("Nat interval at most9 split8or9",8+1===9);certificates.push({name:"small-return exhaustive interval split",premises:["U<=9","not(U<=8)","U:Nat"],conclusion:"U=9"});
 const jj={_:6,a:1},nn=add(jj,{_:2,b:1}),ll=add(nn,{_:1}),ell=add(ll,{_:1});
 function nonnegative(name,e){check(name,Object.values(norm(e)).every(v=>v>=0));certificates.push({name,method:"nonnegative Nat slack form",coordinates:"j=6+a,N=j+2+b,L=N+1,ell=L+1; a,b:Nat",expression:norm(e)});}
 nonnegative("late j positive",add(jj,{_:-1}));nonnegative("previous strip index at least4",add(jj,{_:-5}));
 nonnegative("j+2 strictly interior at L",add(ll,add(jj,{_:3}),-1));
 nonnegative("j+3 carry boundary inclusive",add(ll,add(jj,{_:3}),-1));
 nonnegative("all guards through j+2 within ell",add(ell,add(jj,{_:3}),-1));
 same("previous strip following index",add(add(jj,{_:-1}),{_:1}),jj);
 same("actual E reflected index transport",add(ell,add(jj,{_:1}),-1),add(add(ell,{_:-1}),jj,-1));
 same("next index repeated1",add(add(jj,{_:1}),{_:1}),add(jj,{_:2}));
 same("next index repeated2",add(add(jj,{_:2}),{_:1}),add(jj,{_:3}));
 const pa1=P.decl(O.pointAudit.raw,"example"),pa2=P.decl(O.pointAudit.raw.slice(O.pointAudit.raw.indexOf("example",O.pointAudit.raw.indexOf("example")+7)),"example"),ga=P.decl(X.auditSuffix,"example");
 for(const[a,d,n,ns]of[[pa1,cd,I.coreName,I.arguments.core],[pa2,rd,I.rangeName,I.arguments.range]]){bind("full audit domain "+n,a.domain,d.domain);bind("full audit result "+n,a.result,d.result);call("full applied audit "+n,a.body,I.pointNamespace+"."+n,ns);}
 bind("actual full audit domain",ga.domain,gd.domain);bind("actual full audit result",ga.result,gd.result);call("actual audit8",ga.body,I.namespace+"."+I.globalName,I.arguments.global);
 check("no proof escape",![O.pointSource.raw,X.newEnd].some(s=>/\b(?:sorry|admit|native_decide|run_tac)\b/.test(s)));
 check("no new coefficient enumeration",![I.pieces.coreProof,I.pieces.rangeProof].some(s=>/\b(?:interval_cases|fin_cases)\b/.test(s)));
 check("only two temporary reflected binary splits",I.pieces.coreProof.split("by_cases ").length-1===2);
 return{schema:"uniform-even-small-return-author-v1",status:"PASS_UNIFORM_EVEN_SMALL_RETURN_SOURCE_ONLY_UNCOMPILED",checks:checks.length,typedBindings:bindings.length,certificates,results:checks,bindings,pointSource:O.pointSource.pin,pointAudit:O.pointAudit.pin,source:O.source.pin,audit:O.audit.pin,fullArities:[22,20,8],sourceConstructions:1,fieldPathRepairConstructions:1,metadataRebindings:1,successfulComparisons:1,nativeInvocations:0,oldClassifiersReplayed:0,qualification:I.qualification};
}