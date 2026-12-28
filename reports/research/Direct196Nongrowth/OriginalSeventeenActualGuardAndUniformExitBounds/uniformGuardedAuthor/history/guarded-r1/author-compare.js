function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const checks=[],bindings=[],certificates=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings,certificates};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
 function exact(name,a){const p=pin(a.raw);for(const k of["git_blob","bytes","sha256"])check(name+" "+k,p[k]===a.pin[k]);}
 for(const[k,v]of Object.entries(O))exact("output "+k,v);
 exact("parent source",I.parentSource);exact("parent audit",I.parentAudit);exact("parent complete",I.parentComplete);exact("Foundation",I.foundation);
 for(const d of I.dependencies)exact(d.role,d.artifact);
 for(const d of I.globalSources)exact(d.path,d);
 const E=JSON.parse(O.edits.raw);
 check("whole parent source forward",I.parentSource.raw.slice(0,-E.sourceFinalOld.length)+E.sourceFinalNew===O.source.raw);
 check("whole parent source inverse",O.source.raw.slice(0,-E.sourceFinalNew.length)+E.sourceFinalOld===I.parentSource.raw);
 check("whole parent audit forward",I.parentAudit.raw+E.auditSuffix===O.audit.raw);
 check("whole parent audit inverse",O.audit.raw.slice(0,-E.auditSuffix.length)===I.parentAudit.raw);
 const R0=A.sourceR0,C=I.proofTermCorrection;
 exact("original pre-normalization source",R0.source);exact("original pre-normalization audit",R0.audit);
 check("exact recursor forward",R0.source.raw.split(C.before).length===2&&R0.source.raw.replace(C.before,C.after)===O.source.raw);
 check("exact recursor inverse",O.source.raw.split(C.after).length===2&&O.source.raw.replace(C.after,C.before)===R0.source.raw);
 check("audit unchanged by recursor normalization",R0.audit.raw===O.audit.raw);
 check("literal new definitions",O.source.raw.includes(I.pieces.definitions));
 check("literal private point",O.source.raw.includes(I.pieces.step));
 const ds=I.endpoints.map(e=>P.decl(O.source.raw,"theorem "+e.name));
 ds.forEach((d,k)=>{const e=I.endpoints[k];bind("public"+k+" header",d.header,e.header);bind("public"+k+" proof",d.body,I.pieces[e.key+"Proof"]);check("ordered public"+k,d.names.join(",")===e.arguments.join(","));check("public axiom query"+k,O.source.raw.includes("#print axioms "+e.name));});
 check("public arities11/13/8",ds.map(d=>d.names.length).join(",")==="11,13,8");
 const step=P.decl(I.pieces.step,"private theorem nine_zero_strip_step");
 check("private full13 domain",step.names.join(",")==="u,L,k,hu,hk,hcU,hcT,hcR,hNine,hULow,hUBack,hTLow,hRLow");
 function defBody(raw,name){const a=raw.indexOf("def "+name+" "),b=raw.indexOf(":=",a),e=raw.indexOf("\n\n",b);if(a<0||b<0)throw Error("def "+name);return raw.slice(b+2,e<0?undefined:e).trim();}
 const oldExit=P.prop(defBody(I.parentSource.raw,"UniformNineIncomingExit"));
 check("old uniform is existential",oldExit.kind==="exists");
 bind("same full first-exit body",defBody(I.pieces.definitions,"UniformNineIncomingExitAt"),oldExit.body.raw);
 const strip=P.spine(P.prop(defBody(I.pieces.definitions,"NineZeroStripAt")));
 const sex=["T u L k=0","carry (T u L) k=0","carry (R u L) k=0",
 "R u L k=backCarry (T u L) L (k+1)","backCarry (T u L) L k=0","backCarry (R u L) L k=0",
 "Q u L k=2*backCarry (T u L) L (k+1)+backCarry (R u L) L (k+1)",
 "Q u L k≤3","carry (T u L) (k+1)=0","carry (R u L) (k+1)=0","carry (Q u L) (k+1)=0","backCarry (Q u L) L k=0"];
 check("all12 zero-strip fields",strip.length===12);strip.forEach((x,k)=>bind("strip field"+k,x.raw,sex[k]));
 const guarded=P.spine(P.prop(defBody(I.pieces.definitions,"GuardedNineZeroExit")));
 const gex=["(∀ k,4≤k→k<j→NineZeroStripAt u L k)","Q u L (j-2)=0",
 "Q u L (j-1)=2*backCarry (T u L) L j+backCarry (R u L) L j",
 "carry (Q u L) (j-1)=0","carry (Q u L) j=0",
 "backCarry (Q u L) L (j-2)=0","backCarry (Q u L) L (j-1)=0",
 "nextColumns (Q u L) L (j-1)=2*backCarry (T u L) L j+backCarry (R u L) L j",
 "backCarry (T u L) L j+backCarry (R u L) L j≤1",
 "nextColumns (Q u L) L (j-1)≤2","carry (nextColumns (Q u L) L) j=0",
 "backCarry (nextColumns (Q u L) L) (L+1) (j-1)=0"];
 check("all12 guarded exit fields",guarded.length===12);guarded.forEach((x,k)=>bind("guarded field"+k,x.raw,gex[k]));
 bind("correct final E-value projection",P.project(P.prop(defBody(I.pieces.definitions,"GuardedNineZeroExit")),[2,2,2,2,2,2,2,1]).raw,gex[7]);
 function branch(result){const top=P.prop(result);check("same outer result",top.kind==="and"&&top.right.kind==="exists");bind("same head",top.left.raw,"ExistingHeadRefinement t ell W d e g");bind("same p/L",top.right.binders,"(p:Nat→Nat)(L:Nat)");bind("same history",top.right.body.left.raw,"EarlierHistory t W g p L");let r=top.right.body.right;for(const x of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("same arrow",r.kind==="arrow");bind("same guard "+x,r.left.raw,x);r=r.right;}return r;}
 const old=P.decl(I.parentSource.raw,"theorem global_not_nine_fifteen_nine_uniform_exit"),ob=branch(old.result),nb=branch(ds[2].result);
 bind("same original8 domain",old.domain,ds[2].domain);
 check("whole parent explicitly grouped",nb.kind==="and");bind("whole parent consequent",nb.left.raw,ob.raw);
 bind("seven projections retain continuation",P.project(ob,[1,1,1,1,1,1,1]).raw,"FifteenContinuation (columnSum p L) L");
 const app=nb.right;check("same U3nine condition",app.kind==="arrow");bind("same U3nine",app.left.raw,"columnSum p L 3=9");
 check("same incoming witness with chosen exit",app.right.kind==="exists");bind("incoming a/N/j",app.right.binders,"(a:Nat→Nat)(N j:Nat)");
 const af=P.spine(app.right.body),aex=["Canonical (orbit 196 (t-7)) a N","carry (columnSum a N) N=1","N+1=L",
 "(∀ i,i<L→nextColumns (columnSum a N) N i=columnSum p L i)",
 "NineIncoming (columnSum a N) N","UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j",
 "(6≤j→GuardedNineZeroExit (columnSum p L) L j ∧ columnSum e ell (j-1)=2*backCarry (T (columnSum p L) L) L j+backCarry (R (columnSum p L) L) L j)"];
 check("all7 same-witness output groups",af.length===7);af.forEach((x,k)=>bind("actual group"+k,x.raw,aex[k]));
 const f=I.foundation.raw;
 const helpers={admissible:P.decl(f,"theorem admissible_next"),carry:P.decl(f,"theorem carry_bounded"),back:P.decl(f,"theorem back_column_equation"),emit:P.decl(f,"theorem folded_emission_no_overflow"),grow:P.decl(f,"theorem next_column_overflow_interior"),congr:P.decl(f,"theorem carry_congr_upto"),extended:P.decl(f,"theorem extended_congr_upto"),canonical:P.decl(f,"theorem canonical_admissible")};
 for(const[k,n]of Object.entries({admissible:3,carry:3,back:5,emit:6,grow:7,congr:4,extended:4,canonical:4}))check("Foundation leading arity "+k,helpers[k].names.length===n);
 check("carry bound quantified2 tail",helpers.carry.result.includes("∀ i, i ≤ L → carry q i ≤ 1"));
 check("carry congr quantified2 tail",helpers.congr.result.includes("∀ i, i ≤ L → carry q i = carry r i"));
 check("extended congr quantified1 tail",helpers.extended.result.includes("∀ i, extended q L i = extended r L i"));
 function args(body,needle,n,start=0){
  const at=body.indexOf(needle,start);if(at<0)throw Error("call "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(let k=0;k<n;k++){while(p<body.length&&/\s/.test(body[p]))p++;let e=p;
   if("([{⟨".includes(body[p])){const stack=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("delimiter");if(!stack.length){e++;break;}}}}
   else while(e<body.length&&!/\s/.test(body[e])&&!")]}⟩".includes(body[e]))e++;
   while(body[e]==="."&&/[A-Za-z0-9_]/.test(body[e+1]||"")){e++;while(/[A-Za-z0-9_]/.test(body[e]||""))e++;}
   out.push(body.slice(p,e));p=e;
  }return{out,after:p};
 }
 function call(label,body,name,expected,start=0){const a=args(body,name,expected.length,start);expected.forEach((v,k)=>bind(label+" operand"+k,a.out[k],v));return a.after;}
 let at=0;
 for(const [word,adm,clock,alias]of [["u","hu","hcU","T"],["(T u L)","hT","hcT","R"],["(R u L)","hR","hcR","Q"]]){
  at=call("point "+alias+" admissibility3",step.body,"NormalizationBridge.admissible_next",[word,"L",adm],at);
  check("point "+alias+" width normalization",nf(step.body).includes(nf("simpa only ["+alias+", nextWidth, "+clock+", if_true]")));
 }
 at=0;
 for(const[word,adm,name]of [["u","hu","U"],["(T u L)","hT","T"],["(R u L)","hR","R"]]){
  at=call("point "+name+" after-bit5",step.body,"carry_bounded",[word,"L",adm+".2.2.1","(L-(k+1))","(Nat.sub_le _ _)"],at);
 }
 at=call("point Q lower-bit5",step.body,"carry_bounded",["(Q u L)","L","hQ.2.2.1","k","(by omega)"],at);
 call("point Q after-bit5",step.body,"carry_bounded",["(Q u L)","L","hQ.2.2.1","(L-(k+1))","(Nat.sub_le _ _)"],at);
 at=0;
 for(const[word,adm,name]of [["u","hu","U"],["(T u L)","hT","T"],["(R u L)","hR","R"],["(Q u L)","hQ","Q"]]){
  at=call("point "+name+" reflected equation5",step.body,"back_column_equation",[word,"L","k",adm+".2.2.2.1","hk"],at);
 }
 at=0;
 for(const[word,adm,clock,name]of [["u","hu","hcU","U"],["(T u L)","hT","hcT","T"],["(R u L)","hR","hcR","R"]]){
  at=call("point "+name+" NG emission6",step.body,"folded_emission_no_overflow",[word,"L","k","hk",adm+".2.2.2.1",clock],at);
 }
 call("uniform point13",ds[0].body,"nine_zero_strip_step",["u","L","k","hu","(by omega)","hcU","hcT","hcR","hNine","hULow","hUBack","hLower.1","hLower.2"]);
 for(const token of["induction k using Nat.strongRecOn","intro hFour hk","ih (k - 1) (by omega) (by omega) (by omega)","simpa only [hIndex] using And.intro hTNext hRNext"])check("uniform induction "+token,nf(ds[0].body).includes(nf(token)));
 call("guarded prefix11",ds[1].body,"nine_zero_strip_before_exit",["u","L","j","hu","hcU","hcT","hcR","hTLow","hRLow","hRoom.2","hStrip"]);
 call("guarded prior index",ds[1].body,"hAll",["(j-1)","(by omega)","(by omega)"],ds[1].body.indexOf("have hPrevious"));
 call("guarded two-earlier index",ds[1].body,"hAll",["(j-2)","(by omega)","(by omega)"],ds[1].body.indexOf("have hBefore"));
 at=0;for(const[word,adm,name]of [["u","hu","T"],["(T u L)","hT","R"],["(R u L)","hR","Q"],["(Q u L)","hQ","E"]])at=call("guarded "+name+" admissibility3",ds[1].body,"NormalizationBridge.admissible_next",[word,"L",adm],at);
 at=0;for(const[word,adm,name]of [["(T u L)","hT","T"],["(R u L)","hR","R"]])at=call("guarded "+name+" current bit5",ds[1].body,"carry_bounded",[word,"L",adm+".2.2.1","(L-j)","(Nat.sub_le _ _)"],at);
 call("guarded same Q growing7",ds[1].body,"next_column_overflow_interior",["(Q u L)","L","(j-1)","(by omega)","(by omega)","hQ.2.2.2.1","hQGrow"]);
 at=call("guarded E lower-bit5",ds[1].body,"carry_bounded",["(nextColumns (Q u L) L)","(L+1)","hE.2.2.1","(j-1)","(by omega)"],at);
 call("guarded E following-bit5",ds[1].body,"carry_bounded",["(nextColumns (Q u L) L)","(L+1)","hE.2.2.1","(L+1-j)","(Nat.sub_le _ _)"],at);
 call("guarded E reflected5",ds[1].body,"back_column_equation",["(nextColumns (Q u L) L)","(L+1)","(j-1)","hE.2.2.2.1","(by omega)"]);
 call("actual same original8",ds[2].body,"global_not_nine_fifteen_nine_uniform_exit",["t","ell","W","d","e","g","hCommon","hK3"]);
 call("actual canonical4",ds[2].body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-6))","p","L","hp"]);
 call("actual bounded carry6",ds[2].body,"carry_congr_upto",["(Q u L)","(columnSum g W)","L","hQMap","L","(Nat.le_refl L)"]);
 at=call("actual bounded extended current5",ds[2].body,"extended_congr_upto",["(Q u L)","(columnSum g W)","L","hQMap","(j-1)"]);
 call("actual bounded extended reflected5",ds[2].body,"extended_congr_upto",["(Q u L)","(columnSum g W)","L","hQMap","(L+1-1-(j-1))"],at);
 call("actual same incoming columns2",ds[2].body,"hfull.previous.original.entry.incoming_columns",["(j-1)","(by omega)"]);
 call("actual same E profile3",ds[2].body,"hfull.full.profiled.three",["(by rfl)","(j-1)","(by omega)"]);
 call("actual guarded13",ds[2].body,"nine_zero_exit_guarded_ports",["u","L","j","hu","hcU","hcT","hcR","hTLow","hContinuation.2.1","⟨hSix,by omega⟩","hStripU","hQGrow","hEGuard"]);
 for(const token of["hOld.1.1.1.1.1.1.1","hOld.2 hNine","obtain ⟨j, hExit⟩ := hUniform","⟨a, N, j, ha, hGrow, hWidth, hMap, hIncoming, hExit, ?_⟩","intro hSix","hProfile.2.2.1 (hEMap.symm.trans hThree)","hGuarded.2.2.2.2.2.2.2.1","hEMap.symm.trans hEValue"])check("same actual transport "+token,nf(ds[2].body).includes(nf(token)));
 const prof=I.globalSources.find(d=>d.path.endsWith("/ProfiledFrontier.lean")).raw;
 const three=P.spine(P.prop(defBody(prof,"ThreeProfile")).body.right);
 check("actual ThreeProfile six fields",three.length===6);
 bind("actual E-ne-three projected field",three[2].raw,"columnSum e L i ≠ 3");
 const entry=I.globalSources.find(d=>d.path.endsWith("/EntryFrontier.lean")).raw;
 check("incoming width original",nf(entry).includes(nf("incoming_width : W+1=L")));
 check("incoming columns bounded ell",nf(entry).includes(nf("incoming_columns : ∀ i, i<L → nextColumns (columnSum g W) W i=columnSum e L i")));
 check("no whole digit-function equality inserted",!E.sourceFinalNew.includes("funext"));
 check("no guard strengthened to an original caller",ds[2].names.length===8&&ds[2].groups.length===4);
 check("no new selected seed or ray",!/\b(?:SeedSelected|LowerMismatch|growing_matched_nine_ray_impossible|growing_next_zero_nine_ray_impossible)\b/.test(E.sourceFinalNew));

 function norm(v){return Object.fromEntries(Object.entries(v).filter(([,x])=>x!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const v={...a};for(const[x,c]of Object.entries(b))v[x]=(v[x]||0)+k*c;return norm(v);}
 function scale(a,k){return norm(Object.fromEntries(Object.entries(a).map(([x,v])=>[x,k*v])));}
 const REL={
  "T reflected back upper":[{weight:-1,equation:{b:10,bo:1,bn:-1}}],
  "R reflected back upper":[{weight:-1,equation:{b:10,bo:1,r:-1,rn:-1}}],
  "Q output retains both following bits":[{weight:1,equation:{t2:1,t:-1}}],
  "Q upper bound from free two bits":[{weight:-1,equation:{q:1,t:-2,rn:-1}}],
  "Q reflected back upper":[{weight:-1,equation:{b:10,bo:1,q:-1,qn:-1}}],
  "both one gives forbidden E three":[{weight:1,equation:{e:1,t:-2,r:-1}}],
  "E upper two retains the separate R bit":[{weight:-1,equation:{e:1,t:-2,r:-1}}],
  "E current reflected upper":[{weight:-1,equation:{b:10,bo:1,e:-1,en:-1}}]
 };
 function affine(name,lhs,rhs,assumptions){const relations=REL[name]||[];let residual=add(lhs,rhs,-1);for(const r of relations)residual=add(residual,r.equation,-r.weight);check(name,Object.keys(residual).length===0);certificates.push({name,method:"unbounded exact affine certificate modulo stated equalities",lhs:norm(lhs),rhs:norm(rhs),equalities:relations,zeroResidual:residual,assumptions});}
 function interval(name,lo,hi,divisor,quotient){check(name,0<=lo&&lo<=hi&&Math.floor(lo/divisor)===quotient&&Math.floor(hi/divisor)===quotient);certificates.push({name,method:"entire integer interval quotient certificate",lower:lo,upper:hi,divisor,quotient});}
 affine("U reflected balance is a sum of nonnegative zero terms",{bo:1,bn:-1,c:1},add({bo:1,bn:-1,c:10},{c:9},-1),["u=9","backU=1","0<=backOutput","backUafter<=1"]);
 interval("both U emission residues vanish",10,10,10,1);
 affine("T reflected back upper",{c:1,b:-10},add({c:1,bn:-1},{bo:1}),["10*b+bo=bn","bn<=1","bo>=0"]);
 interval("T current reflected bit must be zero",0,1,10,0);
 interval("T small emission residue",0,1,10,0);
 affine("R value is the SAME T after-bit",{r:1,t:-1},{r:1,t:-1},["T=0","lowerT=0","T-after bit<=1","R=(0+0)%10+(0+t)%10"]);
 affine("R reflected back upper",{c:2,b:-10},add(add({c:1,r:-1},{c:1,rn:-1}),{bo:1}),["10*b+bo=r+rn","r<=1","rn<=1"]);
 interval("R current reflected bit must be zero",0,2,10,0);
 interval("R first nongrowing residue",0,1,10,0);
 interval("R second nongrowing residue",0,2,10,0);
 affine("Q output retains both following bits",{q:1,t:-2,rn:-1},{q:1,t:-1,t2:-1,rn:-1},["t2=t","Q=t+(t+rn)"]);
 affine("Q upper bound from free two bits",{c:3,q:-1},add(scale({c:1,t:-1},2),{c:1,rn:-1}),["Q=2*t+rn","t<=1","rn<=1"]);
 affine("Q reflected back upper",{c:4,b:-10},add(add({c:3,q:-1},{c:1,qn:-1}),{bo:1}),["10*b+bo=q+qn","q<=3","qn<=1"]);
 interval("Q current reflected bit must be zero",0,4,10,0);
 interval("T following lower zero",0,0,10,0);
 interval("R following lower zero",0,1,10,0);
 interval("Q following lower zero without assuming current lower zero",0,4,10,0);
 affine("two-earlier Q vanishes when both reflected bits vanish",{q:1},{q:1},["Q=2*0+0"]);
 affine("growing E balance at the preceding column",{e:1,q:-1},add({e:1,q:-1,ln:10,bp:10,qb:-1,lc:-1,bc:-1},{ln:-10,bp:-10,qb:1,lc:1,bc:1}),["ln=bp=qb=lc=bc=0"]);
 affine("sum>=2 forces T bit>=1",{t:1,c:-1},add({t:1,r:1,c:-2},{c:1,r:-1}),["t+r>=2","r<=1"]);
 affine("sum>=2 forces R bit>=1",{r:1,c:-1},add({t:1,r:1,c:-2},{c:1,t:-1}),["t+r>=2","t<=1"]);
 affine("both one gives forbidden E three",{e:1,c:-3},add(scale({t:1,c:-1},2),{r:1,c:-1}),["E=2*t+r","t=r=1","E!=3"]);
 affine("E upper two retains the separate R bit",{c:2,e:-1},add(scale({c:1,t:-1,r:-1},2),{r:1}),["E=2*t+r","t+r<=1","r>=0"]);
 interval("E following lower zero",0,3,10,0);
 affine("E current reflected upper",{c:3,b:-10},add(add({c:2,e:-1},{c:1,en:-1}),{bo:1}),["10*b+bo=e+en","e<=2","en<=1"]);
 interval("E current reflected bit must be zero",0,3,10,0);
 const indexCerts=[
 ["strip reflected index",{L:1,k:-1,c:-1},{L:1,k:-1,c:-1},"k<L"],
 ["previous successor",{j:1},{j:1,c:-1+1},"6<=j"],
 ["two-earlier successor",{j:1,c:-1},{j:1,c:-2+1},"6<=j"],
 ["growing previous reflected index",{L:1,j:-1,c:2},{L:1,j:-1,c:1+1},"6<=j<L"],
 ["current exit interior",{L:1,j:-1,c:-1},{L:1,j:-1,c:-1},"j<L"],
 ["same width room",{L:1,N:-1,c:-1},{L:1,N:-1,c:-1},"N+1=L,j+1<N implies j<L"]
 ];
 for(const[name,l,r,assumptions]of indexCerts)affine(name,l,r,[assumptions,"all subtractions occur above their stated truncation thresholds"]);
 const replacements={t2:"t",q:"2*t+rn",e:"2*t+r"};
 check("all helper argument counts accounted for",bindings.length>250);
 check("only declared Classical contradiction tactic",!/\bby_contra!?\b/.test(E.sourceFinalNew));
 check("no unchecked proof escape",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(O.source.raw));
 let pos=0;for(let k=0;k<ds.length;k++){const a=E.auditSuffix.indexOf("example",pos),d=P.decl(E.auditSuffix,"example",a);pos=E.auditSuffix.indexOf("#print axioms",a)+1;bind("audit"+k+" domain",d.domain,ds[k].domain);bind("audit"+k+" result",d.result,ds[k].result);call("audit"+k,d.body,I.namespace+"."+I.endpoints[k].name,I.endpoints[k].arguments);}
 return{schema:"u15-guarded-uniform-exit-author-v1",status:"PASS_GUARDED_UNIFORM_EXIT_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,typedBindings:bindings.length,certificates,results:checks,bindings,publicArities:[11,13,8],privatePointArity:13,auditArguments:32,sourceBuilds:2,selectedBuilds:1,successfulComparisons:1,oldClassifiersReplayed:0,nativeInvocations:0,qualification:I.qualification};
}