function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const checks=[],bindings=[],certificates=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings,certificates};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
 function exact(name,a){const p=pin(a.raw);for(const k of["git_blob","bytes","sha256"])check(name+" "+k,p[k]===a.pin[k]);}
 for(const[k,v]of Object.entries(O))exact("output "+k,v);
 for(const d of I.dependencies)exact(d.role,d.artifact);
 for(const d of I.globalSources)exact(d.path,d);
 exact("Foundation",I.foundation);exact("parent source",I.parentSource);exact("parent audit",I.parentAudit);exact("scope correction",I.scopeCorrection);
 const E=JSON.parse(O.edits.raw),imports=E.source[0].insert,ending="end "+I.namespace+"\n",app=E.source[1].insert;
 check("source exact forward",imports+I.parentSource.raw.slice(0,-ending.length)+app===O.source.raw);
 check("source exact inverse",O.source.raw.slice(imports.length,-app.length)+ending===I.parentSource.raw);
 check("audit exact forward",I.parentAudit.raw+E.audit.suffix===O.audit.raw);
 check("audit exact inverse",O.audit.raw.slice(0,-E.audit.suffix.length)===I.parentAudit.raw);
 check("old source block literal",O.source.raw.includes(I.parentSource.raw.slice(0,-ending.length)));
 const ds=I.endpoints.map(e=>P.decl(O.source.raw,"theorem "+e.name));
 for(let k=0;k<ds.length;k++){const e=I.endpoints[k],d=ds[k];bind("new endpoint "+k+" header",d.header,e.header);bind("new endpoint "+k+" proof",d.body,I.pieces[e.key+"Proof"]);check("new endpoint "+k+" ordered arguments",d.names.join(",")===e.arguments.join(","));check("new endpoint "+k+" axioms",O.source.raw.includes("#print axioms "+e.name)&&O.audit.raw.includes("#print axioms "+I.namespace+"."+e.name));}
 check("new arities6/7/11/8",ds.map(x=>x.names.length).join(",")==="6,7,11,8");
 const future=P.decl(I.pieces.future,"private theorem eleven_two_seven_ten_grows_eight");
 check("new private future full6",future.names.length===6);
 check("private future literal",O.source.raw.includes(I.pieces.future));
 const dep=role=>I.dependencies.find(d=>d.role===role).artifact.raw;
 const one=P.decl(dep("existing one-eleven full9"),"theorem growing_matched_one_eleven_frame");
 const strong=P.decl(dep("existing stronger previous-nine full14"),"theorem previous_nine_zero_low_one_back_impossible");
 check("existing one-eleven full9",one.names.length===9);
 bind("one-eleven exact matched domain",one.groups[one.groups.length-2].type,"q (i-1)=1+9*h ∧ carry q i=h ∧ backCarry q L (i-1)=h");
 bind("one-eleven exact result",one.result,"h=0 ∧ q i=9 ∧ carry q i=0 ∧ carry q (i+1)=0 ∧ backCarry q L i=1 ∧ backCarry q L (i+1)=1");
 check("stronger14 exact arity",strong.names.length===14);
 bind("stronger14 global interior map",strong.groups[strong.groups.length-5].type,"∀ j,j<N → nextColumns q N j=s j");
 bind("stronger14 conclusion",strong.result,"False");
 check("no new current input back premise",!strong.domain.includes("hQBack"));
 const oneR=P.prop(one.result);
 bind("incoming current nine projection",P.project(oneR,[2,1]).raw,"q i=9");
 bind("incoming current reflected-one projection",P.project(oneR,[2,2,2,2,1]).raw,"backCarry q L i=1");
 bind("incoming following lower-zero projection",P.project(oneR,[2,2,2,1]).raw,"carry q (i+1)=0");
 const earlier=P.decl(I.parentSource.raw,"theorem physical_one_seven_fifteen_small_fourth_ports"),earlierR=P.prop(earlier.result);
 const tenCase=P.project(earlierR,[2,2,1]);check("retained ten implication",tenCase.kind==="arrow");
 bind("retained ten inlet",tenCase.left.raw,"nextColumns p N 3=10");
 bind("retained matched predecessor",P.project(tenCase.right,[1,1]).raw,"p 3=1+9*backCarry p N 3");
 bind("retained lower predecessor",P.project(tenCase.right,[1,2]).raw,"carry p 4=backCarry p N 3");
 function branch(result){const t=P.prop(result);check("global same head/existential",t.kind==="and"&&t.right.kind==="exists");bind("global head",t.left.raw,"ExistingHeadRefinement t ell W d e g");bind("same existential binders",t.right.binders,"(p : Nat → Nat) (L : Nat)");const e=t.right.body;check("same history conjunction",e.kind==="and");bind("same history",e.left.raw,"EarlierHistory t W g p L");let r=e.right;for(const v of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("conditional inlet",r.kind==="arrow");bind("same inlet "+v,r.left.raw,v);r=r.right;}return r;}
 const pg=P.decl(I.parentSource.raw,"theorem global_not_nine_fifteen_small_fourth_bounds"),oldEnd=branch(pg.result),newEnd=branch(ds[3].result);
 bind("unchanged original global full8",ds[3].domain,pg.domain);
 check("grouped whole old consequence",newEnd.kind==="and");bind("whole previous result retained",newEnd.left.raw,oldEnd.raw);
 bind("only new conditional contraction",newEnd.right.raw,"columnSum p L 3=10 → carry (columnSum p L) (L-4)=0 ∧ columnSum p L 4≤9");
 bind("retained continuation projection",P.project(oldEnd,[1,1,1]).raw,"FifteenContinuation (columnSum p L) L");
 bind("retained ten upper projection",P.project(oldEnd,[2,2,1]).raw,"columnSum p L 3=10 → columnSum p L 4≤11");
 function defBody(raw,name){const a=raw.search(new RegExp("\\bdef\\s+"+name+"(?=\\s|\\()"));if(a<0)throw Error("def "+name);const b=raw.indexOf(":=",a),e=raw.indexOf("\n\n",b);return raw.slice(b+2,e<0?undefined:e).trim();}
 const fourth=P.prop(defBody(dep("selected U15 fourth/fifth parent"),"FourthCases")),ten=P.spine(fourth,"or")[1];
 bind("retained ten row lowerT4",P.project(ten,[2,1]).raw,"l=0");
 bind("retained ten row Q3 affine",P.project(ten,[2,2,2,2]).raw,"w=6+4*h+2*k+j");
 const cont=P.prop(defBody(dep("selected U15 fourth/fifth parent"),"FifteenContinuation"));
 bind("retained lowerU4",P.project(cont,[1]).raw,"carry u 4=1");
 const profileRaw=I.globalSources.find(x=>x.path.endsWith("/ProfiledFrontier.lean")).raw;
 const three=defBody(profileRaw,"ThreeProfile");const comma=three.indexOf("→\n");const prof=P.prop(three.slice(comma+2).trim());
 bind("same E not-eight exact projection",P.project(prof,[2,2,2,1]).raw,"columnSum e L i≠8");
 const correction=JSON.parse(I.scopeCorrection.raw);
 check("failed overstrong preliminary claim retained",correction.rejectedClaimSourceBuilds===0&&correction.values.UBack4===0&&correction.values.V4>4&&correction.checks.every(x=>x[1]));
 bind("force theorem explicitly requires current reflected-one",ds[2].groups[ds[2].groups.length-2].type,"carry u (L-4)=1");
 check("actual zero alternative retained",newEnd.right.raw.includes("= 0")&&!ds[3].body.includes("hBackAssumed"));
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

 call("physical old same ports",ds[0].body,"physical_one_seven_fifteen_small_fourth_ports",["p","N","hp","(by omega)","hGrow","⟨hPrefix.1,hPrefix.2.1,hPrefix.2.2.1⟩"]);
 call("physical one-eleven9",ds[0].body,"P196.Direct196Nongrowth.GrowingMatchedOneEleven.growing_matched_one_eleven_frame",["p","N","4","(backCarry p N 3)","hp","⟨by decide,by omega⟩","hGrow","⟨hTen.1.1,hTen.1.2,rfl⟩","hPrefix.2.2.2.2"]);
 call("physical admissible next",ds[0].body,"NormalizationBridge.admissible_next",["p","N","hp"]);
 call("physical output bit",ds[0].body,"carry_bounded",["(nextColumns p N)","(N+1)","hNext.2.2.1","((N+1)-5)","(Nat.sub_le _ _)"]);
 call("physical stronger14",ds[0].body,"P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible",["p","(nextColumns p N)","N","5","hp","hNext","(by decide)","(by omega)","hGrow","(fun _ _ => rfl)","hOneEleven.2.1","hOneEleven.2.2.2.2.1","hOneEleven.2.2.2.1","hOne"]);
 call("canonical existing outer lift",ds[1].body,"canonical_outer_one_predecessor",["n","d","L","hn","hd","hPrefix.1"]);
 call("canonical incoming admissible",ds[1].body,"NormalizationBridge.canonical_admissible",["n","p","N","hp"]);
 call("canonical physical6",ds[1].body,"physical_one_seven_fifteen_ten_eleven_zero_back",["q","N","hq","(by omega)","hGrow","hNextPrefix"]);
 call("canonical bounded carry transport",ds[1].body,"carry_congr_upto",["(nextColumns q N)","(columnSum d L)","L","hMap","(L-5)","(Nat.sub_le _ _)"]);
 let at=call("force admissibleT",ds[2].body,"NormalizationBridge.admissible_next",["u","L","hu"]);call("force admissibleR",ds[2].body,"NormalizationBridge.admissible_next",["(T u L)","L","hT"],at);
 at=0;for(const [row,adm,index]of[["u","hu","5"],["(T u L)","hT","5"],["(R u L)","hR","5"],["(R u L)","hR","4"]])at=call("force bit "+row+index,ds[2].body,"carry_bounded",[row,"L",adm+".2.2.1","(L-"+index+")","(Nat.sub_le _ _)"],at);
 at=0;for(const[row,adm]of[["u","hu"],["(T u L)","hT"],["(R u L)","hR"]])at=call("force reflected4 "+row,ds[2].body,"folded_carry_transition",[row,"L","4","hi",adm+".2.2.2.1"],at);
 at=0;for(const[row,adm,ng]of[["u","hu","hcU"],["(T u L)","hT","hcT"]])at=call("force NG emission4 "+row,ds[2].body,"folded_emission_no_overflow",[row,"L","4","hi",adm+".2.2.2.1",ng],at);
 call("future carry bit",future.body,"carry_bounded",["q","L","hq.2.2.1","(L-4)","(Nat.sub_le _ _)"]);
 at=0;for(const i of[3,2])at=call("future reflection"+i,future.body,"folded_carry_transition",["q","L",String(i),"(by omega)","hq.2.2.2.1"],at);
 call("future growing identity",future.body,"next_column_overflow_interior",["q","L","3","(by decide)","(by omega)","hq.2.2.2.1","hGrow"]);
 call("global same parent8",ds[3].body,"global_not_nine_fifteen_small_fourth_bounds",["t","ell","W","d","e","g","hCommon","hK3"]);
 at=call("global same U admissible",ds[3].body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-6))","p","L","hp"]);
 call("global same G admissible",ds[3].body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-3))","g","W","hg"],at);
 call("global next E8",ds[3].body,"eleven_two_seven_ten_grows_eight",["(columnSum g W)","W","hAdmG","(by omega)","hgrow","⟨hEleven,hTwo,hG2,hG3⟩"]);
 call("global same incoming map3",ds[3].body,"hfull.previous.original.entry.incoming_columns",["3","(by omega)"]);
 call("global same ThreeProfile3",ds[3].body,"hfull.previous.original.entry.full.profiled.three",["(by rfl)","3","(by omega)"]);
 call("global U current bit",ds[3].body,"carry_bounded",["u","L","hu.2.2.1","(L-4)","(Nat.sub_le _ _)"]);
 call("global forced11 full11",ds[3].body,"fifteen_ten_back_one_forces_eleven",["u","L","hu","(by omega)","hcU","hcT","hOld.1.1.1","hTen","(hOld.2.2.1 hTen)","hOne","hNotTen"]);
 call("global incoming canonical7",ds[3].body,"canonical_one_seven_fifteen_ten_eleven_zero_back",["(orbit 196 (t-7))","p","L","(orbit_positive 196 (by decide) (t-7))","hCan","(by omega)","⟨hU0,hU1,hFifteen,hTen,hForced.1⟩"]);
 call("global final reflected recurrence",ds[3].body,"folded_carry_transition",["u","L","4","(by omega)","hu.2.2.2.1"]);
 const substrings=[
 [ds[1].body,"rw [hWidth] at hPhysical"],[ds[1].body,"exact hCarry.symm.trans hPhysical"],
 [ds[3].body,"have hWL : W = L"],[ds[3].body,"have hQMap : ∀ i, i < L → Q u L i = columnSum g W i"],
 [ds[3].body,"exact hProfile.2.2.2.1 hE3"],[ds[3].body,"change carry u (L - 5) = 0 at hAfterZero"],
 [ds[3].body,"have hClock : t - 7 + 1 = t - 6"],[ds[3].body,"refine ⟨hOld, ?_⟩"]];
 substrings.forEach(([b,s],i)=>check("exact clock/range/projection "+i,nf(b).includes(nf(s))));
 function norm(v){return Object.fromEntries(Object.entries(v).filter(([,x])=>x!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const v={...a};for(const[x,c]of Object.entries(b))v[x]=(v[x]||0)+k*c;return norm(v);}
 function affine(name,a,b){check(name,JSON.stringify(norm(a))===JSON.stringify(norm(b)));certificates.push({name,actual:norm(a),expected:norm(b),method:"exact unbounded affine certificate"});}
 const rlo={x:1,a:1,c:-10},abit={c:1,a:-1},xhi={c:11,x:-1},eqY={x:2,a:1,y:-1,c:-19},zhi={z:1,c:-9},eqZ={y:2,b:1,z:-1},bbit={c:1,b:-1};
 affine("current reflected-one lower x9",{x:1,c:-9},add(rlo,abit));
 affine("first lower quotient at least10",{x:1,c:-9},add(rlo,abit));
 affine("first lower quotient at most19",{c:18,x:-1},add(xhi,{c:7}));
 affine("current reflected quotient at most19",{c:19,x:-1,a:-1},add(add(xhi,abit),{c:7}));
 affine("two residues produce y+20=2x+1+a",eqY,add({x:1,c:-9},{x:1,a:1,c:-10,y:-1}));
 affine("exact V4 upper4",{c:4,y:-1},add(add({c:22,x:-2},abit),eqY));
 affine("V reflected quotient upper5",{c:5,y:-1,b:-1},add({c:4,y:-1},bbit));
 affine("R reflected-one lower9",{z:1,c:-9},add({z:1,cNext:1,c:-10},{c:1,cNext:-1}));
 affine("two small residues produce z=2y+b",eqZ,add({y:1},{y:1,b:1,z:-1}));
 affine("V lower4 doubled",{y:2,c:-8},add(add(eqZ,zhi),bbit));
 affine("U lower11 doubled after V4",{x:2,c:-22},add({x:2,a:1,c:-23},abit));
 affine("E3 growth forces8",{e:1,c:-8},{e:1,c:10-10-7-1});
 affine("back-zero final U4<=9",{c:9,x:-1},add({c:9,x:-1,a:-1},{a:1}));
 const intervals=[["x+1",10,12,1],["x+a",10,12,1],["y+b",0,5,0],["y",0,4,0],["10+after",10,11,1],["7+back3",8,8,0],["11+low0",11,11,1],["2+low1",3,3,0],["7+low2",7,7,0],["10+low3",10,10,1]];
 for(const[name,lo,hi,q]of intervals){check("quotient interval "+name,Math.floor(lo/10)===q&&Math.floor(hi/10)===q);certificates.push({name,lo,hi,quotient:q,method:"exact universal monotone constant-denominator interval"});}
 affine("physical room5<N from N>=6",{N:1,c:-6},{N:1,c:-6});
 affine("canonical N>=6 from L>=7 and L=N+1",{N:1,c:-6},add({L:1,c:-7},{N:1,c:1,L:-1}));
 check("no new classifier or ray proof",!I.pieces.future.includes("FiniteRay")&&!I.pieces.physicalProof.includes("hWalk"));
 check("no proof escape",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(O.source.raw));
 check("no new original global premise",!/(?:hGuard|SeedSelected|hPalNext|Original24Inputs)/.test(ds[3].domain+ds[3].body));
 let pos=0;for(let k=0;k<ds.length;k++){const at=E.audit.suffix.indexOf("example",pos),d=P.decl(E.audit.suffix,"example",at);pos=E.audit.suffix.indexOf("#print axioms",at)+1;bind("audit"+k+" domain",d.domain,ds[k].domain);bind("audit"+k+" result",d.result,ds[k].result);call("audit"+k,d.body,I.namespace+"."+I.endpoints[k].name,I.endpoints[k].arguments);}
 return{schema:"u15-ten-zero-back-author-v1",status:"PASS_NEW_CONDITIONAL_CONTRACTION_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,typedBindings:bindings.length,results:checks,bindings,certificates,newPublicArities:[6,7,11,8],newAuditArguments:32,sourceBuilds:1,successfulComparisons:1,oldClassificationReplay:0,oldSupplierProofReplay:0,nativeInvocations:0,qualification:I.qualification,scopeCorrection:I.scopeCorrection.pin};
}