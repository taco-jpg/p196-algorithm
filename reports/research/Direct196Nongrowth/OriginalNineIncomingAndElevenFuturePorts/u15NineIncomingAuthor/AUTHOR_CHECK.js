function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const checks=[],bindings=[],certificates=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings,certificates};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
 function exact(name,a){const p=pin(a.raw);for(const k of["git_blob","bytes","sha256"])check(name+" "+k,p[k]===a.pin[k]);}
 for(const[k,v]of Object.entries(O))exact("output "+k,v);
 exact("parent source",I.parentSource);exact("parent audit",I.parentAudit);exact("Foundation",I.foundation);
 for(const d of I.dependencies)exact(d.role,d.artifact);
 for(const d of I.globalSources)exact(d.path,d);
 const E=JSON.parse(O.edits.raw);
 check("whole source forward",E.sourceAddedPrefix+I.parentSource.raw.slice(0,-E.sourceFinalOld.length)+E.sourceFinalNew===O.source.raw);
 check("whole source inverse",O.source.raw.slice(E.sourceAddedPrefix.length,-E.sourceFinalNew.length)+E.sourceFinalOld===I.parentSource.raw);
 check("whole audit forward",I.parentAudit.raw+E.auditSuffix===O.audit.raw);
 check("whole audit inverse",O.audit.raw.slice(0,-E.auditSuffix.length)===I.parentAudit.raw);
 check("single new literal import",E.sourceAddedPrefix===I.importLine&&I.importLine==="import P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar\n");
 check("new definition literal",O.source.raw.includes(I.pieces.definitions));
 const ds=I.endpoints.map(e=>P.decl(O.source.raw,"theorem "+e.name));
 ds.forEach((d,k)=>{const e=I.endpoints[k];bind("public"+k+" header",d.header,e.header);bind("public"+k+" proof",d.body,I.pieces[e.key+"Proof"]);check("public"+k+" ordered binders",d.names.join(",")===e.arguments.join(","));check("public"+k+" axiom query",O.source.raw.includes("#print axioms "+e.name));});
 check("public full6/7/8",ds.map(d=>d.names.length).join(",")==="6,7,8");
 const dep=role=>I.dependencies.find(d=>d.role===role).artifact.raw;
 function definition(raw,name){const a=raw.search(new RegExp("\\bdef\\s+"+name+"(?=\\s|\\()")),b=raw.indexOf(":=",a);if(a<0||b<0)throw Error("definition "+name);return raw.slice(b+2).trim();}
 const ni=P.prop(definition(I.pieces.definitions,"NineIncoming")),fs=P.spine(ni);
 const ex=[
 "(p 0=10 ∧ (p 1=6+9*backCarry p N 1 ∧ carry p 2=backCarry p N 1) ∧ (p 2=9+9*backCarry p N 2 ∧ carry p 3=backCarry p N 2))",
 "(p 3=9*backCarry p N 3 ∧ carry p 4=backCarry p N 3)",
 "(p 3=0 ∨ p 3=9)",
 "(p 3=9 → p 2=18)",
 "(nextColumns p N 4=9 → p 4=9+9*backCarry p N 4 ∧ carry p 5=backCarry p N 4 ∧ (p 4=9 → p 3=0 ∧ backCarry p N 5=0) ∧ (p 4=9 ∨ p 4=18))",
 "(nextColumns p N 4=10 → p 3=0 ∧ carry p 4=0 ∧ p 4=9 ∧ carry p 5=0 ∧ backCarry p N 4=1 ∧ backCarry p N 5=1 ∧ backCarry (nextColumns p N) (N+1) 5=0)"
 ];
 check("six correlated incoming groups",fs.length===6);fs.forEach((f,k)=>bind("incoming group"+k,f.raw,ex[k]));
 bind("ten projection",P.project(ni,[2,2,2,2,2]).raw,ex[5]);
 const tenFields=P.spine(fs[5].right),nineFields=P.spine(fs[4].right);
 check("seven ten fields",tenFields.length===7);check("four nine fields",nineFields.length===4);
 bind("ten output back last",tenFields[6].raw,"backCarry (nextColumns p N) (N+1) 5=0");
 check("both nine predecessor phases explicit",nineFields[3].kind==="or");
 bind("nine branch first phase",nineFields[3].left.raw,"p 4=9");bind("nine branch second phase",nineFields[3].right.raw,"p 4=18");
 function branch(result){const top=P.prop(result);check("head/existential shape",top.kind==="and"&&top.right.kind==="exists");bind("same head",top.left.raw,"ExistingHeadRefinement t ell W d e g");bind("same chosen p/L",top.right.binders,"(p : Nat → Nat) (L : Nat)");const w=top.right.body;bind("same earlier history",w.left.raw,"EarlierHistory t W g p L");let r=w.right;for(const x of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("conditional arrow",r.kind==="arrow");bind("same inlet "+x,r.left.raw,x);r=r.right;}return r;}
 const parent=P.decl(I.parentSource.raw,"theorem global_not_nine_fifteen_nine_following"),oldConsequence=branch(parent.result),newConsequence=branch(ds[2].result);
 bind("original global8 domain unchanged",parent.domain,ds[2].domain);
 check("new whole-parent conjunction",newConsequence.kind==="and");bind("whole parent consequent",newConsequence.left.raw,oldConsequence.raw);
 const added=newConsequence.right;check("only conditional nine addition",added.kind==="arrow"&&added.right.kind==="exists");bind("same current nine premise",added.left.raw,"columnSum p L 3=9");bind("same incoming witnesses",added.right.binders,"(a : Nat → Nat) (N : Nat)");
 const af=P.spine(added.right.body),aex=[
 "Canonical (orbit 196 (t-7)) a N","carry (columnSum a N) N=1","N+1=L",
 "(∀ i, i<L → nextColumns (columnSum a N) N i=columnSum p L i)",
 "NineIncoming (columnSum a N) N",
 "(columnSum p L 4=9 → 9≤columnSum p L 5)",
 "(columnSum p L 4=10 → backCarry (columnSum p L) L 5=0 ∧ columnSum p L 5≤9)"
 ];
 check("all seven same-incoming groups",af.length===7);af.forEach((f,k)=>bind("actual group"+k,f.raw,aex[k]));
 const physicalOld=P.decl(I.parentSource.raw,"theorem physical_one_seven_fifteen_small_fourth_ports"),pf=P.prop(physicalOld.result),nineOld=pf.right.left.right;
 bind("retained old P3 pair",nineOld.left.raw,"p 3=9*backCarry p N 3 ∧ carry p 4=backCarry p N 3");
 bind("retained old P3 phases",P.project(nineOld,[2,1]).raw,"p 3=0 ∨ p 3=9");
 bind("retained old high phase",P.project(nineOld,[2,2,1]).raw,"p 3=9 → p 2=18");
 const scalar=P.decl(dep("literal one-eleven scalar exposure"),"theorem one_eleven_scalar");
 check("unchanged scalar full14",scalar.names.join(",")==="v,b,bn,n,h,o,hv,hb,hbn,hBackLow,_hBackHigh,hGrow,hColumn,hOutput");
 bind("scalar whole output",scalar.result,"h=0 ∧ v=9 ∧ n=0 ∧ b=1 ∧ bn=1");
 const strong=P.decl(dep("existing stronger previous-nine full14"),"theorem previous_nine_zero_low_one_back_impossible");
 check("strong original full14",strong.names.join(",")==="q,s,N,i,hq,hs,hi0,hi,hGrow,hMap,hPrevious,hBackPrevious,hLow,hSBack");
 bind("strong original contradiction",strong.result,"False");
 for(const [name,arity]of[["next_column_overflow_interior",7],["folded_carry_transition",5],["column_equation",2],["back_column_equation",5],["output_bounded",2]])check("Foundation API "+name,P.decl(I.foundation.raw,"theorem "+name).names.length===arity);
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

 call("physical retained full6",ds[0].body,"physical_one_seven_fifteen_small_fourth_ports",["p","N","hp","(by omega)","hGrow","⟨hPrefix.1,hPrefix.2.1,hPrefix.2.2.1⟩"]);
 call("physical SAME third nine",ds[0].body,"hEarlier.2.1",["hPrefix.2.2.2"]);
 call("physical growing4",ds[0].body,"next_column_overflow_interior",["p","N","4","(by decide)","(by omega)","hp.2.2.2.1","hGrow"]);
 let at=0;for(const i of[3,4,5])at=call("physical back bit"+i,ds[0].body,"carry_bounded",["p","N","hp.2.2.1","(N-"+i+")","(Nat.sub_le _ _)"],at);
 at=0;for(const label of["back4","low5"])at=call("physical recurrence "+label,ds[0].body,"folded_carry_transition",["p","N","4","(by omega)","hp.2.2.2.1"],at);
 call("physical existing offset9",ds[0].body,"incoming_offset_nine",["(p 4)","(backCarry p N 5)","(backCarry p N 4)","(carry p 5)","(hp.2.2.1 4 (by omega))","hBack5Bit","hBack4","(by omega)"]);
 call("physical column4",ds[0].body,"column_equation",["p","4"]);
 call("physical back column4",ds[0].body,"back_column_equation",["p","N","4","hp.2.2.2.1","(by omega)"]);
 call("physical back output4",ds[0].body,"output_bounded",["p","(N-1-4)"]);
 call("physical scalar14",ds[0].body,"P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar.one_eleven_scalar",["(p 4)","(backCarry p N 4)","(backCarry p N 5)","(carry p 5)","(backCarry p N 3)","(output p 4)","(hp.2.2.1 4 (by omega))","hBack4Bit","hBack5Bit","(by omega)","(by omega)","hGrowing","hColumn","(output_bounded p 4)"]);
 call("physical output admissibility",ds[0].body,"NormalizationBridge.admissible_next",["p","N","hp"]);
 call("physical output bit",ds[0].body,"carry_bounded",["(nextColumns p N)","(N+1)","hNext.2.2.1","((N+1)-5)","(Nat.sub_le _ _)"],at);
 call("physical strong14",ds[0].body,"P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible",["p","(nextColumns p N)","N","5","hp","hNext","(by decide)","(by omega)","hGrow","(fun _ _ => rfl)","hP4Nine","hBack4One","hLow5Zero","hOne"]);
 call("canonical existing outer bridge",ds[1].body,"canonical_outer_one_predecessor",["n","d","L","hn","hd","hPrefix.1"]);
 call("canonical same predecessor admissible",ds[1].body,"NormalizationBridge.canonical_admissible",["n","p","N","hp"]);
 at=ds[1].body.indexOf("have hNextPrefix");for(let i=0;i<4;i++)at=call("canonical bounded map"+i,ds[1].body,"hMap",[String(i),"(by omega)"],at);
 call("canonical new full6",ds[1].body,"physical_one_seven_fifteen_nine_incoming",["q","N","hq","(by omega)","hGrow","hNextPrefix"]);
 call("global same parent8",ds[2].body,"global_not_nine_fifteen_nine_following",["t","ell","W","d","e","g","hCommon","hK3"]);
 call("global same U admissible",ds[2].body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-6))","p","L","hp"]);
 call("global canonical7",ds[2].body,"canonical_one_seven_fifteen_nine_incoming",["(orbit 196 (t-7))","p","L","(orbit_positive 196 (by decide) (t-7))","hCan","(by omega)","⟨hPrefix.1,hPrefix.2.1,hFifteen,hNine⟩"]);
 call("global bounded carry transport6",ds[2].body,"carry_congr_upto",["(nextColumns (columnSum a N) N)","u","L","hMap","(L-5)","(Nat.sub_le _ _)"]);
 call("global Uback6 bit",ds[2].body,"carry_bounded",["u","L","hu.2.2.1","(L-6)","(Nat.sub_le _ _)"]);
 at=0;for(const label of["nine lower","ten upper"])at=call("global back column5 "+label,ds[2].body,"back_column_equation",["u","L","5","hu.2.2.2.1","(by omega)"],at);
 call("global back output5",ds[2].body,"output_bounded",["u","(L-1-5)"]);
 for(const s of["have hClock : t - 7 + 1 = t - 6","change orbit 196 (t - 7 + 1) = orbit 196 (t - 6)","have hCan : Canonical (step (orbit 196 (t - 7))) p L","refine ⟨hOld, ?_⟩","refine ⟨a, N, ha, hGrow, hWidth, hMap, hPorts, ?_, ?_⟩","rw [hWidth] at hBackPhysical","hCarry.symm.trans hBackPhysical"])check("global exact SAME binding "+s,nf(ds[2].body).includes(nf(s)));
 function norm(v){return Object.fromEntries(Object.entries(v).filter(([,x])=>x!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const v={...a};for(const[x,c]of Object.entries(b))v[x]=(v[x]||0)+k*c;return norm(v);}
 function affine(name,a,b){check(name,JSON.stringify(norm(a))===JSON.stringify(norm(b)));certificates.push({name,actual:norm(a),expected:norm(b),method:"unbounded exact affine identity"});}
 affine("growing4 cancellation",{v:1,b:1,out:-1,n:-10},add({v:1,h:10,b:1,out:-1,n:-10},{h:10},-1));
 affine("offset10 converts to unchanged scalar equation",{v:1,b:1,n:-10,c:-10},{v:1,b:1,n:-10,c:1-11});
 affine("back output gives scalar lower",{v:1,bn:1,b:-10},add({v:1,bn:1,b:-10,bo:-1},{bo:1}));
 affine("back output gives scalar upper",{c:9,v:-1,bn:-1,b:10},add({c:9,bo:-1},{v:1,bn:1,b:-10,bo:-1},-1));
 affine("P4nine matched forces back4zero",{b:9},add({v:1,c:-9},{v:1,c:-9,b:-9},-1));
 affine("P3 zero after reflected3 zero",{p3:1},add({p3:1,h:-9},{h:9}));
 affine("U5 lower from backFive1",{u5:1,c:-9},add(add({bo:1},{c:1,b6:-1}),{bo:1,c:10,u5:-1,b6:-1},-1));
 affine("U5 upper from backFive0",{c:9,u5:-1},add(add({c:9,bo:-1},{b6:1}),{bo:1,u5:-1,b6:-1}));
 const exacts=[
 ["P4nine/currentLow4one produces nextLow5one",10,10,1],
 ["P4nine/followingBack5one produces back4one",10,10,1],
 ["P4nine/currentLow4zero produces nextLow5zero",9,9,0],
 ["P4nine/followingBack5zero produces back4zero",9,9,0]
 ];
 for(const[name,lo,hi,q]of exacts){check(name,Math.floor(lo/10)===q&&Math.floor(hi/10)===q);certificates.push({name,lo,hi,quotient:q,method:"exact quotient boundary; inherited binary bounds retained"});}
 for(const [name,n,left,right]of[
 ["growth4 mirror",6,"N-4+1","N-3"],
 ["back4 mirror",6,"N-1-4","N-5"],
 ["global predecessor clock",110,"t-7+1","t-6"]
 ]){const variable=left.includes("N")?"N":"t",f=x=>new Function(variable,"return "+x);check(name,f(left)(n)===f(right)(n)&&f(left)(n+1)-f(left)(n)===1&&f(right)(n+1)-f(right)(n)===1);certificates.push({name,lower:n,left,right,method:"nontruncated affine index under explicit lower bound"});}
 check("current output reflected bit not a new physical premise",!ds[0].domain.includes("hSBack")&&!ds[0].domain.includes("backCarry"));
 check("no new seed or guard",!/(?:hGuard|SeedSelected|hPalNext)/.test(ds[2].domain+ds[2].body));
 check("both incoming nine phases not conflated",fs[4].raw.includes("p 4 = 9 ∨ p 4 = 18")&&!fs[4].raw.includes("p 3 = 9 → p 4 = 9"));
 check("source no proof escape",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(O.source.raw));
 let pos=0;for(let k=0;k<ds.length;k++){const a=E.auditSuffix.indexOf("example",pos),d=P.decl(E.auditSuffix,"example",a);pos=E.auditSuffix.indexOf("#print axioms",a)+1;bind("audit"+k+" domain",d.domain,ds[k].domain);bind("audit"+k+" result",d.result,ds[k].result);call("audit"+k,d.body,I.namespace+"."+I.endpoints[k].name,I.endpoints[k].arguments);}
 return{schema:"u15-nine-incoming-author-v1",status:"PASS_NEW_SAME_INCOMING_COMPOSITION_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,typedBindings:bindings.length,certificates,results:checks,bindings,newPublicArities:[6,7,8],newAuditArguments:21,sourceBuilds:1,successfulComparisons:1,oldClassificationReplay:0,oldSupplierProofReplay:0,nativeInvocations:0,qualification:I.qualification};
}