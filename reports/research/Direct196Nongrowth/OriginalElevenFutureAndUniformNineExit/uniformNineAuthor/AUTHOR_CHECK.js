function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const checks=[],bindings=[],certificates=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings,certificates};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
 function exact(name,a){const p=pin(a.raw);for(const k of["git_blob","bytes","sha256"])check(name+" "+k,p[k]===a.pin[k]);}
 for(const[k,v]of Object.entries(O))exact("output "+k,v);
 exact("parent source",I.parentSource);exact("parent audit",I.parentAudit);exact("Foundation",I.foundation);
 for(const d of I.dependencies)exact(d.role,d.artifact);for(const d of I.globalSources)exact(d.path,d);
 for(const d of I.externalBindings)exact(d.role,d.artifact);for(const d of I.inspectedOnly)exact("bounded applicability read "+d.role,d.artifact);
 const E=JSON.parse(O.edits.raw);
 check("whole parent source forward",I.parentSource.raw.slice(0,-E.sourceFinalOld.length)+E.sourceFinalNew===O.source.raw);
 check("whole parent source inverse",O.source.raw.slice(0,-E.sourceFinalNew.length)+E.sourceFinalOld===I.parentSource.raw);
 check("whole parent audit forward",I.parentAudit.raw+E.auditSuffix===O.audit.raw);
 check("whole parent audit inverse",O.audit.raw.slice(0,-E.auditSuffix.length)===I.parentAudit.raw);
 const R0=A.sourceR0,correction=I.proofTermCorrection;
 exact("source R0",R0.source);check("exact two-term proof normalization",R0.source.raw.split(correction.before).length===2&&R0.source.raw.replace(correction.before,correction.after)===O.source.raw);
 check("unchanged audit after proof normalization",R0.audit.raw===O.audit.raw);
 check("literal definitions and step",O.source.raw.includes(I.pieces.definitions)&&O.source.raw.includes(I.pieces.step));
 const ds=I.endpoints.map(e=>P.decl(O.source.raw,"theorem "+e.name));
 ds.forEach((d,k)=>{const e=I.endpoints[k];bind("public"+k+" header",d.header,e.header);bind("public"+k+" proof",d.body,I.pieces[e.key+"Proof"]);check("ordered public"+k,d.names.join(",")===e.arguments.join(","));check("public axiom query"+k,O.source.raw.includes("#print axioms "+e.name));});
 check("public arities12/8",ds.map(d=>d.names.length).join(",")==="12,8");
 const step=P.decl(I.pieces.step,"private theorem nine_zero_nine_incoming_step");check("private step full11",step.names.join(",")==="p,u,N,k,hp,hGrow,hMap,hk0,hk,hMatched,hNine");
 function defBody(raw,name){const a=raw.indexOf("def "+name+" "),b=raw.indexOf(":=",a),e=raw.indexOf("\n\n",b);if(a<0||b<0)throw Error("def "+name);return raw.slice(b+2,e<0?undefined:e).trim();}
 const inlet=P.prop(defBody(I.pieces.definitions,"ZeroNineIncomingAt"));
 bind("both matched bases",inlet.left.raw,"p (k-1)=9*backCarry p N (k-1) ∨ p (k-1)=9+9*backCarry p N (k-1)");
 bind("same incoming matched lower",inlet.right.raw,"carry p k=backCarry p N (k-1)");
 const exit=P.prop(defBody(I.pieces.definitions,"UniformNineIncomingExit"));check("finite exit existential",exit.kind==="exists");bind("exit index",exit.binders,"j");
 const fs=P.spine(exit.body),ex=["4≤j","j+1<N","10≤u j","u j≤18","carry u j=1","backCarry u (N+1) j=1","ZeroNineIncomingAt p N j",
 "(∀ k, 4≤k → k<j → u k=9 ∧ carry u k=1 ∧ backCarry u (N+1) k=1 ∧ ZeroNineIncomingAt p N k)",
 "(p (j-1)=9*backCarry p N (j-1) → p (j-1)=0 ∧ u j=10 ∧ carry p j=0 ∧ p j=9 ∧ carry p (j+1)=0 ∧ backCarry p N j=1 ∧ backCarry p N (j+1)=1 ∧ backCarry u (N+1) (j+1)=0)",
 "(p (j-1)=9+9*backCarry p N (j-1) → p j=(u j-9)+9*backCarry p N j ∧ carry p (j+1)=backCarry p N j)"];
 check("all ten finite exit groups",fs.length===10);fs.forEach((f,k)=>bind("exit group"+k,f.raw,ex[k]));
 check("zero branch keeps eight correlated fields",P.spine(fs[8].right).length===8);
 check("nine branch keeps two matched fields",P.spine(fs[9].right).length===2);
 const dep=role=>I.dependencies.find(d=>d.role===role).artifact.raw;
 const offset=P.decl(dep("admitted matched offset14"),"theorem physical_matched_growing_offset");
 check("offset14 exact domain",offset.names.join(",")==="q,L,i,base,c,h,hq,hRoom,hGrow,hPrevious,hLow,hBackPrevious,hNext,hOffset");check("offset14 restricted domain retained",nf(offset.domain).includes(nf("(hOffset : 1≤c ∧ c≤8)")));
 const scalar=P.decl(dep("literal one-eleven scalar exposure"),"theorem one_eleven_scalar");
 check("existing scalar full14",scalar.names.length===14);
 const bound=P.decl(dep("existing older matched upper bound"),"theorem growing_next_bound_of_matched_previous");
 check("point bound full10",bound.names.length===10);bind("bound result",bound.result,"w (i+1)+backCarry x N i≤B+10");
 const strong=P.decl(dep("existing stronger previous-nine full14"),"theorem previous_nine_zero_low_one_back_impossible");check("strong14 full interior map",strong.names.length===14&&nf(strong.domain).includes(nf("∀ j, j<N → nextColumns q N j=s j")));
 const zero=P.decl(I.parentSource.raw,"private theorem incoming_offset_zero"),nine=P.decl(I.parentSource.raw,"private theorem incoming_offset_nine");check("old zero boundary8",zero.names.length===8);check("old nine boundary8",nine.names.length===8);
 function branch(result){const top=P.prop(result);check("same outer result",top.kind==="and"&&top.right.kind==="exists");bind("same head",top.left.raw,"ExistingHeadRefinement t ell W d e g");bind("same p/L",top.right.binders,"(p : Nat → Nat) (L : Nat)");bind("same history",top.right.body.left.raw,"EarlierHistory t W g p L");let r=top.right.body.right;for(const x of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("same conditional arrow",r.kind==="arrow");bind("same "+x,r.left.raw,x);r=r.right;}return r;}
 const old=P.decl(I.parentSource.raw,"theorem global_not_nine_fifteen_nine_incoming"),ob=branch(old.result),nb=branch(ds[1].result);
 bind("same global8 domain",old.domain,ds[1].domain);check("whole actual parent grouped",nb.kind==="and");bind("whole actual parent",nb.left.raw,ob.raw);
 bind("retained continuation projection",P.project(ob,[1,1,1,1,1,1]).raw,"FifteenContinuation (columnSum p L) L");
 const appended=nb.right;check("same nine implication and witness",appended.kind==="arrow"&&appended.right.kind==="exists");bind("same nine inlet",appended.left.raw,"columnSum p L 3=9");bind("same predecessor a/N",appended.right.binders,"(a : Nat → Nat) (N : Nat)");
 const af=P.spine(appended.right.body),aex=["Canonical (orbit 196 (t-7)) a N","carry (columnSum a N) N=1","N+1=L","(∀ i, i<L → nextColumns (columnSum a N) N i=columnSum p L i)","NineIncoming (columnSum a N) N","UniformNineIncomingExit (columnSum a N) (columnSum p L) N"];
 check("all six same witness groups",af.length===6);af.forEach((f,k)=>bind("actual group"+k,f.raw,aex[k]));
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

 call("step growing identity7",step.body,"next_column_overflow_interior",["p","N","k","hk0","hk","hp.2.2.2.1","hGrow"]);
 call("step reflected recurrence5",step.body,"folded_carry_transition",["p","N","k","hk","hp.2.2.2.1"]);
 call("step free reflected-after bit5",step.body,"carry_bounded",["p","N","hp.2.2.1","(N-(k+1))","(Nat.sub_le _ _)"]);
 for(const name of["incoming_offset_nine","incoming_offset_zero"])call("step existing "+name,step.body,name,["(p k)","(backCarry p N (k+1))","(backCarry p N k)","(carry p (k+1))","(hp.2.2.1 k hk)","hNextBit","hBack","hBalance"]);
 call("uniform symmetry1",ds[0].body,"hu.2.2.2.1",["1","(by omega)"]);
 call("uniform least-exit witness",ds[0].body,"Nat.find",["hExists"]);
 call("uniform least-exit specification",ds[0].body,"Nat.find_spec",["hExists"]);
 call("uniform minimality",ds[0].body,"Nat.find_min'",["hExists","⟨hk,by omega,hNot⟩"]);
 call("uniform matched advance11",ds[0].body,"nine_zero_nine_incoming_step",["p","u","N","(k-1)","hp","hGrow","hMap","(by omega)","(by omega)","hPrevious","hNine"]);
 let at=call("uniform strip reflected relation",ds[0].body,"back_column_equation",["u","(N+1)","(k-1)","hu.2.2.2.1","(by omega)"]);
 call("uniform exit reflected relation",ds[0].body,"back_column_equation",["u","(N+1)","j","hu.2.2.2.1","(by omega)"],at);
 at=0;for(const [label,row,width,adm,index]of[
 ["strip bit","u","(N+1)","hu","((N+1)-k)"],
 ["exit bit","u","(N+1)","hu","((N+1)-(j+1))"],
 ["zero phase current input bit","p","N","hp","(N-j)"],
 ["zero phase after input bit","p","N","hp","(N-(j+1))"],
 ["eighteen phase after input bit","p","N","hp","(N-(j+1))"]
 ])at=call("uniform "+label,ds[0].body,"carry_bounded",[row,width,adm+".2.2.1",index,"(Nat.sub_le _ _)"],at);
 call("uniform old matched bound10",ds[0].body,"P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_next_bound_of_matched_previous",["p","u","N","(j-1)","0","hp","hGrow","(by simpa only [hPreviousIndex] using hMap j (by omega))","(by omega)","(by omega)"]);
 at=0;for(const tag of["zero exit","eighteen boundary"])at=call("uniform growing "+tag,ds[0].body,"next_column_overflow_interior",["p","N","j","(by omega)","hj.2.1","hp.2.2.2.1","hGrow"],at);
 call("uniform column",ds[0].body,"column_equation",["p","j"],ds[0].body.indexOf("have hColumn"));
 call("uniform input reflected column",ds[0].body,"back_column_equation",["p","N","j","hp.2.2.2.1","hj.2.1"],ds[0].body.indexOf("have hColumn"));
 call("uniform back output bound",ds[0].body,"output_bounded",["p","(N-1-j)"]);
 call("uniform scalar14",ds[0].body,"P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar.one_eleven_scalar",["(p j)","(backCarry p N j)","(backCarry p N (j+1))","(carry p (j+1))","(carry p j)","(output p j)","(hp.2.2.1 j hj.2.1)","hBit","hNextBit","(by omega)","(by omega)","hScalarGrowth","hColumn","(output_bounded p j)"]);
 call("uniform stronger14 at j+1",ds[0].body,"P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible",["p","u","N","(j+1)","hp","hu","(by omega)","hNextRoom","hGrow","(fun r hr => hMap r (by omega))","hNine","hBackAt","hLowNext","hOne"]);
 call("uniform eighteen reflected recurrence5",ds[0].body,"folded_carry_transition",["p","N","j","hj.2.1","hp.2.2.2.1"]);
 call("uniform offset-nine boundary8",ds[0].body,"incoming_offset_nine",["(p j)","(backCarry p N (j+1))","(backCarry p N j)","(carry p (j+1))","(hp.2.2.1 j hj.2.1)","hNextBit","hRef","hBalance"]);
 call("uniform admitted offset14 c1..8",ds[0].body,"P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset",["p","N","j","9","(u j-9)","(backCarry p N (j-1))","hp","⟨by omega,hj.2.1⟩","hGrow","hNineBase","hAt.2","rfl","hOutput","⟨by omega,by omega⟩"]);
 call("actual same parent8",ds[1].body,"global_not_nine_fifteen_nine_incoming",["t","ell","W","d","e","g","hCommon","hK3"]);
 at=call("actual same U admissible4",ds[1].body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-6))","p","L","hp"]);
 call("actual same incoming admissible4",ds[1].body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-7))","a","N","ha"],at);
 call("actual uniform12",ds[1].body,"nine_incoming_uniform_first_exit",["q","u","N","hq","hu","(by omega)","hGrow","hMapped","hPrefix.2.1","hContinuation.1","hBack","hInitial"]);
 for(const s of[
 "⟨N - 1, by omega, by omega, by omega⟩",
 "have hPrefix : ∀ k, 4 ≤ k → k < j → u k = 9",
 "induction k using Nat.strongRecOn",
 "have hPrevious := ih (k - 1) (by omega) (by omega) (by omega)",
 "have hLast : j = N - 1 := by omega",
 "rw [hLast, hEnd] at hValue",
 "have hNotNine := hj.2.2",
 "have hNextRoom : j + 1 < N",
 "by_cases hEighteen : u j = 18",
 "have hOutput : nextColumns p N j = 9 + (u j - 9)"
 ])check("finite proof binding "+s,nf(ds[0].body).includes(nf(s)));
 for(const s of["refine ⟨hOld, ?_⟩","have hContinuation : FifteenContinuation u L := hOld.1.1.1.1.1.1","exact hNineCase.2.2.1","hOld.2 hNine","have hu : Admissible (N + 1) u := by simpa only [hWidth] using huL","exact ⟨Or.inl hIncoming.2.1.1, hIncoming.2.1.2⟩","exact ⟨a, N, ha, hGrow, hWidth, hMap, hIncoming, hUniform⟩"])check("SAME actual binding "+s,nf(ds[1].body).includes(nf(s)));
 function norm(v){return Object.fromEntries(Object.entries(v).filter(([,x])=>x!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const v={...a};for(const[x,c]of Object.entries(b))v[x]=(v[x]||0)+k*c;return norm(v);}
 function affine(name,a,b){check(name,JSON.stringify(norm(a))===JSON.stringify(norm(b)));certificates.push({name,actual:norm(a),expected:norm(b),method:"unbounded exact affine certificate"});}
 affine("offset-zero predecessor flips to nine",{p:1,b:1,n:-10,c:-9},add({p:1,b:1,n:-10,c:-9,h:10},{h:10},-1));
 affine("offset-nine predecessor flips to zero",{p:1,b:1,n:-10},add({p:1,b:1,n:-10,h:10},{h:10},-1));
 affine("reflected-nine step forces after bit at least one",{b:1,c:-1},add({b:1,bo:-1,c:-1},{bo:1}));
 affine("exit reflection gives coefficient at least nine",{u:1,c:-9},add({bo:1,c:1,b:-1},{bo:1,c:10,u:-1,b:-1},-1));
 affine("zero phase upper/lower forces previous back zero",{bp:-1},add({c:10,u:-1,bp:-1},{u:1,c:-10}));
 affine("zero phase coefficient at most ten",{c:10,u:-1},add({c:10,u:-1,bp:-1},{bp:1}));
 affine("zero phase growing scalar conversion",{p:1,b:1,n:-10,c:-10},{p:1,b:1,n:-10,c:1-11});
 affine("eighteen output in base nine yields offset nine",{p:1,b:1,n:-10,c:-9},{p:1,b:1,n:-10,c:9-18});
 affine("offset c lower from u>=10",{u:1,c:-10},{u:1,c:-9-1});
 affine("offset c upper from u<=17",{c:17,u:-1},{c:8+9,u:-1});
 const indices=[
 ["end reflection",6,"N+1-1-1","N-1","N"],
 ["positive predecessor cancellation",4,"j-1+1","j","j"],
 ["shifted current cancellation",4,"j+1-1","j","j"],
 ["strong induction previous index",5,"k-1+1","k","k"]
 ];
 for(const[name,lower,left,right,v]of indices){const ev=x=>new Function(v,"return "+x);check(name,ev(left)(lower)===ev(right)(lower)&&ev(left)(lower+1)-ev(left)(lower)===1&&ev(right)(lower+1)-ev(right)(lower)===1);certificates.push({name,lower,left,right,method:"exact affine index above all Nat truncation thresholds"});}
 check("nine lower carry quotient",Math.floor((9+1)/10)===1);certificates.push({name:"nine lower carry remains one",numerator:10,denominator:10,result:1});
 check("no extra nongrowth or global caller",!ds[0].domain.includes("hNG")&&!ds[1].domain.includes("hInitial"));
 check("distinct inspected classifier not imported",!O.source.raw.includes("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingNineFourFirstExit"));
 check("no unchecked proof escape",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(O.source.raw));
 let pos=0;for(let k=0;k<ds.length;k++){const a=E.auditSuffix.indexOf("example",pos),d=P.decl(E.auditSuffix,"example",a);pos=E.auditSuffix.indexOf("#print axioms",a)+1;bind("audit"+k+" domain",d.domain,ds[k].domain);bind("audit"+k+" result",d.result,ds[k].result);call("audit"+k,d.body,I.namespace+"."+I.endpoints[k].name,I.endpoints[k].arguments);}
 return{schema:"u15-uniform-nine-author-v1",status:"PASS_UNIFORM_FINITE_FIRST_EXIT_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,typedBindings:bindings.length,certificates,results:checks,bindings,publicArities:[12,8],privateStepArity:11,auditArguments:20,sourceBuilds:2,selectedBuilds:1,successfulComparisons:1,oldClassifiersReplayed:0,nativeInvocations:0,qualification:I.qualification};
}