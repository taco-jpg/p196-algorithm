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
 check("whole source forward",I.parentSource.raw.slice(0,-E.sourceFinalOld.length)+E.sourceFinalNew===O.source.raw);
 check("whole source inverse",O.source.raw.slice(0,-E.sourceFinalNew.length)+E.sourceFinalOld===I.parentSource.raw);
 check("whole audit forward",I.parentAudit.raw+E.auditSuffix===O.audit.raw);
 check("whole audit inverse",O.audit.raw.slice(0,-E.auditSuffix.length)===I.parentAudit.raw);
 check("new definition literal",O.source.raw.includes(I.pieces.definitions));
 check("new private literal",O.source.raw.includes(I.pieces.future));
 const ds=I.endpoints.map(e=>P.decl(O.source.raw,"theorem "+e.name));
 ds.forEach((d,k)=>{const e=I.endpoints[k];bind("public"+k+" header",d.header,e.header);bind("public"+k+" proof",d.body,I.pieces[e.key+"Proof"]);check("public"+k+" ordered binders",d.names.join(",")===e.arguments.join(","));check("public"+k+" source axiom query",O.source.raw.includes("#print axioms "+e.name));});
 check("new public arities9/8",ds.map(d=>d.names.length).join(",")==="9,8");
 const future=P.decl(I.pieces.future,"private theorem eleven_two_seven_two_grows_nine");
 check("private exact6",future.names.length===6);
 function defBody(raw,name){const a=raw.search(new RegExp("\\bdef\\s+"+name+"(?=\\s|\\()"));if(a<0)throw Error("def "+name);const b=raw.indexOf(":=",a),e=raw.indexOf("\n\n",b);return raw.slice(b+2,e<0?undefined:e).trim();}
 const dep=role=>I.dependencies.find(d=>d.role===role).artifact.raw;
 const fourth=P.prop(defBody(dep("selected U15 fourth/fifth parent"),"FourthCases")),nine=fourth.left;
 bind("old nine lowerT4",P.project(nine,[2,1]).raw,"l=0");
 bind("old nine Uback4",P.project(nine,[2,2,1]).raw,"h=1");
 bind("old nine G3",P.project(nine,[2,2,2,2,2]).raw,"w=2+2*k+j");
 const cont=P.prop(defBody(dep("selected U15 fourth/fifth parent"),"FifteenContinuation"));
 bind("retained U lower4",P.project(cont,[1]).raw,"carry u 4=1");
 bind("retained R lower4",P.project(cont,[2,1]).raw,"carry (R u L) 4=0");
 const ndef=P.prop(defBody(I.pieces.definitions,"NineFollowing")),fields=P.spine(ndef);
 const expected=["carry (T u L) (L-4)=0","carry (R u L) (L-4)=0","Q u L 3=2","carry u 5=1","carry (T u L) 5=0","carry (R u L) 5=0","T u L 4≤2","R u L 4=2*T u L 4+carry (T u L) (L-5)","R u L 4≤5","u 4=9 → carry u (L-5)=1 ∧ T u L 4=0","u 4=10 → T u L 4=1+carry u (L-5)"];
 check("all eleven fields",fields.length===11);fields.forEach((f,k)=>bind("NineFollowing field"+k,f.raw,expected[k]));
 bind("Q3 field projection",P.project(ndef,[2,2,1]).raw,"Q u L 3=2");
 function branch(result){const top=P.prop(result);check("same head/existential",top.kind==="and"&&top.right.kind==="exists");bind("same head",top.left.raw,"ExistingHeadRefinement t ell W d e g");bind("same witnesses",top.right.binders,"(p : Nat → Nat) (L : Nat)");const e=top.right.body;bind("same history",e.left.raw,"EarlierHistory t W g p L");let r=e.right;for(const s of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("retained conditional inlet",r.kind==="arrow");bind("retained "+s,r.left.raw,s);r=r.right;}return r;}
 const parent=P.decl(I.parentSource.raw,"theorem global_not_nine_fifteen_ten_zero_back"),a=branch(parent.result),b=branch(ds[1].result);
 bind("same original global8",ds[1].domain,parent.domain);
 check("whole old consequence grouped",b.kind==="and");bind("whole old result literal",b.left.raw,a.raw);
 bind("only new nine implication",b.right.raw,"columnSum p L 3=9 → NineFollowing (columnSum p L) L ∧ columnSum e ell 3=9");
 bind("inherited continuation projection",P.project(a,[1,1,1,1]).raw,"FifteenContinuation (columnSum p L) L");
 bind("inherited same nine bounds",P.project(a,[1,2,1]).raw,"columnSum p L 3=9 → 9≤columnSum p L 4 ∧ columnSum p L 4≤10");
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

 let at=call("physical admissibleT",ds[0].body,"NormalizationBridge.admissible_next",["u","L","hu"]);call("physical admissibleR",ds[0].body,"NormalizationBridge.admissible_next",["(T u L)","L","hT"],at);
 at=0;for(const[row,adm]of[["u","hu"],["(T u L)","hT"],["(R u L)","hR"]])at=call("physical after bit "+row,ds[0].body,"carry_bounded",[row,"L",adm+".2.2.1","(L-5)","(Nat.sub_le _ _)"],at);
 at=0;for(const[row,adm]of[["u","hu"],["(T u L)","hT"],["(R u L)","hR"]])at=call("physical reflected4 "+row,ds[0].body,"folded_carry_transition",[row,"L","4","hi",adm+".2.2.2.1"],at);
 at=0;for(const[row,adm,ng]of[["u","hu","hcU"],["(T u L)","hT","hcT"]])at=call("physical NG4 "+row,ds[0].body,"folded_emission_no_overflow",[row,"L","4","hi",adm+".2.2.2.1",ng],at);
 call("future after bit",future.body,"carry_bounded",["q","L","hq.2.2.1","(L-4)","(Nat.sub_le _ _)"]);
 at=0;for(const i of[3,2])at=call("future reflected"+i,future.body,"folded_carry_transition",["q","L",String(i),"(by omega)","hq.2.2.2.1"],at);
 call("future growing identity",future.body,"next_column_overflow_interior",["q","L","3","(by decide)","(by omega)","hq.2.2.2.1","hGrow"]);
 call("global same parent",ds[1].body,"global_not_nine_fifteen_ten_zero_back",["t","ell","W","d","e","g","hCommon","hK3"]);
 at=call("global same U admissible",ds[1].body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-6))","p","L","hp"]);
 call("global same G admissible",ds[1].body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-3))","g","W","hg"],at);
 call("global full9",ds[1].body,"fifteen_nine_following_ports",["u","L","hu","(by omega)","hcU","hcT","hOld.1.1.1.1","hNine","(hOld.1.2.1 hNine).2"]);
 call("global forward E3",ds[1].body,"eleven_two_seven_two_grows_nine",["(columnSum g W)","W","hAdmG","(by omega)","hgrow","⟨hEleven,hTwo,hG2,hG3⟩"]);
 call("global same incoming map3",ds[1].body,"hfull.previous.original.entry.incoming_columns",["3","(by omega)"]);
 for(const s of["have hWL : W = L","have hQMap : ∀ i, i < L → Q u L i = columnSum g W i","(hQMap 3 (by omega)).symm.trans hPhysical.2.2.1","exact hIncoming.symm.trans hEmit","refine ⟨hOld, ?_⟩"])check("actual same-row binding "+s,nf(ds[1].body).includes(nf(s)));
 function norm(v){return Object.fromEntries(Object.entries(v).filter(([,x])=>x!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const v={...a};for(const[x,c]of Object.entries(b))v[x]=(v[x]||0)+k*c;return norm(v);}
 function affine(name,a,b){check(name,JSON.stringify(norm(a))===JSON.stringify(norm(b)));certificates.push({name,actual:norm(a),expected:norm(b),method:"exact unbounded affine certificate"});}
 const yEq={x:2,a:1,y:-1,c:-19},zEq={y:2,b:1,z:-1};
 affine("reflected-one gives x>=9",{x:1,c:-9},add({x:1,a:1,c:-10},{c:1,a:-1}));
 affine("lower numerator x+1<=19",{c:18,x:-1},add({c:10,x:-1},{c:8}));
 affine("reflected numerator x+a<=19",{c:19,x:-1,a:-1},add(add({c:10,x:-1},{c:1,a:-1}),{c:8}));
 affine("two U residues exact linear identity",yEq,add({x:1,c:-9},{x:1,a:1,y:-1,c:-10}));
 affine("V4<=2",{c:2,y:-1},add(add({c:20,x:-2},{c:1,a:-1}),yEq));
 affine("V reflected numerator<=3",{c:3,y:-1,b:-1},add({c:2,y:-1},{c:1,b:-1}));
 affine("two V residues exact R identity",zEq,add({y:1},{y:1,b:1,z:-1}));
 affine("R4<=5",{c:5,z:-1},add(add({c:4,y:-2},{c:1,b:-1}),zEq));
 affine("R reflected numerator<=6",{c:6,z:-1,d:-1},add({c:5,z:-1},{c:1,d:-1}));
 affine("U4nine forces afterU>=1",{a:1,c:-1},{a:1,c:9-10});
 affine("U4nine/afterUone gives V4zero",{y:-1},{y:-1,c:2*9+1-19});
 affine("U4ten gives V4=1+afterU",{a:1,y:-1,c:1},{a:1,y:-1,c:2*10-19});
 affine("Q3two after both reflected-zero",{q:1,c:-2},{q:1,c:-2-2*0-0});
 affine("E3nine exact growing identity",{e:1,c:-9},{e:1,c:10*(0+0)-2-7-0-0});
 const intervals=[["U lower5",10,11,1],["U reflected4",10,11,1],["V reflected4",0,3,0],["R reflected4",0,6,0],["V lower5",0,2,0],["R lower5",0,5,0],["G reflected3",2,3,0],["G reflected2",7,7,0],["G lower1",11,11,1],["G lower2",3,3,0],["G lower3",7,7,0],["G lower4",2,2,0]];
 for(const[name,lo,hi,q]of intervals){check("quotient interval "+name,Math.floor(lo/10)===q&&Math.floor(hi/10)===q);certificates.push({name,lo,hi,quotient:q,method:"universal monotone constant-denominator interval"});}
 check("following V/R bits remain symbolic",fields[7].raw.includes("carry (T u L) (L - 5)")&&!I.pieces.definitions.includes("carry (R u L) (L - 5) ="));
 check("both U4 implications retained",fields[9].kind==="arrow"&&fields[10].kind==="arrow");
 check("no added global seed or guard",!/(?:hGuard|SeedSelected|hPalNext|Original24Inputs)/.test(ds[1].domain+ds[1].body));
 check("no proof escape",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(O.source.raw));
 let pos=0;for(let k=0;k<ds.length;k++){const at=E.auditSuffix.indexOf("example",pos),d=P.decl(E.auditSuffix,"example",at);pos=E.auditSuffix.indexOf("#print axioms",at)+1;bind("audit"+k+" domain",d.domain,ds[k].domain);bind("audit"+k+" result",d.result,ds[k].result);call("audit"+k,d.body,I.namespace+"."+I.endpoints[k].name,I.endpoints[k].arguments);}
 return{schema:"u15-nine-following-author-v1",status:"PASS_NEW_NINE_NECESSARY_PORTS_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,typedBindings:bindings.length,certificates,results:checks,bindings,newPublicArities:[9,8],newAuditArguments:17,sourceBuilds:1,successfulComparisons:1,oldClassificationReplay:0,oldSupplierProofReplay:0,nativeInvocations:0,qualification:I.qualification};
}