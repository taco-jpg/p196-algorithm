function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const checks=[],bindings=[],certificates=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings,certificates};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
 function exact(name,a){const p=pin(a.raw);for(const k of["git_blob","bytes","sha256"])check(name+" "+k,p[k]===a.pin[k]);}
 for(const[k,v]of Object.entries(O))exact("output "+k,v);
 for(const d of I.dependencies)exact(d.role,d.artifact);
 exact("Foundation",I.foundation);exact("old source",I.parentSource);exact("old audit",I.parentAudit);exact("exact delta",A.delta);
 const D=JSON.parse(A.delta.raw),apply=new Function("return ("+D.applyRecipe+");")();
 check("whole source forward",apply(I.parentSource.raw,D.sourceOps)===O.source.raw);
 check("whole source inverse",apply(O.source.raw,D.sourceOps,true)===I.parentSource.raw);
 check("whole audit forward",apply(I.parentAudit.raw,D.auditOps)===O.audit.raw);
 check("whole audit inverse",apply(O.audit.raw,D.auditOps,true)===I.parentAudit.raw);
 check("old audit prefix literal",O.audit.raw.startsWith(I.parentAudit.raw));
 const ds=I.endpoints.map(e=>P.decl(O.source.raw,"theorem "+e.name)),old=I.endpoints.slice(0,3).map(e=>P.decl(I.parentSource.raw,"theorem "+e.name));
 for(let k=0;k<ds.length;k++){const e=I.endpoints[k],d=ds[k];bind("endpoint"+k+" header",d.header,e.header);bind("endpoint"+k+" selected proof",d.body,I.pieces[e.key+"Proof"]);check("endpoint"+k+" ordered arguments",d.names.join(",")===e.arguments.join(","));check("endpoint"+k+" axiom query",O.source.raw.includes("#print axioms "+e.name)&&O.audit.raw.includes("#print axioms "+I.namespace+"."+e.name));}
 check("all six full endpoints",ds.map(d=>d.names.length).join(",")==="6,7,8,6,7,8");
 for(let k=0;k<3;k++)bind("old full public header literal"+k,ds[k].header,old[k].header);
 bind("old global proof literal",ds[2].body,old[2].body);
 const oldNine=P.decl(I.parentSource.raw,"private theorem incoming_offset_nine"),newNine=P.decl(I.pieces.boundary,"private theorem incoming_offset_nine");
 bind("old boundary9 header literal",newNine.header,oldNine.header);bind("old boundary9 body literal",newNine.body,oldNine.body);
 check("all private blocks literal",O.source.raw.includes(I.privateOrder.map(k=>I.pieces[k]).join("\n")));
 const core=P.decl(I.pieces.initial.replace(":=\nby",":= by"),"private theorem one_seven_fifteen_initial_ports");
 check("shared prefix core full6",core.names.length===6);
 const prefix=old[0].body.slice(0,old[0].body.indexOf("  have hThird :=")).replace("hPrefix.2.2.1, hFirst.1","hPrefix.2.2, hFirst.1");
 bind("initial proof extracted exactly",core.body,prefix+"  exact ⟨hP0, hFirst, hSecond⟩");
 bind("old physical suffix literal",ds[0].body.slice(ds[0].body.indexOf("  have hThird :=")),old[0].body.slice(old[0].body.indexOf("  have hThird :=")));
 const lift=P.decl(I.pieces.predecessor,"private theorem canonical_outer_one_predecessor");
 check("canonical lift exact6",lift.names.length===6);
 bind("canonical lift domain",""+lift.domain,"(n : Nat) (d : Nat → Nat) (L : Nat) (hn : 0<n) (hd : Canonical (step n) d L) (hOuter : columnSum d L 0=1)");
 bind("canonical lift only bounded map",lift.result,"∃ (p : Nat → Nat) (N : Nat), Canonical n p N ∧ carry (columnSum p N) N=1 ∧ N+1=L ∧ ∀ i, i<L → nextColumns (columnSum p N) N i=columnSum d L i");
 check("no canonical helper proof copied",!O.source.raw.includes("value_injective")&&!O.source.raw.includes("decimalLength_of_canonical"));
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
 call("shared prefix",ds[3].body,"one_seven_fifteen_initial_ports",["p","N","hp","(by omega)","hGrow","hPrefix"]);
 call("old physical now uses same core",ds[0].body,"one_seven_fifteen_initial_ports",["p","N","hp","(by omega)","hGrow","⟨hPrefix.1, hPrefix.2.1, hPrefix.2.2.1⟩"]);
 let at=0;for(const c of[1,2])at=call("admitted offset c"+c,ds[3].body,I.newCalls.oldOffsetName,["p","N","3","9",String(c),"(backCarry p N 2)","hp","⟨by decide, by omega⟩","hGrow","(by change p 2 = 9 + 9 * backCarry p N 2; exact hSecond.1)","hSecond.2","rfl",c===1?"(by change nextColumns p N 3 = 10; exact hTen)":"(by change nextColumns p N 3 = 11; exact hEleven)","(by decide)"],at);
 at=0;for(const b of[0,1,2])at=call("existing upper B"+b,ds[3].body,I.newCalls.oldUpperName,["p","(nextColumns p N)","N","3",String(b),"hp","hGrow","rfl","(by omega)",b===0?"(by have he := hZero.1; omega)":"(by have he := hMatched.1; omega)"],at);
 call("new zero boundary",ds[3].body,"incoming_offset_zero",["(p 3)","(backCarry p N 4)","(backCarry p N 3)","(carry p 4)","(hp.2.2.1 3 (by omega))","(carry_bounded p N hp.2.2.1 (N - 4) (by omega))","hBack","hBalance"]);
 for(const c of I.newCalls.smallCanonical)call("new canonical "+c.theorem,ds[4].body,c.theorem,c.arguments);
 for(const c of I.newCalls.smallGlobal)call("new global "+c.theorem,ds[5].body,c.theorem,c.arguments);
 call("old canonical shared lift",ds[1].body,"canonical_outer_one_predecessor",["n","d","L","hn","hd","hPrefix.1"]);
 for(const c of[
 ["canonical_exists",["n","hn"]],
 ["NormalizationBridge.canonical_admissible",["n","p","N","hp"]],
 ["representation_next",["n","p","q","N","hp","(fun _ _ => rfl)"]],
 ["DecimalPrefixObstruction.canonical_columns_agree",["(step n)","v","d","(nextWidth q N)","L","hv","hd"]],
 ["DecimalPrefixObstruction.no_overflow_outer_ge_two",["q","N","hq","hZero"]]
 ])call("shared lift "+c[0],lift.body,c[0],c[1]);
 const dep=role=>I.dependencies.find(d=>d.role===role).artifact.raw;
 const up=P.decl(dep("existing older matched upper bound"),"theorem growing_next_bound_of_matched_previous");
 check("existing upper exact10",up.names.length===10);
 bind("upper matched premise",up.groups.at(-1).type,"x i≤B+9*backCarry x N i");
 bind("upper exact dependent conclusion",up.result,"w (i+1)+backCarry x N i≤B+10");
 const op=P.decl(dep("admitted matched offset14"),"theorem physical_matched_growing_offset");
 check("all new offsets remain1..8",I.newCalls.offsets.every(c=>1<=c&&c<=8)&&op.names.length===14);
 const z=P.decl(I.pieces.zero,"private theorem incoming_offset_zero");
 check("zero boundary exact8",z.names.length===8);
 bind("zero boundary premises",z.domain,"(a delta back lowNext : Nat) (ha : a≤18) (hDelta : delta≤1) (hBack : back=(a+delta)/10) (hBalance : a+back=10*lowNext)");
 bind("zero boundary result",z.result,"a=9*back ∧ lowNext=back");
 let assignments=0;const zeroRows=[];
 for(let a=0;a<=18;a++)for(let delta=0;delta<=1;delta++){
  assignments++;const back=Math.floor((a+delta)/10),v=a+back;
  if(v%10)continue;const low=v/10;zeroRows.push({a,delta,back,low});
  check("NEW offset0 row "+a+"/"+delta,a===9*back&&low===back);
 }
 check("zero edge keeps both0/9",zeroRows.some(r=>r.a===0)&&zeroRows.some(r=>r.a===9));
 certificates.push({name:"NEW zero boundary only",assignments,matching:zeroRows,oldOffsetProofReplay:false});
 for(let b2=0;b2<=1;b2++)if(Math.floor((9+b2)/10)===1)check("nine phase forces previous high phase "+b2,b2===1&&9+9*b2===18);
 function norm(v){return Object.fromEntries(Object.entries(v).filter(([,x])=>x!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const v={...a};for(const[x,c]of Object.entries(b))v[x]=(v[x]||0)+k*c;return norm(v);}
 function sub(a,x,b){const c=a[x]||0,v={...a};delete v[x];return add(v,b,c);}
 function affine(name,a,b){check(name,JSON.stringify(norm(a))===JSON.stringify(norm(b)));certificates.push({name,actual:norm(a),expected:norm(b),method:"exact unbounded linear substitution"});}
 const g3={u3:1,l4:10,b2:10,p3:-1,p2:-1,l3:-1,b3:-1};
 const g3s=sub(sub(sub(g3,"u3",{constant:9}),"p2",{constant:9,b2:9}),"l3",{b2:1});
 affine("new zero balance from exact growing equation",g3s,{l4:10,p3:-1,b3:-1});
 const g4={u4:1,l5:10,b3:10,p4:-1,p3:-1,l4:-1,b4:-1};
 const g4s=sub(sub(g4,"p3",{constant:2,b3:9}),"l4",{b3:1});
 const col=sub({out4:1,l5:10,p4:-1,l4:-1},"l4",{b3:1});
 const diff=add(g4s,col,-1);
 affine("new c2 following balance",diff,{u4:1,out4:-1,b3:1,b4:-1,constant:-2});
 affine("c2 lower as sum of nonnegative terms",diff,add({u4:1,constant:-1},{out4:1,b4:1,constant:1,b3:-1},-1));
 affine("global reflected lower9 certificate",{u4:1,constant:-9},add({u4:1,b5:1,constant:-10},{constant:1,b5:-1}));
 function branch(result){const top=P.prop(result);check("same head and existential",top.kind==="and"&&top.right.kind==="exists");bind("same head",top.left.raw,"ExistingHeadRefinement t ell W d e g");const ex=P.prop(top.right.body.raw);check("same history conjunction",ex.kind==="and");bind("same history",ex.left.raw,"EarlierHistory t W g p L");let b=ex.right;for(const v of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("same conditional arrow",b.kind==="arrow");bind("same inlet "+v,b.left.raw,v);b=b.right;}return b;}
 bind("same original global domain",ds[5].domain,ds[2].domain);
 const oldEnd=branch(ds[2].result),newEnd=branch(ds[5].result);
 check("whole old consequent grouped",newEnd.kind==="and");bind("entire old result retained",newEnd.left.raw,oldEnd.raw);
 const rs=P.spine(newEnd.right),es=["columnSum p L 3=9 → 9≤columnSum p L 4 ∧ columnSum p L 4≤10","columnSum p L 3=10 → columnSum p L 4≤11","columnSum p L 3=11 → 1≤columnSum p L 4 ∧ columnSum p L 4≤12"];
 check("exact three new conditional bounds",rs.length===3);rs.forEach((r,k)=>bind("new original-domain bound"+k,r.raw,es[k]));
 const phy=P.spine(P.prop(ds[3].result));check("physical retains initial plus3 implications",phy.length===4);bind("initial result retained",phy[0].raw,core.result);
 for(let k=1;k<=3;k++){check("new physical case"+k+" conditional",phy[k].kind==="arrow");bind("physical output choice"+k,phy[k].left.raw,"nextColumns p N 3="+String(k+8));}
 const zero=P.spine(phy[1].right);check("zero has all four grouped fields",zero.length===4);
 bind("zero phase not discarded",zero[1].raw,"p 3=0 ∨ p 3=9");
 bind("zero high predecessor correlation",zero[2].raw,"p 3=9 → p 2=18");
 bind("zero correlated upper",zero[3].raw,"nextColumns p N 4+backCarry p N 3≤10");
 bind("canonical zero last projection",P.project(phy[1].right,[2,2,2]).raw,zero[3].raw);
 bind("canonical ten upper projection",P.project(phy[2].right,[2]).raw,"nextColumns p N 4+backCarry p N 3≤11");
 bind("canonical eleven lower projection",P.project(phy[3].right,[2,1]).raw,"1≤nextColumns p N 4");
 bind("canonical eleven upper projection",P.project(phy[3].right,[2,2]).raw,"nextColumns p N 4+backCarry p N 3≤12");
 function defBody(raw,name){const a=raw.search(new RegExp("\\bdef\\s+"+name+"(?=\\s|\\()"));if(a<0)throw Error("def "+name);const b=raw.indexOf(":=",a),e=raw.indexOf("\n\n",b);return raw.slice(b+2,e<0?undefined:e).trim();}
 const fbody=defBody(dep("selected U15 fourth/fifth parent"),"FourthCases"),four=P.prop(fbody);
 bind("existing nine row reflected-next bit",P.project(four.left,[2,2,1]).raw,"h=1");
 const continued=P.spine(P.prop(defBody(dep("selected U15 fourth/fifth parent"),"FifteenContinuation")));
 check("existing fourth ports remain same positions",continued[2].raw.includes("carry u (L - 4)"));
 check("global uses same fourth port",nf(ds[5].body).includes(nf("rcases hOld.1.1.2.2.1 with hA | hB | hC | hD")));
 check("global bound from exact reflected recurrence",nf(ds[5].body).includes(nf("rw [hIndex, hBack4] at hTransition")));
 check("no added guard or seed",!/(?:hGuard|hPalNext|SeedSelected|Original24Inputs)/.test(ds[5].domain+ds[5].body));
 check("no proof escape",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(O.source.raw));
 let pos=0;for(let k=0;k<I.endpoints.length;k++){const at=O.audit.raw.indexOf("example",pos),a=P.decl(O.audit.raw,"example",at);pos=O.audit.raw.indexOf("#print axioms",at)+1;bind("audit"+k+" domain",a.domain,ds[k].domain);bind("audit"+k+" conclusion",a.result,ds[k].result);call("audit"+k,a.body,I.namespace+"."+I.endpoints[k].name,I.endpoints[k].arguments);}
 return{schema:"u15-incoming-small-author-v1",status:"PASS_NEW_ZERO_BOUNDARY_AND_COMPOSITION_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,typedBindings:bindings.length,results:checks,bindings,certificates,arities:[6,7,8,6,7,8],auditArguments:42,sourceBuilds:1,successfulComparisons:1,oldClassificationReplay:0,oldOffsetReplay:0,native:0,qualification:I.qualification};
}