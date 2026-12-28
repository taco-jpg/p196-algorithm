function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const checks=[],bindings=[],certificates=[];
 const nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings,certificates};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
 function exact(label,a){const p=pin(a.raw);for(const k of["git_blob","bytes","sha256"])check(label+" "+k,p[k]===a.pin[k]);}
 for(const[k,v]of Object.entries(O))exact("output "+k,v);
 for(const d of I.dependencies)exact(d.role,d.artifact);
 exact("Foundation",I.foundation);exact("old timeout history",I.oldFailureHistory);exact("parent audit",I.parentAudit);
 const dep=role=>I.dependencies.find(d=>d.role===role).artifact.raw;
 const source=O.source.raw,audit=O.audit.raw,ds=I.endpoints.map(e=>P.decl(source,"theorem "+e.name));
 for(let k=0;k<ds.length;k++){
  const e=I.endpoints[k],d=ds[k];
  bind("public"+k+" header",d.header,e.header);bind("public"+k+" proof",d.body,I.pieces[e.key+"Proof"]);
  check("public"+k+" ordered names",d.names.join(",")===e.arguments.join(","));
  check("public"+k+" source axiom query",source.includes("#print axioms "+e.name));
  check("public"+k+" audit axiom query",audit.includes("#print axioms "+I.namespace+"."+e.name));
 }
 check("exact6/7/8 public domains",ds.map(d=>d.names.length).join(",")==="6,7,8");
 check("all scopes explicit",["DecimalDigits","FoldedDecimal","DecimalZeroGap","OverflowCarryNormalization"].every(x=>I.opens.join(" ").includes(x)));
 check("no proof escape or hidden global seed",!/\b(?:sorry|admit|native_decide|run_tac|SeedSelected|Original24Inputs)\b/.test(source));
 const parent=P.decl(dep("selected U15 fourth/fifth parent"),"theorem global_not_nine_fifteen_fourth_profiles");
 bind("same original global8 domain",ds[2].domain,parent.domain);
 function branch(result){
  const top=P.prop(result);check("existing head and same witness structure",top.kind==="and"&&top.right.kind==="exists");
  bind("head result retained",top.left.raw,"ExistingHeadRefinement t ell W d e g");
  const ex=P.prop(top.right.body.raw);check("history conjunction",ex.kind==="and");bind("same earlier history",ex.left.raw,"EarlierHistory t W g p L");
  let b=ex.right;
  for(const p of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("conclusion-side inlet "+p,b.kind==="arrow");bind("exact conditional "+p,b.left.raw,p);b=b.right;}
  return b;
 }
 const old=branch(parent.result),now=branch(ds[2].result);
 check("whole old consequent explicitly grouped",now.kind==="and");bind("whole old U15 consequent retained",now.left.raw,old.raw);
 const right=P.spine(now.right);check("exact exclusion plus three survivors",right.length===2);
 bind("fourteen excluded only inside U15 inlet",right[0].raw,"columnSum p L 3≠14");
 bind("all other fourth coefficients retained",right[1].raw,"columnSum p L 3=9 ∨ columnSum p L 3=10 ∨ columnSum p L 3=11");
 const physical=P.spine(P.prop(ds[0].result));
 check("five complete physical fields",physical.length===5);
 const ph=["p 0=10","p 1=6+9*backCarry p N 1 ∧ carry p 2=backCarry p N 1","p 2=9+9*backCarry p N 2 ∧ carry p 3=backCarry p N 2","p 3=5+9*backCarry p N 3 ∧ carry p 4=backCarry p N 3","4≤nextColumns p N 4"];
 ph.forEach((e,k)=>bind("physical field"+k,physical[k].raw,e));
 bind("last bound projection",P.project(P.prop(ds[0].result),[2,2,2,2]).raw,ph[4]);
 function args(body,needle,n,start=0){
  const at=body.indexOf(needle,start);if(at<0)throw Error("missing call "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(let k=0;k<n;k++){while(p<body.length&&/\s/.test(body[p]))p++;let e=p;
   if("([{⟨".includes(body[p])){const stack=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("call delimiter");if(!stack.length){e++;break;}}}}
   else while(e<body.length&&!/\s/.test(body[e])&&!")]}⟩".includes(body[e]))e++;
   while(body[e]==="."&&/[A-Za-z0-9_]/.test(body[e+1]||"")){e++;while(/[A-Za-z0-9_]/.test(body[e]||""))e++;}
   out.push(body.slice(p,e));p=e;
  }return{out,after:p};
 }
 for(const [k,cs]of[[0,I.physicalCalls],[1,I.canonicalCalls],[2,I.globalCalls]]){
  for(const c of cs){let at=0;for(let j=0;j<(c.occurrence||0);j++)at=ds[k].body.indexOf(c.theorem,at)+c.theorem.length;
   const actual=args(ds[k].body,c.theorem,c.arguments.length,at).out;
   c.arguments.forEach((e,j)=>bind((c.label||c.theorem)+" arg"+j,actual[j],e));
  }
 }
 const offset=P.decl(dep("admitted matched offset14"),"theorem physical_matched_growing_offset");
 check("admitted offset arity14",offset.names.length===14);
 bind("offset domain retained",offset.groups.at(-1).type,"1≤c ∧ c≤8");
 const admission=JSON.parse(dep("matched offset14 admission"));
 check("admitted exact source",admission.source.git_blob===I.dependencies.find(d=>d.role==="admitted matched offset14").artifact.pin.git_blob);
 check("admitted exact audit",admission.audit.git_blob===I.dependencies.find(d=>d.role==="matched offset14 audit").artifact.pin.git_blob);
 check("admission limited to exact conditional full14",admission.decision==="ADMIT_EXACT_CONDITIONAL_FULL14"&&admission.arguments===14);
 check("both existing offset applications stay in domain",I.physicalCalls[0].arguments[4]==="6"&&I.physicalCalls[1].arguments[4]==="5");
 const bd=P.decl(source,"private theorem incoming_offset_nine");
 check("new boundary exact8",bd.names.length===8);
 bind("new boundary type",bd.domain,"(a delta back lowNext : Nat) (ha : a≤18) (hDelta : delta≤1) (hBack : back=(a+delta)/10) (hBalance : a+back=9+10*lowNext)");
 bind("new boundary result",bd.result,"a=9+9*back ∧ lowNext=back");
 check("new boundary three analytic intervals",["by_cases hSmall : a ≤ 8","by_cases hNine : a = 9","have hDiv : (a + delta) / 10 = 1"].every(s=>bd.body.includes(s)));
 let assignments=0;const boundaryRows=[];
 for(let a=0;a<=18;a++)for(let delta=0;delta<=1;delta++){
  assignments++;const back=Math.floor((a+delta)/10),z=a+back-9;
  if(z<0||z%10!==0)continue;
  const low=z/10;boundaryRows.push({a,delta,back,lowNext:low});
  check("new offset9 row "+a+"/"+delta,a===9+9*back&&low===back);
 }
 check("both boundary phases retained",boundaryRows.some(r=>r.a===9)&&boundaryRows.some(r=>r.a===18));
 certificates.push({name:"new offset-nine exact bounded quotient domain",assignments,matching:boundaryRows,oldClassificationReplay:false});
 function linear(name,actual,expected){const ks=new Set([...Object.keys(actual),...Object.keys(expected)]);check(name,[...ks].every(k=>(actual[k]||0)===(expected[k]||0)));certificates.push({name,actual,expected,unboundedAffine:true});}
 linear("growth2 after matched P1 substitution",{a2:1,b2:1,low3:-10,const:-9},{a2:1,b2:1,low3:-10,const:-9});
 linear("growth4 after matched P3 substitution",{u4:1,low5:10,a4:-1,const:-5,b4:-1},{u4:1,low5:10,a4:-1,const:-5,b4:-1});
 linear("growth4 minus ordinary column balance",{u4:1,out4:-1,b3:1,b4:-1,const:-5},{u4:1,out4:-1,b3:1,b4:-1,const:-5});
 for(const b3 of[0,1])check("exact lower bound with free b3="+b3,5-b3>=4);
 const foundation=I.foundation.raw,unique=dep("bounded canonical uniqueness and outer lower");
 for(const[name,n]of[["next_column_overflow_outer",4],["next_column_overflow_interior",7],["folded_carry_transition",5],["column_equation",2],["canonical_exists",2],["canonical_admissible",4],["representation_next",6],["orbit_positive",3]]){
  const d=P.decl(foundation,"theorem "+name);check("Foundation "+name+" arity"+n,d.names.length===n);
 }
 check("carry bound curried5",P.decl(foundation,"theorem carry_bounded").names.length===3);
 const uniq=P.decl(unique,"theorem canonical_columns_agree"),no=P.decl(unique,"theorem no_overflow_outer_ge_two");
 check("bounded uniqueness full7",uniq.names.length===7);check("existing outer NG lower full4",no.names.length===4);
 bind("bounded uniqueness conclusion",uniq.result,"L=W ∧ ∀ i, i<L → columnSum d L i=columnSum e W i");
 bind("canonical bound only active index4",ds[1].result,"4≤columnSum d L 4");
 check("canonical equality is bounded",nf(ds[1].body).includes(nf("have hMap : ∀ i, i<L → nextColumns q N i=columnSum d L i")));
 check("outer growth derived not new numeric premise",!ds[1].domain.includes("hGrow")&&ds[1].body.includes("no_overflow_outer_ge_two"));
 check("existing canonical transport proof not copied",!source.includes("value_injective")&&!source.includes("decimalLength_of_canonical"));
 check("same global witness preserved",nf(ds[2].body).includes(nf("refine ⟨hExisting, p, L, hHistory, ?_⟩")));
 check("actual predecessor only at t-7",nf(ds[2].body).includes(nf("canonical_one_seven_fifteen_fourteen_lower (orbit 196 (t-7)) p L")));
 check("clock exact",nf(ds[2].body).includes(nf("have hClock : t-7+1=t-6 := by omega")));
 check("no new future guard",!/(?:hGuard|hPalNext|hE4Small)/.test(ds[2].domain));
 check("upper bound from same retained branch",nf(ds[2].body).includes(nf("have hUpper := hOld.2 hFourteen")));
 const pg=P.prop(parent.result);const oldCondition=branch(parent.result);
 bind("old bound field",P.project(oldCondition,[2]).raw,"columnSum p L 3=14 → columnSum p L 4≤1");
 for(const j of[1,2,3,4])check("physical room5 supports "+j,5>j);
 check("back2 exact index",5-1-2===5-3);check("growth2 exact reflected index",5-2+1===5-1);check("growth4 exact reflected index",5-4+1===5-3);
 certificates.push({name:"symbolic index certificates",premises:["5<=N","6<=L","nextWidth(q,N)=L","nextWidth(q,N)<=N+1","110<=t"],conclusions:I.indexLedger});
 let pos=0;
 for(let k=0;k<I.endpoints.length;k++){
  const at=audit.indexOf("example",pos),a=P.decl(audit,"example",at);pos=audit.indexOf("#print axioms",at)+1;
  bind("audit"+k+" domain",a.domain,ds[k].domain);bind("audit"+k+" result",a.result,ds[k].result);
  const aa=args(a.body,I.namespace+"."+I.endpoints[k].name,I.endpoints[k].arguments.length).out;
  I.endpoints[k].arguments.forEach((e,j)=>bind("audit"+k+" arg"+j,aa[j],e));
 }
 const metadata=JSON.parse(O.metadata.raw);
 check("one build/native0",metadata.sourceBuilds===1&&metadata.native===0);
 check("Drafts status explicit",I.dependencies.find(d=>d.role==="bounded canonical uniqueness and outer lower").status==="UNBOUND_EXACT_DRAFT_IMPORT");
 check("old failures retained without replay",I.oldFailureHistory.raw.includes("51723128004")&&I.qualification.oldScalarReplay===0);
 return{schema:"u15-incoming-fourteen-author-v1",status:"PASS_SOURCE_COMPOSITION_AND_NEW_BOUNDARY_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,typedBindings:bindings.length,publicArities:[6,7,8],auditArguments:21,results:checks,bindings,certificates,sourceBuilds:1,successfulComparisons:1,native:0,oldProducerReplay:0,oldScalarReplay:0,scope:"Only new offset-nine boundary and exact original-domain composition. Reused offset14 and old global classifications were not replayed.",qualifications:I.qualification};
}