function reviewLeadingHighBoundary(I,H,R){
 const checks=[],completeTypes=[];const J=JSON.stringify;
 const eq=(name,a,b)=>checks.push({name,pass:J(a)===J(b)});
 const ok=(name,v)=>checks.push({name,pass:!!v});
 for(const [name,r]of Object.entries(I.origins))eq("whole origin "+name,H.fingerprint(r.body),r.pin);
 for(const f of I.carrier.files)eq("current carrier member "+f.path,H.fingerprint(f.text),f.pin);
 eq("standalone source/carrier",I.source,I.carrier.files.find(f=>f.path.endsWith("Core.lean.txt")).text);
 eq("standalone full audit/carrier",I.audit,I.carrier.files.find(f=>f.path.endsWith("LiteralAudit.lean.txt")).text);
 eq("standalone author/carrier",I.authorBody,I.carrier.files.find(f=>f.path==="CURRENT_SOURCE_AUTHOR.json").text);
 const T=I.types,PT=I.parentTypes,defs={};
 eq("complete eighteen template inventory",Object.keys(T.definitions).sort(),[...Object.keys(PT.definitions),"LeadingHighBoundary","FullHighOrderJoin"].sort());
 for(const [name,d]of Object.entries(T.definitions)){
  const ref=["LeadingHighBoundary","FullHighOrderJoin"].includes(name)?R.defFrom(I.source,name):PT.definitions[name];
  eq("template parameters "+name,d.params,ref.params);
  eq("complete current template "+name,R.normalizer({})(d.ast),R.normalizer({})(ref.ast));
  defs[name]={params:ref.params,ast:ref.ast};
 }
 eq("same exact reader primitive",T.reader.text,I.reader);
 const inline=a=>Array.isArray(a)?a[0]==="id"&&a[1]==="Decimal196Conjecture"?["app",["id","IsLychrel"],["num","196"]]:a.map(x=>Array.isArray(x)?inline(x):x):a;
 const norm=a=>R.normalizer(defs)(inline(a));
 const pairs=[["same_leading_high_boundary",10],["original_first_hit_complete31_high_order_join",1]];
 for(const [name,arity]of pairs){
  const d=R.declaration(I.source,name),l=R.declaration(I.audit,name+"_literal");
  eq("source complete arity "+name,d.groups.length,arity);eq("literal complete arity "+name,l.groups.length,arity);
  for(let k=0;k<arity;k++){eq("literal binder "+name+" "+k,d.groups[k].name,l.groups[k].name);eq("entire literal input "+name+" "+k,norm(d.groups[k].ast),norm(l.groups[k].ast));}
  eq("entire literal result "+name,norm(d.resultAst),norm(l.resultAst));
  completeTypes.push({name,source_inputs:d.groups.map(g=>({name:g.name,type:g.type})),source_result:d.result,literal_inputs:l.groups.map(g=>({name:g.name,type:g.type})),literal_result:l.result});
 }
 const current=R.declaration(I.source,pairs[1][0]),parent=R.declaration(I.parent,"original_first_hit_complete31_correlated_high_join");
 const projected={...defs,FullHighOrderJoin:{params:["N","d","U","L"],ast:R.parse("CorrelatedFirstHighJoin N d U L")}};
 eq("whole parent297 result after left projection",R.normalizer(projected)(inline(current.resultAst)),norm(parent.resultAst));
 const generic=R.declaration(I.source,pairs[0][0]),parentGeneric=R.declaration(I.parent,"same_odd_first_high_nine_corridor");
 for(let k=0;k<10;k++)eq("same generic physical-row input "+k,norm(generic.groups[k].ast),norm(parentGeneric.groups[k].ast));
 let boundary=R.defFrom(I.source,"LeadingHighBoundary").ast;while(boundary[0]==="let")boundary=boundary[3];
 eq("b below c remains first conclusion guard",boundary[2],R.parse("b<c"));
 ok("no extra generic order premise",generic.groups.every(g=>g.name!=="before"));
 function rawDeclaration(body,name){const at=body.search(new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m"));if(at<0)throw Error("raw "+name);const tail=body.slice(at);const m=/\n(?=(?:private )?(?:theorem|def) |#check |#print |end )/.exec(tail);return tail.slice(0,m?m.index:tail.length);}
 const copies=["carry_zero_of_low_prefix","flat_row","reflected_row","admissible_flat_next","first_high_le_reflection"];
 for(const n of copies)eq("exact zero-credit helper copy "+n,rawDeclaration(I.source,n),rawDeclaration(I.parent,n));
 const clean=R.strip(I.source),get=n=>R.declaration(I.source,n).body;
 eq("twelve current declarations",(clean.match(/^(?:private )?(?:theorem|def) /gm)||[]).length,12);
 eq("sole parent import",clean.match(/^import .+$/gm),["import OneEightLow111FirstHitOddHighNineCorridorCore"]);
 eq("source exact queries",clean.match(/^#(?:check|print axioms) .+$/gm),pairs.flatMap(([n])=>["#check "+n,"#print axioms "+n]));
 eq("full audit exact queries",R.strip(I.audit).match(/^#(?:check|print axioms) .+$/gm),pairs.flatMap(([n])=>["#check "+n+"_literal","#print axioms "+n+"_literal"]));
 ok("no trust shortcut or proof hole",!/\b(?:sorry|admit|unsafe|native_decide|axiom)\b/.test(clean));
 ok("no linter weakening",!/\bset_option\s+linter\./.test(clean));
 ok("required namespaces explicit",clean.includes("open DecimalDigits FoldedDecimal Lychrel196 NormalizationBridge"));
 eq("prior first-hit supplier invoked once",(get(pairs[1][0]).match(/\boriginal_first_hit_complete31_correlated_high_join\b/g)||[]).length,1);
 ok("SAME actual t N d and first-hit facts retained",get(pairs[1][0]).includes("refine ⟨t,N,d,ht,hcan,hfirst,hpal,?_⟩"));
 ok("same origin and original31 realization retained",get(pairs[1][0]).includes("attach origin A P U V W L i dP sameTime data canonical row"));
 ok("whole prior correlated join retained",get(pairs[1][0]).includes("refine ⟨joined,?_⟩"));
 ok("boundary universally applies to the supplied two minima",get(pairs[1][0]).includes("intro b c firstB firstC")&&!get(pairs[1][0]).includes("exists_first_high"));
 const p=get("physical_leading_boundary");
 ok("positive b from flat terminal carry",p.includes("flatB.symm.trans falseEq")&&p.includes("Nat.noConfusion impossible"));
 ok("room derived from reflected first high",p.includes("first_high_le_reflection B N b")&&p.includes("have room : b+1<N := by omega"));
 ok("previous index has positive boundary proof",p.includes("have pBefore : p<b := by dsimp only [p]; omega")&&p.includes("have previousIndex : N-1-p=N-b := by dsimp only [p]; omega"));
 ok("shared reflected C quotient retained",p.includes("carry C (N-1-p)=(C b+carry C (N-1-b))/10"));
 ok("both D-small indices are actual",p.includes("smallD p pN")&&p.includes("smallD b firstB.1"));
 ok("both C-low facts use same firstC",p.includes("firstC.2.2 b before")&&p.includes("firstC.2.2 p pC"));
 ok("scalar input is internally bounded actual p and b",p.includes("preceding_boundary_scalar (B p) (B b)")&&p.includes("firstB.2.2 p pBefore"));
 const scalar=get("preceding_boundary_scalar");
 ok("closed scalar uses ordinary Fin10 by Fin9 by two bits",scalar.includes("∀ p : Fin 10, ∀ offset : Fin 9")&&scalar.includes("∀ a : Fin 2, ∀ r : Fin 2")&&scalar.includes("    decide"));
 ok("high q offset is recovered before application",scalar.includes("have recover : 10+(q-10)=q := by omega")&&scalar.includes("simp only [recover] at result"));
 for(const key of ["source","full_audit","main","carrier","index","readback"]){const origin={source:"source",full_audit:"audit",main:"author",carrier:"carrier",index:"index",readback:"readback"}[key];eq("descriptor "+key,I.descriptor[key],I.origins[origin].pin);}
 eq("bounded index current entries",I.index.current,I.carrier.files.map(f=>({path:f.path,pin:f.pin})));
 eq("readback current entries",I.readback.current.map(f=>({path:f.path,pin:f.pin})),I.index.current);
 eq("parent source authority",I.descriptor.parent_genuine_peer,I.origins.parentPeer.pin.git_blob_sha1);
 ok("native pending is explicit",I.descriptor.parent_native_status.includes("PENDING")&&I.descriptor.native===0&&I.descriptor.provider_execution===0);
 return{checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),complete_type_inputs:completeTypes,author60:0,author360:0,parent129:0,native:0,provider:0};
}