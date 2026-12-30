function review297(I,H,R){
 const checks=[],types=[];
 const J=x=>JSON.stringify(x);
 const put=(name,ok,detail=null)=>checks.push({name,pass:!!ok,detail});
 const same=(name,a,b)=>put(name,J(a)===J(b));
 for(const [name,r] of Object.entries(I.origins)) same("whole origin "+name,H.fingerprint(r.body),r.pin);
 const S=I.source,A=I.audit,T=I.types,C=I.carrier;
 for(const f of C.files) same("current carrier member "+f.path,H.fingerprint(f.text),f.pin);
 same("standalone source equals carrier",C.files.find(f=>f.path.endsWith("Core.lean.txt")).text,S);
 same("standalone audit equals carrier",C.files.find(f=>f.path.endsWith("LiteralAudit.lean.txt")).text,A);
 same("standalone author equals carrier",C.files.find(f=>f.path==="CURRENT_SOURCE_AUTHOR.json").text,I.authorBody);
 same("reader primitive bytes",T.reader.text,I.reader);
 const expectedDefinitions=["Admissible","FirstHigh","OddHighNineCorridor","IsLychrel","Palindrome","Canonical","Original31Data","AncestorPhase","Matched","LowerMismatch","UpperMismatch","NineBoundary","FutureBoundary","CorrelatedFirstHighJoin","SelectedFirstHitJoin","EarlierHighWitnesses"];
 same("all sixteen definition keys",Object.keys(T.definitions).sort(),expectedDefinitions.slice().sort());
 const defs={};
 for(const name of expectedDefinitions){
  let ref;
  if(["FirstHigh","OddHighNineCorridor","CorrelatedFirstHighJoin"].includes(name)) ref=R.defFrom(S,name);
  else if(["Original31Data","SelectedFirstHitJoin","EarlierHighWitnesses"].includes(name))ref=R.defFrom(I.parentSource,name);
  else if(I.supplement.templates[name])ref=I.supplement.templates[name];
  else {const p=I.parentTypes.definition_templates[name];ref=p.parser_body_override
    ?{params:p.parameters,ast:R.parse(p.parser_body_override)}
    :R.defFrom(p.raw_definition,name);}
  same("template parameters "+name,T.definitions[name].params,ref.params);
  same("complete template AST "+name,R.normalizer({})(T.definitions[name].ast),R.normalizer({})(ref.ast));
  defs[name]={params:ref.params,ast:ref.ast};
 }
 for(const name of ["Admissible","Canonical"]){
  const d=R.defFrom(I.foundation,name);
  same("raw Foundation definition "+name,R.normalizer({})(d.ast),R.normalizer({})(defs[name].ast));
 }
 put("raw Foundation Palindrome definition",I.foundation.includes("def Palindrome (n : Nat) : Prop := reverse10 n = n"));
 put("raw Foundation conjecture and IsLychrel definitions",I.foundation.includes("def Decimal196Conjecture : Prop := IsLychrel 196")&&I.foundation.includes("∀ k : Nat, ¬ Palindrome (orbit n k)"));
 const inline=a=>Array.isArray(a)?a[0]==="id"&&a[1]==="Decimal196Conjecture"?["app",["id","IsLychrel"],["num","196"]]:a.map(x=>Array.isArray(x)?inline(x):x):a;
 const norm=a=>R.normalizer(defs)(inline(a));
 const pairs=[["same_odd_first_high_nine_corridor",10],["original_first_hit_complete31_correlated_high_join",1]];
 for(const [name,arity]of pairs){
  const d=R.declaration(S,name),l=R.declaration(A,name+"_literal");
  same("source complete arity "+name,d.groups.length,arity);
  same("literal complete arity "+name,l.groups.length,arity);
  for(let k=0;k<arity;k++){
   same("input binder "+name+" "+k,d.groups[k].name,l.groups[k].name);
   same("complete input type "+name+" "+k,norm(d.groups[k].ast),norm(l.groups[k].ast));
  }
  same("entire literal result "+name,norm(d.resultAst),norm(l.resultAst));
  types.push({name,source_inputs:d.groups.map(g=>({name:g.name,type:g.type})),source_result:d.result,literal_inputs:l.groups.map(g=>({name:g.name,type:g.type})),literal_result:l.result});
 }
 const selected=R.defFrom(S,"CorrelatedFirstHighJoin"),projected={...defs,CorrelatedFirstHighJoin:{params:selected.params,ast:R.parse("SelectedFirstHitJoin N d U L")}};
 const current=R.declaration(S,pairs[1][0]),parent=R.declaration(I.parentSource,"original_first_hit_complete31_high_join");
 same("whole selected first-hit parent under left projection",R.normalizer(projected)(inline(current.resultAst)),norm(parent.resultAst));
 const generic=R.declaration(S,pairs[0][0]);
 put("generic entry takes no odd/order hypothesis",generic.groups.every(g=>!["before","odd"].includes(g.name)));
 const corridor=R.defFrom(S,"OddHighNineCorridor").ast;
 let tail=corridor;while(tail[0]==="let")tail=tail[3];
 same("first conclusion guard c below b",tail[2],R.parse("c<b"));
 same("second conclusion guard odd C at c",tail[3][2],R.parse("C c%2=1"));
 for(const name of ["carry_bounded","folded_emission_no_overflow","admissible_next"]){
  same("complete current Foundation API "+name,R.declaration(I.foundation,name).header,T.foundation_api_headers[name]);
 }
 const clean=R.strip(S);
 same("sole import",clean.match(/^import .+$/gm),["import OneEightLow111Complete31FirstHitJoinCore"]);
 same("source exact query inventory",clean.match(/^#(?:check|print axioms) .+$/gm),pairs.flatMap(([n])=>["#check "+n,"#print axioms "+n]));
 same("audit exact query inventory",R.strip(A).match(/^#(?:check|print axioms) .+$/gm),pairs.flatMap(([n])=>["#check "+n+"_literal","#print axioms "+n+"_literal"]));
 put("no proof holes or trust shortcuts",!/\b(?:sorry|admit|unsafe|native_decide|axiom)\b/.test(clean));
 put("no linter weakening",!/\bset_option\s+linter\./.test(clean));
 put("explicit Foundation namespaces",/^open DecimalDigits FoldedDecimal Lychrel196 NormalizationBridge$/m.test(clean));
 const get=n=>R.declaration(S,n).body;
 put("accepted row law reused directly",get("flat_row").includes("exact folded_emission_no_overflow q N j hj symmetric flat"));
 put("C admissibility internally derived",get("admissible_flat_next").includes("admissible_next q N admissible")&&get("physical_odd_corridor").includes("admissible_flat_next B N admissibleB flatB"));
 put("minimal highs found separately",get(pairs[1][0]).includes("exists_first_high B (L+1) highs.1")&&get(pairs[1][0]).includes("exists_first_high C (L+1) highs.2"));
 same("selected parent supplier called once",(get(pairs[1][0]).match(/\boriginal_first_hit_complete31_high_join\b/g)||[]).length,1);
 put("same global witness tuple retained",get(pairs[1][0]).includes("refine ⟨t,N,d,ht,hcan,hfirst,hpal,?_⟩")&&get(pairs[1][0]).includes("attach origin A P U V W L i dP sameTime data canonical row"));
 put("same selected row join retained",get(pairs[1][0]).includes("exact ⟨joined,b,c,firstB,firstC,"));
 put("well-founded high minimization uses core Nat recursor",get("exists_first_high").includes("induction b using Nat.strongRecOn")&&!get("exists_first_high").includes("strong_induction_on"));
 put("corridor proof retains reflected rho",get("physical_odd_corridor").includes("let rho := carry C (N-1-c)")&&get("physical_odd_corridor").includes("carry C (N-k)=rho"));
 put("induction base is c plus one",get("physical_odd_corridor").includes("have initial : State (c+1)")&&get("physical_odd_corridor").includes("have byDistance : ∀ d, c+1+d≤b → State (c+1+d)"));
 put("interior interval excludes endpoint",get("physical_odd_corridor").includes("have rows : ∀ k, c<k → k<b →"));
 put("endpoint state uses same b",get("physical_odd_corridor").includes("have endpointState := states b before (Nat.le_refl b)"));
 put("room derived from symmetry and order",get("physical_odd_corridor").includes("first_high_le_reflection B N b")&&get("physical_odd_corridor").includes("have room : b+1<N := by omega"));
 put("entry scalar is bounded ordinary decide",get("odd_high_low_source").includes("∀ q : Fin 10, ∀ a : Fin 2, ∀ r : Fin 2")&&get("odd_high_low_source").includes("    decide"));
 put("endpoint scalar is bounded ordinary decide",get("endpoint_row").includes("∀ q : Fin 19, ∀ a : Fin 2, ∀ r : Fin 2, ∀ rho : Fin 2")&&get("endpoint_row").includes("    decide"));
 const desc=I.descriptor,idx=I.index,rb=I.readback;
 for(const [field,key] of [["source","source"],["full_audit","audit"],["main","author"],["carrier","carrier"],["index","index"],["readback","readback"]])same("descriptor "+field,desc[field],I.origins[key].pin);
 same("bounded current index",idx.current,C.files.map(f=>({path:f.path,pin:f.pin})));
 same("readback current members",rb.current.map(x=>({path:x.path,pin:x.pin})),idx.current);
 same("parent genuine peer",desc.parent_genuine_peer,I.origins.parentPeer.pin.git_blob_sha1);
 put("native dependency status retained",desc.parent_native_status.includes("PENDING")&&desc.native===0&&desc.provider_execution===0&&desc.registry===0&&desc.ref===0);
 return{checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failures:checks.filter(x=>!x.pass),complete_type_inputs:types,native_execution:0,author_suite_execution:0,historical_suite_execution:0,scalar_enumeration_execution:0};
}