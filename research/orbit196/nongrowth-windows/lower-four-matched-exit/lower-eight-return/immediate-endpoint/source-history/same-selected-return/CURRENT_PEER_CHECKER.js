function reviewLowerEightImmediate(I,H,R){
 const checks=[],types=[];const J=JSON.stringify;const eq=(n,a,b)=>checks.push({name:n,pass:J(a)===J(b)});const ok=(n,b)=>checks.push({name:n,pass:!!b});
 for(const[n,x]of Object.entries(I.origins))eq("whole origin "+n,H.fingerprint(x.body),x.pin);
 for(const f of I.carrier.files)eq("whole current carrier member "+f.path,H.fingerprint(f.text),f.pin);
 const T=I.types,oldT=I.oldTypes,defs={};const fresh=["ImmediateEndpointPattern","LowerEightImmediateEndpoint","ZeroNineLow100ExitWithImmediateEndpoint","ZeroNineLow100FirstExitWithImmediateEndpoint","FiveFourNineImmediateEndpoint"];
 eq("exact 29 templates",Object.keys(T.definitions).sort(),[...Object.keys(oldT.definitions),...fresh].sort());
 for(const[n,d]of Object.entries(T.definitions)){const ref=fresh.includes(n)?R.defFrom(I.source,n):oldT.definitions[n];eq("template parameters "+n,d.params,ref.params);eq("template whole AST "+n,R.normalizer({})(d.ast),R.normalizer({})(ref.ast));defs[n]={params:ref.params,ast:ref.ast};}
 eq("reused exact type reader",T.reader.text,I.reader);
 const norm=a=>R.normalizer(defs)(a),oldName="same_selected_five_four_nine_lower_eight_high_return",newName="same_selected_five_four_nine_immediate_endpoint";
 const pairs=[oldName,newName],old=R.declaration(I.parent,oldName);
 for(const name of pairs){const d=R.declaration(I.source,name),a=R.declaration(I.audit,name+"_literal");eq(name+" current full22",d.groups.length,22);eq(name+" literal full22",a.groups.length,22);
 for(let k=0;k<22;k++){eq(name+" literal binder "+k,d.groups[k].name,a.groups[k].name);eq(name+" whole literal input "+k,norm(d.groups[k].ast),norm(a.groups[k].ast));}
 eq(name+" complete literal result",norm(d.resultAst),norm(a.resultAst));types.push({name,inputs:d.groups.map(g=>({name:g.name,type:g.type})),result:d.result,literal_inputs:a.groups.map(g=>({name:g.name,type:g.type})),literal_result:a.result});}
 const nd=R.declaration(I.source,newName),od=R.declaration(I.source,oldName);
 eq("whole old result is new left conjunct",norm(nd.resultAst[2]),norm(od.resultAst));eq("new result root is conjunction",nd.resultAst.slice(0,2),["op","∧"]);
 eq("all new inputs identical to parent22",nd.groups.map(g=>[g.name,norm(g.ast)]),old.groups.map(g=>[g.name,norm(g.ast)]));
 eq("retained public header exact",od.header,old.header);eq("retained public proof exact",od.body,old.body);
 const ons="P196.Research.OneEightLow111ZeroNineLow100LowerEightHighReturn",nns="P196.Research.OneEightLow111LowerEightImmediateEndpoint";
 const prefix=I.parent.slice(0,I.parent.indexOf("\n#check ")).replace("namespace "+ons,"namespace "+nns).trimEnd();ok("whole original core prefix retained",I.source.startsWith(prefix));
 const clean=R.strip(I.source),get=n=>R.declaration(I.source,n).body;
 eq("all 40 declaration names",[...clean.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].length,40);
 eq("imports unchanged",clean.match(/^import .+$/gm),R.strip(I.parent).match(/^import .+$/gm));
 eq("source queries",clean.match(/^#(?:check|print axioms) .+$/gm),pairs.flatMap(n=>["#check "+n,"#print axioms "+n]));
 eq("audit queries",R.strip(I.audit).match(/^#(?:check|print axioms) .+$/gm),pairs.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"]));
 ok("no proof hole or native_decide",!/\b(?:sorry|admit|unsafe|native_decide|axiom)\b/.test(clean));ok("no linter suppression",!/set_option\s+linter\./.test(clean));
 const p=get("same_lower_eight_immediate_endpoint");
 ok("same high return retained",p.includes("refine ⟨highReturn,?_⟩"));
 ok("actual immediate equality consumed",p.includes("obtain ⟨returnEq,sevenLe⟩ := immediate qFifteen")&&p.includes("subst returnFinish"));
 ok("same selected matched base retained",p.includes("change Matched P W k base at matched")&&p.includes("change U k=base+10 at uValue"));
 ok("original room supplies k",p.includes("have kW : k<W")&&p.includes("exact ⟨base,by omega,matched,uValue,bIn,cIn,shape,sevenProfile,nineProfile⟩"));
 ok("B and C admissibility derived",p.includes("NormalizationBridge.admissible_next Q L hQ")&&p.includes("NormalizationBridge.admissible_next B N hB"));
 ok("B low derived from actual B5 and prior B1",p.includes("have bFive : B j=5")&&p.includes("change carry B k=(B j+carry B j)/10 at row"));
 ok("C low derived from same B row",p.includes("change C j=(B j+carry B j)%10+(B j+carry B (N-(j+1)))%10 at emit")&&p.includes("change carry C k=(C j+carry C j)/10 at step"));
 ok("R reflected one derived from prior Q15",p.includes("change Q j=14+carry R (L-k) at qCarry"));
 ok("growing B row uses same adjacent Q indices",p.includes("change B k=(Q k+carry Q k)%10+(Q j+carry Q (L-k))%10 at row"));
 ok("current six physical row equalities feed scalar",p.includes("tRow rRow qRow bRow cRow dRow rHigh (hsmall k kN)"));
 const f=get("refine_same_zero_nine_finite_immediate_endpoint");
 ok("same selected first-exit tuple retained",f.includes("obtain ⟨last,startLe,room,frames,edges,exit⟩ := finite")&&f.includes("refine ⟨last,startLe,room,frames,edges,exit,?_⟩"));
 ok("same last B transport consumed",f.includes("same_zero_nine_B_transport P U W L start last"));
 ok("no new finite existence proof",!f.includes("Nat.find")&&!f.includes("finite_matched_return")&&!f.includes("induction "));
 const n=get(newName);ok("whole original result retained",n.includes("refine ⟨whole,?_⟩"));
 ok("full original guards retained",n.includes("intro pOne qEleven uNineBefore qFifteen uFive qFour qNineBefore"));
 ok("selected initial frame carried into refinement",n.includes("⟨last,startLe,room,frames,edges,exit⟩ bCarry bNine"));ok("direct Lower alternative unchanged",n.includes("· exact Or.inr lower"));
 const scalar=get("immediate_endpoint_scalar");ok("only closed table instantiated with original row equations",scalar.includes("exact table rHigh small")&&scalar.includes("⟨base-7,by omega⟩"));
 const closedStart=I.source.indexOf("private theorem immediate_endpoint_closed"),closedEnd=I.source.indexOf("private theorem immediate_endpoint_scalar",closedStart);
 ok("ordinary kernel decide",I.source.slice(closedStart,closedEnd).trim().endsWith(":= by decide"));
 eq("constructor status preserves unadmitted original",I.descriptor.original288_native,"PRE_NATIVE_FAILURE_NO_ADMISSION");eq("current source unentered",I.descriptor.new_source_native,"UNENTERED");
 for(const key of ["source","full_audit","main","carrier","index","readback"]){const n={source:"source",full_audit:"audit",main:"author",carrier:"carrier",index:"index",readback:"readback"}[key];eq("descriptor "+key,I.descriptor[key],I.origins[n].pin);}
 eq("seven current members",I.index.current.map(x=>({path:x.path,pin:x.pin})),I.carrier.files.map(x=>({path:x.path,pin:x.pin})));
 return{checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),complete_types:types,old_suite:0,constructor137:0,native:0,provider:0};
}
