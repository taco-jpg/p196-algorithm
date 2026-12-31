function reviewNineHighBoundarySource(d,H){
 const checks=[],C=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok){store("nh_root_failed_checks",checks);throw Error(name);}},eq=(a,b)=>H.canon(a)===H.canon(b),ws=s=>s.replace(/\s+/g," ").trim(),fp=H.fingerprint;
 const x=JSON.parse(d.types),parent=JSON.parse(d.parent_types),nom=JSON.parse(d.nominal),api=JSON.parse(d.api),R=new Function(x.reader.text+";return makeTypeReader();")(),nat=new Function(x.explicit_nat_binders.text+";return nat;")(),aliases=new Function(x.zero_argument_alias.text+";return aliases;")(),N=a=>R.normalizer(x.definitions)(nat(aliases(a)));
 C("whole current source and literal",eq(fp(d.source),x.source)&&eq(fp(d.audit),x.audit));C("same exact complete reader",eq(fp(x.reader.text),x.reader.pin)&&x.reader.pin.git_blob_sha1==="4e2bf96be8d4f8c3e11bfc23b455e269a67594fb");C("original Nat and conjecture adapters",eq(fp(x.explicit_nat_binders.text),x.explicit_nat_binders.pin)&&eq(fp(x.zero_argument_alias.text),x.zero_argument_alias.pin)&&d.foundation.includes(x.zero_argument_alias.definition));C("whole original nominal structures",eq(fp(d.nominal),x.nominal_structures));
 const originalInputs=[d.parent_types,d.fourth_types,d.boundary_types,d.original_zero_types,d.original_fourteen_types],newNames=["NineFirstHighPorts","NineMinimalCentre","NineHighBoundary","NineHighBoundaryData","NineHighBoundaryProfiled","FullNineHighBoundaryCases"],origins=new Map([d.source,d.parent,d.fourth,d.boundary,d.original_zero_types,d.original_fourteen_types,d.nominal].map(v=>[fp(v).git_blob_sha1,v]));
 for(const p of x.inherited_type_inputs)C("whole inherited type map "+p.git_blob_sha1,originalInputs.some(b=>eq(fp(b),p)));
 C("58 original maps and six new predicates",Object.keys(x.definitions).length===58&&Object.keys(x.definition_origins).length===58&&eq(x.new_definition_names,newNames));
 for(const[name,v]of Object.entries(x.definitions)){
  const o=x.definition_origins[name],body=origins.get(o.pin.git_blob_sha1);C("whole defining origin "+name,!!body&&eq(fp(body),o.pin));let expected;
  if(newNames.includes(name)){const z=R.defFrom(d.source,name);C("current exact definition selector "+name,(o.selector==="def "+name||(typeof o.raw==="string"&&ws(o.raw)===ws(z.raw.header+":= "+z.raw.body)))&&eq(o.pin,fp(d.source)));expected=z;}
  else if(o.raw){const z=R.defFrom(body,name);C("whole original definition text "+name,ws(o.raw)===ws(z.raw.header+":= "+z.raw.body));expected=z;}
  else if(o.selector==="def "+name){expected=R.defFrom(body,name);C("whole original source definition selector "+name,o.pin.git_blob_sha1==="af0f6652e8eed3172473518490e9d8bdbfcd5d36");}
  else if(o.selector){const z=JSON.parse(body);C("complete original template selector "+name,o.selector==="definitions."+name&&!!z.definitions[name]);expected=z.definitions[name];}
  else{const qualified={FullProfiledRun:"Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun",ProfiledRun:"Direct196Nongrowth.ProfiledFrontier.ProfiledRun",TerminalGuard:"Direct196Nongrowth.FullProfiledFrontier.TerminalGuard"}[name];C("original nominal type "+name,!!qualified&&!!nom.structures[name]);expected={params:[],ast:["id",qualified]};}
  C("complete original template body "+name,eq(v.params,expected.params)&&eq(nat(v.ast),nat(expected.ast)));
  if(!newNames.includes(name))C( "unchanged complete NineDeparture parent template "+name,eq(v.params,parent.definitions[name].params)&&eq(nat(v.ast),nat(parent.definitions[name].ast)));
 }
 const names=["same_profiled_fourteen_nine_high_boundary","first_hit_full_nine_high_boundary_cases","not_conjecture_iff_full_nine_high_boundary_frontier"],arities=[9,7,0],ns="Direct196Nongrowth.FirstHitElevenNineHighBoundary",s=R.strip(d.source),a=R.strip(d.audit),reached=new Set();
 function reach(ast){if(!Array.isArray(ast))return;if(ast[0]==="id"&&x.definitions[ast[1]]&&!reached.has(ast[1])){reached.add(ast[1]);reach(x.definitions[ast[1]].ast);}for(const z of ast)if(Array.isArray(z))reach(z);}
 C("exact three public theorem declarations",eq([...s.matchAll(/^theorem\s+(\w+)/gm)].map(v=>v[1]),names));C("exact three complete literals",eq([...a.matchAll(/^theorem\s+(\w+)/gm)].map(v=>v[1]),names.map(n=>n+"_literal")));
 C("sole exact NineDeparture parent import",eq([...s.matchAll(/^import\s+(\S+)/gm)].map(v=>v[1]),["Actual196FirstHitElevenNineDepartureCore"]));C("sole original target audit import",eq([...a.matchAll(/^import\s+(\S+)/gm)].map(v=>v[1]),["Actual196FirstHitElevenNineHighBoundaryCore"]));
 for(let i=0;i<names.length;i++){const n=names[i],u=R.declaration(d.source,n),v=R.declaration(d.audit,n+"_literal"),rec=x.interfaces[i];C("complete original caller arity "+n,u.groups.length===arities[i]&&v.groups.length===arities[i]&&rec.arity===arities[i]);C("whole original header "+n,rec.name===n&&ws(rec.header)===ws(u.header));for(let j=0;j<u.groups.length;j++){C("complete caller hypothesis "+n+"/"+j,u.groups[j].name===v.groups[j].name&&eq(N(u.groups[j].ast),N(v.groups[j].ast)));reach(aliases(u.groups[j].ast));}C("fully expanded same conclusion "+n,eq(N(u.resultAst),N(v.resultAst)));reach(aliases(u.resultAst));C("direct original application "+n,ws(v.body)===ws("by exact "+ns+"."+n+" "+u.groups.map(g=>g.name).join(" ")));}
 C("all55 reached original templates",reached.size===55&&eq([...reached].sort(),[...x.reached].sort()));C("three unused nominal templates disclosed",eq(Object.keys(x.definitions).filter(n=>!reached.has(n)).sort(),["NongrowthRun","ProfiledRun","TerminalGuard"].sort())&&eq(x.unused.sort(),["NongrowthRun","ProfiledRun","TerminalGuard"].sort()));
 for(const[tag,body,namespace,suffix]of[["source",s,ns,""],["audit",a,ns+"LiteralAudit","_literal"]]){C("six complete ordered outputs "+tag,eq(body.split("\n").map(v=>v.trim()).filter(v=>v.startsWith("#")),names.flatMap(n=>["#check "+namespace+"."+n+suffix,"#print axioms "+namespace+"."+n+suffix])));C("strict fixed options "+tag,eq([...body.matchAll(/^set_option[^\n]+/gm)].map(v=>ws(v[0])),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 8000000"]));C("no trust bypass "+tag,!/\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b|#eval|#reduce/.test(body));}
 for(const h of api.headers){C("complete called API source "+h.name,eq(fp(d[h.input]),h.pin));C("whole original called API header "+h.name,ws(R.declaration(d[h.input],h.name).header)===ws(h.header));}
 function fields(ast){C("same outer r existential",ast[0]==="bind"&&ast[1]==="∃"&&ast[2]==="r");ast=ast[4];C("same count existential",ast[0]==="bind"&&ast[1]==="∃"&&ast[2]==="count");ast=ast[4];const out=[];while(ast[0]==="op"&&ast[1]==="∧"){out.push(ast[2]);ast=ast[3];}out.push(ast);return out;}
 const old=fields(R.defFrom(d.parent,"NineDepartureData").ast),now=fields(R.defFrom(d.source,"NineHighBoundaryData").ast);
 C("All thirteen same-history fields retained before fourteenth",old.length===13&&now.length===14&&eq(old,now.slice(0,13)));
 const body=n=>R.declaration(d.source,n).body;
 const spans=[
 ["growing_row","Same-row shifted growing emission",["folded_delay_update Q W (j-1)","folded_emission_overflow Q W j inside grow"]],
 ["aligned_high_scalar","Only existing three carry bits split",["rcases bit_cases l lBit","rcases bit_cases h hBit","rcases bit_cases a aBit"]],
 ["first_high_ports","Two exact prior decompositions",["have lastDecomposition","(reductions (b-2) (by omega)).2.1"]],
 ["first_high_ports","Both original balance alternatives",["rcases last.2.2.2 with aligned | exception","have lastBalance"]],
 ["first_high_ports","Original reflected quotient feeds scalar",["alignedLast.trans highPrevious","low matched mask lastDecomposition reflection row high upper"]],
 ["first_high_ports","Complete linked nine port",["⟨qNine,previousSmall,output,lowZero,nextZero,reflected⟩"]],
 ["first_high_ports","Eighteen port keeps previous output one",["have previousOutput : nextColumns Q W (b-1)=1","⟨qEighteen,previousOne,output,previousOutput,nextOne,highOne⟩"]],
 ["first_high_ports","Complete falling coefficient and carries",["have priorTen : Q (b-2)=nextColumns Q W (b-1)+10","⟨qSmall,qNine,priorTen,lastSmall,output,lowBefore,lowOne,nextZero,highZero⟩"]],
 ["minimal_high_centre","Original symmetry fixes middle pair",["qAdmissible.2.2.2.1 b bW","have qSame : Q (b+1)=Q b"]],
 ["minimal_high_centre","Same first C-high lies at centre",["first_high_reflection_bound C L c cAdmissible.2.2.2.1 firstC","have cIndex : c=b+1"]],
 ["minimal_high_centre","Falling middle output is twice Q",["have bCentre : B (b+1)=2*Q b","Nat.mod_eq_of_lt (by omega : Q b<10)"]],
 ["minimal_high_centre","Original flat C-row forces B4 and Q2",["have cRow : C (b+1)=2*(B (b+1)+carry B (b+1))","have bFour : B (b+1)=4","have qTwo : Q b=2"]],
 ["minimal_high_centre","Same centre fixes C10 and D0",["have cTen : C (b+1)=10","have dZero : D (b+1)=0"]],
 ["minimal_high_centre","All seven correlated centre carries",["lowOne,nextZero,qAfter,bLow,bAfter,cLow,cAfter⟩"]],
 [names[0],"Whole parent and identical r/count retained",["same_profiled_fourteen_nine_departure\n    t L W d e g incoming grow profile","refine ⟨parent,?_⟩","oneResult,nineResult,thirdResult,boundaryResult,fourthResult,departureResult,?_⟩"]],
 [names[0],"Existing departure supplies width without new premise",["departureResult one fourteen b c firstB firstC before high","_ports,_zeros,room,_adjacent"]],
 [names[0],"Actual incoming and output canonical rows",["canonical_admissible (orbit 196 (t-3)) g W incoming","canonical_admissible (orbit 196 (t-3+1)) e L profile.profiled.run.start"]],
 [names[0],"Physical ports preserve same b and b-1",["simpa only [NineFirstHighPorts,physical b firstB.1,\n      physical (b-1) lastL]"]],
 [names[0],"Same actual profile supplies two flat rows",["profile.profiled.run.zero 0 (by decide)","profile.profiled.run.zero 1 (by decide)"]],
 [names[0],"B12 selects falling Q2 without witness replacement",["have qTwo : Q b=2 := Nat.add_right_cancel (output.symm.trans twelve)","exact ⟨qTwo,previous,prior,lastSmall,lowBefore,lowOne,nextZero,highZero⟩"]],
 [names[0],"Non12 strict width uses identical centre result",["strict_after_tight_exclusion W b room","(fun tight => notTwelve (centre tight).2.2.2.1)"]],
 [names[1],"Whole unconditional seven-input wrapper",["first_hit_full_nine_departure_cases\n    t L d ht canonical first palindrome","exact same_profiled_fourteen_nine_high_boundary t L W d e g incoming grow profile"]],
 [names[2],"Original zero-input conjecture equivalence",["exists_first_hit_canonical_of_not_conjecture notConjecture","exact conjecture (t+1) palindrome"]]
 ];
 for(const[n,label,ss]of spans)C(label,ss.every(v=>body(n).includes(v)));
 C("Exact scalar input hypotheses retained",["(_low : l=(y+s)/10)","(_reflection : h=(x+a)/10)","(_row : v=(x+l)%10+(y+h)%10)"].every(v=>R.declaration(d.source,"aligned_high_scalar").header.includes(v)));
 C("Exact falling reflected zero and row",["(_reflection : (x+a)/10=0)","(_row : v=(x+1)%10+9)","x≤2 ∧ v=x+10"].every(v=>R.declaration(d.source,"falling_high_scalar").header.includes(v)));
 C("Both high central alternatives separately contradict18",body("minimal_high_centre").split("exact False.elim (forbidden (b+1) nextL impossible)").length===3);
 C("Original ThreeProfile supplies forbidden18",body(names[0]).includes("(profile.profiled.three rfl i inside).2.2.2.2.2")&&nom.structures.ThreeProfile.raw.includes("columnSum e L i ≠ 18"));
 C("No inverse enumeration or finite simulation",!/\b(?:noPred2|ovTailPred2|overflowPred|two_step_preimages|decide_cbv|Fin)\b/.test(s));
 return {schema:"p196-root-genuine-nine-high-boundary-source-review-v1",status:"PASS_CURRENT_EXACT_SOURCE_AND_COMPLETE_LITERAL_INTERFACES",checks,current_comparisons:checks.length,source:fp(d.source),full_literal_audit:fp(d.audit),interfaces:names.map((name,i)=>({name,arity:arities[i]})),source_query_count:6,full_query_count:6,reached_templates:55,same_history_fields_retained:13,old_suites_repeated:0,finite_experiments:0,native_execution:0,provider_execution:0};
}