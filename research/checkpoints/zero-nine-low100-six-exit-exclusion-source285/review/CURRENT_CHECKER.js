function current285Review(input,H){
 const {source,audit,parentSource,parentAudit,types}=input;
 const R=eval("("+types.reader.text+")")(),cmp=[],scalar={initial:[],successor:[]},defs={};
 const eq=(a,b)=>H.canon(a)===H.canon(b);
 function ok(id,pass){cmp.push({id,pass:!!pass});if(!pass){store("root285_peer_comparisons",cmp);throw Error("Source285 peer: "+id);}}
 for(const [n,d]of Object.entries(types.definitions))defs[n]={params:d.params,ast:d.ast};
 const norm=R.normalizer(defs);
 const sourceDefs=["ZeroNineLow100ExitWithoutSix","ZeroNineLow100FirstExitWithoutSix","FiveFourNineFiniteReturnWithoutSix"];
 const parentDefs=["ZeroNineLow100Frame","ZeroNineLow100Edge","ZeroNineLow100Exit","ZeroNineLow100FirstExit","FiveFourNineFiniteReturn"];
 for(const [body,names] of [[source,sourceDefs],[parentSource,parentDefs]])for(const name of names){const d=R.defFrom(body,name);ok("actual_definition_"+name,eq({params:d.params,ast:d.ast},defs[name]));}
 const pairs=[
 ["same_zero_nine_low100_finite_exit_without_six","same_zero_nine_low100_finite_exit_without_six_literal","same_zero_nine_low100_has_finite_first_exit","literal_same_zero_nine_low100_has_finite_first_exit",18],
 ["same_selected_five_four_nine_finite_return_without_six","same_selected_five_four_nine_finite_return_without_six_literal","same_selected_five_four_nine_has_finite_low100_return","literal_same_selected_five_four_nine_has_finite_low100_return",22]
 ];
 for(const [sn,an,pn,pan,count]of pairs){const s=R.declaration(source,sn),a=R.declaration(audit,an),p=R.declaration(parentSource,pn),pa=R.declaration(parentAudit,pan);ok(sn+"_complete_telescope_size",s.groups.length===count&&a.groups.length===count&&p.groups.length===count&&pa.groups.length===count);ok(sn+"_exact_input_names",eq(s.groups.map(g=>g.name),a.groups.map(g=>g.name))&&eq(s.groups.map(g=>g.name),p.groups.map(g=>g.name))&&eq(p.groups.map(g=>g.name),pa.groups.map(g=>g.name)));for(let i=0;i<count;i++){ok(sn+"_current_literal_input_"+i,eq(norm(s.groups[i].ast),norm(a.groups[i].ast)));ok(sn+"_retains_parent_input_"+i,eq(norm(s.groups[i].ast),norm(p.groups[i].ast))&&eq(norm(p.groups[i].ast),norm(pa.groups[i].ast)));}ok(sn+"_whole_literal_result",eq(norm(s.resultAst),norm(a.resultAst)));ok(sn+"_retained_parent_full_type",eq(norm(p.resultAst),norm(pa.resultAst)));if(count===22){ok("whole_parent_exact_left_conjunct",s.resultAst[0]==="op"&&s.resultAst[1]==="∧"&&eq(norm(s.resultAst[2]),norm(p.resultAst)));}}
 const forget={...defs,ZeroNineLow100ExitWithoutSix:{params:["P","U","W","L","i"],ast:R.parse("ZeroNineLow100Exit P U W L i")}};
 const nf=R.normalizer(forget);
 ok("same_existential_and_interval_under_forgetting",eq(nf(R.parse("ZeroNineLow100FirstExitWithoutSix P U W L start")),norm(R.parse("ZeroNineLow100FirstExit P U W L start"))));
 ok("same_guarded_return_under_forgetting",eq(nf(R.parse("FiveFourNineFiniteReturnWithoutSix P U W L finish")),norm(R.parse("FiveFourNineFiniteReturn P U W L finish"))));
 const refined=R.declaration(source,"refine_existing_finite").body;
 ok("same_selected_finite_witness_is_reused",refined.includes("obtain ⟨finish,startLe,room,frames,edges,exit⟩ := finite")&&refined.includes("refine ⟨finish,startLe,room,frames,edges,exit,?_,notSix⟩"));
 ok("no_new_finite_existence_in_original22_attach",!R.declaration(source,pairs[1][0]).body.includes("same_zero_nine_low100_has_finite_first_exit"));
 for(const name of ["row_bit","row_high","row_low","row_ng","bit_cases"]){const s=R.declaration(source,name),p=R.declaration(parentSource,name);ok("exact_retained_helper_"+name,eq(s.groups,p.groups)&&s.result===p.result&&s.body===p.body);}
 const code=R.strip(source),lit=R.strip(audit);
 ok("no_unsupported_admission",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(code+" "+lit));
 ok("only_actual282_direct_import",eq(code.match(/^import .+$/gm),["import OneEightLow111ZeroNineLow100FiniteExitCore"]));
 ok("source_four_queries",code.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x)).length===4);
 ok("literal_four_queries_two_endpoints",lit.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x)).length===4&&(lit.match(/^theorem /gm)||[]).length===2);
 ok("no_omega_in_large_dependent_endpoint",!/\bomega\b/.test(R.declaration(source,"same_exit_not_six").body)&&!/\bomega\b/.test(refined)&&!/\bomega\b/.test(R.declaration(source,pairs[1][0]).body));
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){const t=7+(6+a)%10,r=t%10+(t+b)%10,holds=Math.floor((t+b)/10)===1&&Math.floor((r+c)/10)===1;scalar.initial.push({a,b,c,t,r,satisfies:holds});ok("initial_six_scalar_"+a+b+c,!holds||(t===14&&r===9&&a===1&&b===1&&c===1));}
 ok("initial_six_unique_survivor",scalar.initial.filter(x=>x.satisfies).length===1);
 for(let u=0;u<=16;u++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,holds=Math.floor((u+a)/10)===1&&Math.floor((t+b)/10)===1&&Math.floor((r+c)/10)===1;scalar.successor.push({u,a,b,c,t,r,satisfies:holds});ok("next_scalar_"+u+"_"+a+b+c,!holds);}
 const result={schema:"P196_SOURCE285_ROOT_CURRENT_STRUCTURAL_AND_NECESSARY_SCALAR_REVIEW_V1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",comparisons:cmp,comparison_count:cmp.length,scalar:{initial_count:scalar.initial.length,successor_count:scalar.successor.length,successor_survivors:scalar.successor.filter(x=>x.satisfies).length,qualification:"Necessary local integer equations only; no admissible histories or actual196 orbit constructed."},retained_parser:types.reader.pin,old_native_or_source_suite_rerun:0,source:H.fingerprint(source),audit:H.fingerprint(audit),parent_source:H.fingerprint(parentSource),parent_audit:H.fingerprint(parentAudit)};
 store("root285_peer_comparisons",cmp);store("root285_peer_scalar",scalar);store("root285_peer_structural_result",result);return result;
}
