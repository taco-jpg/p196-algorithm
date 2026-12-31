function reviewClock(I,H){
 const checks=[];const check=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
 const R=new Function(I.types.reader.text+";return makeTypeReader();")();
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const flat=s=>R.strip(s).replace(/\s+/g," ").trim();
 const source=I.source,audit=I.audit,defs=I.types.definitions;
 for(const f of I.carrier.files){const p=H.fingerprint(f.content);check("whole_carrier:"+f.path,p.git_blob_sha1===f.pin.git_blob_sha1&&p.sha256===f.pin.sha256&&p.bytes===f.pin.bytes);}
 check("source_pin",H.fingerprint(source).git_blob_sha1==="d4acd020700a72e8470df0c5203ba9165fecefe9");
 check("audit_pin",H.fingerprint(audit).git_blob_sha1==="d2831ae98ad077275025e4e595d91adde4bc92b1");
 check("direct_imports",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111Complete31FirstHitJoinCore","P196.Direct196Nongrowth.LastGrowthWindow"]));
 check("audit_import",/^import OneEightLow111Complete31LastGrowthDispatchCore\n/.test(audit));
 for(const name of ["Canonical","Admissible","Palindrome"]){const raw=R.declaration(I.foundation,name),d={params:raw.groups.map(g=>g.name),ast:R.parse(raw.body.split(/\n\s*instance\b/)[0].trim())};check("original_definition:"+name,eq(d.params,defs[name].params)&&eq(d.ast,defs[name].ast));}
 for(const name of ["Original31Data"]){const d=R.defFrom(I.parent,name);check("original_definition:"+name,eq(d.params,defs[name].params)&&eq(d.ast,defs[name].ast));}
 for(const name of ["Complete31At","LastGrowthAt"]){const d=R.defFrom(source,name);check("current_definition:"+name,eq(d.params,defs[name].params)&&eq(d.ast,defs[name].ast));}
 for(const name of ["NonfullA","RemainingB","FinalCases"]){const d=R.defFrom(I.firstHit,name);check("original_first_hit_definition:"+name,eq(d.params,defs[name].params)&&eq(d.ast,defs[name].ast));}
 for(const name of ["LowerMismatch","UpperMismatch","AncestorPhase","FutureBoundary"]){const old=I.parentTypes.definition_templates[name],d=R.defFrom(old.raw_definition,name);check("accepted_parent_template:"+name,eq(d.params,defs[name].params)&&eq(d.ast,defs[name].ast));}
 for(const name of ["Matched","NineBoundary"]){const d=I.parentSupplement.templates[name];check("accepted_phase_literal_template:"+name,eq(d.params,defs[name].params)&&eq(d.ast,defs[name].ast));}
 check("IsLychrel_original_notation",flat(I.foundation).includes(flat("def IsLychrel (n : Nat) : Prop := ∀ k : Nat, ¬ Palindrome (orbit n k)"))&&eq(defs.IsLychrel.ast,R.parse("∀ k : Nat, Palindrome (orbit n k) → False")));
 check("conjecture_original_definition",flat(I.foundation).includes("def Decimal196Conjecture : Prop := IsLychrel 196"));
 const inline=a=>Array.isArray(a)?(a[0]==="id"&&a[1]==="Decimal196Conjecture"?["app",["id","IsLychrel"],["num","196"]]:a.map(x=>Array.isArray(x)?inline(x):x)):a;
 const norm=a=>R.normalizer(defs)(inline(a));
 const sourceParse=source.replace("¬ Complete31At t","(Complete31At t → False)");
 const names=["same_complete31_latest_growth_three","same_other_latest_growth_has_no_complete31","original_first_hit_complete31_clock_dispatch"];
 const arities=[18,6,1],interfaces=[];
 for(let i=0;i<names.length;i++){
  const name=names[i],s=R.declaration(sourceParse,name),a=R.declaration(audit,"literal_"+name);
  check("arity:"+name,s.groups.length===arities[i]&&a.groups.length===arities[i]);
  for(let j=0;j<s.groups.length;j++)check("binder:"+name+":"+j,s.groups[j].name===a.groups[j].name&&eq(norm(s.groups[j].ast),norm(a.groups[j].ast)),s.groups[j].name);
  check("result:"+name,eq(norm(s.resultAst),norm(a.resultAst)));
  const telescope=d=>d.groups.reduceRight((body,g)=>["bind","∀",g.name,g.ast,body],d.resultAst);
  const sn=norm(telescope(s)),an=norm(telescope(a));
  check("whole_telescope:"+name,eq(sn,an));
  check("literal_direct_application:"+name,flat(a.body)==="by exact "+name+" "+s.groups.map(g=>g.name).join(" "));
  interfaces.push({name,input_count:s.groups.length,source_header:s.header,literal_header:a.header,normalized_type_sha256:H.fingerprint(JSON.stringify(sn)).sha256});
 }
 const query=s=>[...s.matchAll(/^#(check|print axioms)\s+(\S+)$/gm)].map(m=>[m[1],m[2]]);
 const expected=names.flatMap(n=>[["check",n],["print axioms",n]]);
 check("source_ordered_outputs",eq(query(source),expected));
 check("audit_ordered_outputs",eq(query(audit),expected.map(([k,n])=>[k,"literal_"+n])));
 check("public_inventory",eq([...R.strip(source).matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),names));
 check("literal_inventory",eq([...R.strip(audit).matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),names.map(n=>"literal_"+n)));
 check("private_inventory",eq([...R.strip(source).matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),["physical_successor","same_canonical_carry","selected_clock_cases","complete31_last_three_rows"]));
 const p=R.declaration(source,"physical_successor"),oldp=R.declaration(I.parent,"physical_successor");
 check("physical_successor_exact_copy",p.header===oldp.header&&p.body===oldp.body);
 const now=R.declaration(source,"complete31_last_three_rows").body,old=R.declaration(I.parent,"complete31_actual_tail").body;
 const a=now.slice(now.indexOf("obtain ⟨dU"),now.indexOf("have growthQ")).trim();
 const b=old.slice(old.indexOf("obtain ⟨dU"),old.indexOf("obtain ⟨dD")).trim();
 check("six_actual_successor_blocks_exact_copy",a===b);
 check("growth_Q_and_flat_B_C_exact",now.includes(".trans hcQ")&&now.includes(".trans hcB")&&now.includes(".trans hcC")&&now.includes("⟨⟨dQ,canQ,growthQ⟩,⟨dB,canB,flatB⟩,⟨dC,canC,flatC⟩⟩"));
 const carry=R.declaration(source,"same_canonical_carry").body;
 check("canonical_unique_then_width_substitution",carry.includes("SevenColumnKernel.PalindromeBridge.canonical_unique hd he")&&carry.includes("subst K"));
 check("full_bounded_column_equality_before_carry",carry.includes("sameDigits j hj,sameDigits (L-1-j) reflectedRoom")&&carry.includes("carry_congr_upto (columnSum d L) (columnSum e L) L"));
 const first=R.declaration(source,"same_complete31_latest_growth_three").body;
 check("selected_clock_consumed_once",(first.match(/selected_clock_cases /g)||[]).length===1);
 check("k1_same_actual_C_clock",first.includes("same_canonical_carry (orbit 196 (origin+6)) K (L+1) g dC"));
 check("k2_same_actual_B_clock",first.includes("same_canonical_carry (orbit 196 (origin+5)) K (L+1) g dB"));
 check("k3_retained",first.includes("· exact three"));
 check("k4_later_growth_conflict",first.includes("later (origin+4) four.2.1 four.2.2 dQ L canQ"));
 check("all_three_conflicts", (first.match(/Nat.one_ne_zero conflict/g)||[]).length===3);
 check("no_public_omega",names.every(n=>!/\bomega\b/.test(R.declaration(sourceParse,n).body)));
 const last=R.declaration(source,"original_first_hit_complete31_clock_dispatch");
 check("complete_FinalCases_retained",last.result.includes("FinalCases t N d ∧"));
 check("growth_existence_only_flat_guard",last.result.includes("carry (columnSum d N) N=0 →"));
 check("first_hit_supplier_once",(last.body.match(/exists_first_hit_canonical_of_not_conjecture hnot/g)||[]).length===1);
 check("final_cases_supplier_once",(last.body.match(/first_hit_final_cases t N d ht hcan hfirst hpal/g)||[]).length===1);
 check("last_growth_supplier_once",(last.body.match(/actual196_last_growth t N d enoughTime hcan flat/g)||[]).length===1);
 check("internal_time_bound",last.body.includes("Nat.le_trans (by decide : 4≤110) ht"));
 check("same_existential_and_universal_clocks",last.body.includes("exact ⟨k,K,g,hk,hk4,hg,growth,later⟩")&&last.result.includes("LastGrowthAt t k K g → Complete31At t → k=3"));
 check("accepted295_source_join",I.admission.source.blob_sha===H.fingerprint(I.parent).git_blob_sha1&&I.admission.module==="OneEightLow111Complete31FirstHitJoinCore"&&I.admission.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 const lg=I.checked.modules.find(x=>x.module==="P196.Direct196Nongrowth.LastGrowthWindow");
 check("accepted_LastGrowth_exact_source",lg.source_sha256===H.fingerprint(I.lastGrowth).sha256&&lg.status==="COMPILED_OFFICIAL_SAME_OBJECT_KERNEL_REPLAY_AND_IMPORTED_ENDPOINT_AUDIT_PASSED");
 check("LastGrowth_exact_API_present",flat(I.lastGrowth).includes(flat("theorem actual196_last_growth (t L : Nat) (d : Nat → Nat) (ht : 4 ≤ t) (hcan : Canonical (orbit 196 t) d L) (hzero : carry (columnSum d L) L = 0)")));
 check("current_namespace",source.includes("namespace P196.Research.OneEightLow111Complete31LastGrowthDispatch")&&source.includes("open Direct196Nongrowth.LastGrowthWindow"));
 check("source_no_trust_or_runtime_commands",!/(^|\n)\s*(axiom|opaque|unsafe|#eval|#reduce|run_cmd)\b|\bsorry\b|\badmit\b/.test(R.strip(source)));
 check("audit_no_unexpanded_project_Prop_aliases",!/\b(Original31Data|LastGrowthAt|Complete31At|Canonical|Admissible|AncestorPhase|Matched|NineBoundary|FutureBoundary|FinalCases|NonfullA|RemainingB|Decimal196Conjecture|IsLychrel|Palindrome)\b/.test(R.strip(audit)));
 check("explicit_no_autoImplicit",source.includes("set_option autoImplicit false")&&audit.includes("set_option autoImplicit false"));
 return {checks,interfaces,old_author_checks_executed:0,scalar_or_orbit_computations:0,provider_or_native_executions:0};
}
