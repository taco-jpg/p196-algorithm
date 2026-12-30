function authorChecks(input,fingerprint,makeTypeReader){
 const checks=[];const add=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 const R=makeTypeReader(),defs=input.definitions;
 const inline=a=>Array.isArray(a)?(a[0]==="id"&&a[1]==="Decimal196Conjecture"?["app",["id","IsLychrel"],["num","196"]]:a.map(x=>Array.isArray(x)?inline(x):x)):a;
 const norm=a=>R.normalizer(defs)(inline(a));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const source=input.source,audit=input.audit;
 add("source exact frozen fingerprint",same(fingerprint(source),input.source_pin));
 add("audit exact frozen fingerprint",same(fingerprint(audit),input.audit_pin));
 const names=input.public_names,arities=[35,36,1],decls=names.map(n=>R.declaration(source,n));
 for(let n=0;n<names.length;n++){
  const d=decls[n],a=R.declaration(audit,names[n]+"_literal");
  add(names[n]+" full arity",d.groups.length===arities[n]&&a.groups.length===arities[n]);
  for(let j=0;j<d.groups.length;j++)add(names[n]+" input "+j+" "+d.groups[j].name,d.groups[j].name===a.groups[j].name&&same(norm(d.groups[j].ast),norm(a.groups[j].ast)));
  add(names[n]+" full result",same(norm(d.resultAst),norm(a.resultAst)));
 }
 const parent=R.declaration(input.original31_header+": True := by trivial\n","same_complete_phase_b_transient_reflected_carries");
 add("original header has31 inputs",parent.groups.length===31);
 for(let n=0;n<2;n++)add(names[n]+" original31 exact raw binder types",parent.groups.every((g,j)=>g.name===decls[n].groups[j].name&&g.type===decls[n].groups[j].type));
 const oldData=R.defFrom(input.source291,"Original31Data"),newData=R.defFrom(source,"Original31Data");
 add("Original31Data exact definition",oldData.raw.header===newData.raw.header&&oldData.raw.body===newData.raw.body);
 const flatten=a=>a[0]==="op"&&a[1]==="∧"?[...flatten(a[2]),...flatten(a[3])]:[a];
 const fields=flatten(newData.ast);
 add("exact24 original hypothesis fields",fields.length===24&&fields.every((a,i)=>same(norm(a),norm(parent.groups[i+7].ast))));
 const direct=source.match(/^import .+$/gm);
 add("only fixed accepted imports",same(direct,["import HeadTenTransientReflectedCarries","import P196.Direct196Nongrowth.FirstHitReduction"]));
 const sourceQueries=source.match(/^#(?:check|print axioms) .+$/gm)||[],auditQueries=audit.match(/^#(?:check|print axioms) .+$/gm)||[];
 add("six exact ordered source queries",same(sourceQueries,names.flatMap(n=>["#check "+n,"#print axioms "+n])));
 add("six exact ordered literal queries",same(auditQueries,names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
 add("no proof shortcuts",!(/\b(sorry|admit|native_decide)\b|^\s*axiom\b/m.test(R.strip(source)+"\n"+R.strip(audit))));
 add("strict source options retained",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
 const calls=[
 "physical_successor origin W L dP P U",
 "physical_successor (origin+1) L L dU U T",
 "physical_successor (origin+2) L L dT T R",
 "physical_successor (origin+3) L L dR R Q",
 "physical_successor (origin+4) L (L+1) dQ Q B",
 "physical_successor (origin+5) (L+1) (L+1) dB B C",
 "physical_successor (origin+6) (L+1) (L+1) dC C D"];
 const body=R.declaration(source,"complete31_actual_tail").body;
 add("seven ordered SAME physical steps",calls.every(x=>body.includes(x))&&calls.every((x,j)=>j===0||body.indexOf(calls[j-1])<body.indexOf(x)),calls);
 add("B canonical time5",defs.ActualTail.raw.body.includes("Canonical (orbit 196 (origin+5)) dB (L+1)"));
 add("C canonical time6",defs.ActualTail.raw.body.includes("Canonical (orbit 196 (origin+6)) dC (L+1)"));
 add("D canonical time7",defs.ActualTail.raw.body.includes("Canonical (orbit 196 (origin+7)) dD (L+1)"));
 add("B criterion at6 uses original flat B",body.includes("represented_flat_palindrome_iff (origin+5) (L+1)\n    dB B canB rowB hcB"));
 add("C criterion at7 uses original flat C",body.includes("represented_flat_palindrome_iff (origin+6) (L+1)\n    dC C canC rowC hcC"));
 add("D small yields palindrome at8",body.includes("represented_low_palindrome (origin+7) (L+1)\n    dD D canD rowD hsmall"));
 const first=decls[2];
 add("global caller has only original conjecture-negation premise",first.groups.length===1&&first.groups[0].name==="hnot"&&first.groups[0].type==="Decimal196Conjecture → False");
 add("global selected first-hit supplier used exactly once",source.split("Direct196Nongrowth.FirstHitReduction.exists_first_hit_canonical_of_not_conjecture hnot").length===2);
 add("complete selected first-hit prefix retained",first.result.includes("110≤t ∧ Canonical (orbit 196 t) d N ∧")&&first.result.includes("(∀ s, s≤t → Palindrome (orbit 196 s) → False) ∧")&&first.result.includes("Palindrome (orbit 196 (t+1)) ∧"));
 add("original31 is a guarded SAME-origin realization",first.result.includes("origin+7=t →\n        Original31Data A P U V W L i →\n        Canonical (orbit 196 origin) dP W →\n        (∀ j, j<W → columnSum dP W j=P j) →"));
 add("two independent high indices",defs.EarlierHighWitnesses.raw.body.includes("(∃ b, b<L+1 ∧ 10≤B b) ∧\n  (∃ c, c<L+1 ∧ 10≤C c)")&&!/\bb\s*=\s*c\b/.test(defs.EarlierHighWitnesses.raw.body));
 add("selected first-hit width and entire D row retained",defs.SelectedFirstHitJoin.raw.body.includes("N=L+1 ∧\n    (∀ j, j<L+1 → columnSum d (L+1) j=D j) ∧"));
 add("SAME selected canonical row derived, not assumed",first.body.includes("same_canonical_columns (orbit 196 t) d dD (L+1)")&&first.body.includes("DecimalQuantitativeMass.decimalLength_of_canonical"));
 add("zero-credit canonical helper is exact",R.declaration(source,"same_canonical_columns").header===R.declaration(input.canonical_copy_source,"same_canonical_columns").header&&R.declaration(source,"same_canonical_columns").body===R.declaration(input.canonical_copy_source,"same_canonical_columns").body);
 add("no public omega",decls.every(d=>!/\bomega\b/.test(d.body)));
 add("no finite witness imported or embedded",!source.includes("Complete31GrowingImageGapCore")&&!source.includes("10599911232199949")&&!source.includes("WitnessB"));
 const receipt=JSON.parse(input.accepted_receipt);
 const firstAccepted=receipt.modules.find(x=>x.module==="P196.Direct196Nongrowth.FirstHitReduction"),profileAccepted=receipt.modules.find(x=>x.module==="P196.Direct196Nongrowth.ProfiledFrontier");
 add("existing FirstHit source acceptance identity",fingerprint(input.firsthit).sha256===firstAccepted.source_sha256&&fingerprint(input.firsthit).bytes===firstAccepted.source_bytes);
 add("existing Profiled source dedup identity",fingerprint(input.profiled).sha256===profileAccepted.source_sha256&&fingerprint(input.profiled).bytes===profileAccepted.source_bytes);
 add("existing general earlier-high theorem retained as prior",input.profiled.includes("theorem earlier_high_coefficient")&&input.profiled.includes("earlier_high : ∀ j, j < k - 1 →"));
 const seen=new Set();function visit(a){if(!Array.isArray(a))return;if(a[0]==="id"&&defs[a[1]]&&!seen.has(a[1])){seen.add(a[1]);visit(defs[a[1]].ast);}for(const x of a)if(Array.isArray(x))visit(x);}
 for(const d of decls){d.groups.forEach(g=>visit(inline(g.ast)));visit(inline(d.resultAst));}
 return{schema:"p196-source295-current-author-structure-and-literal-comparisons-v1",comparisons:checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),public_input_counts:arities,source_query_count:6,audit_query_count:6,selected_definition_templates:Object.keys(defs),reached_definition_templates:[...seen],finite_scalar_cells:0,native:false,old_suite:false};
}
