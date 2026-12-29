function rootTypedPeer(I){
 const s=I.bodies.source,a=I.bodies.audit,norm=x=>x.replace(/\s+/g," ").trim(),out=[];
 const test=(name,passed,detail)=>out.push({name,passed:!!passed,detail});
 const is010=I.prefix==="Earlier010RootPeer483";
 const imports=s.split("\n").filter(x=>x.startsWith("import "));
 test("exact_import_boundary",JSON.stringify(imports)===JSON.stringify(is010?["import P196.Foundations.LychrelDigitSums"]:["import P196.Direct196Nongrowth.Earlier001SecondColumn","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]),"No legacy first-hit consumer imported");
 test("selected_first_bindings",I.bodies.first.includes(I.selected.source.git_blob)&&I.bodies.first.includes(I.selected.audit.git_blob),"Exact selected source/audit identifiers in whole FirstComplete");
 test("no_hole_or_new_axiom",!/\b(sorry|admit)\b|^\s*(axiom|constant)\s/m.test(s),"Token check only; actual axioms remain native-pending");
 let contracts=true;
 for(const d of I.names){
   const st=s.indexOf("theorem "+d.name),end=s.indexOf(":= by",st);
   if(st<0||end<0){contracts=false;continue;}
   const header=s.slice(st+("theorem "+d.name).length,end).trim(),call=d.name+" "+d.args;
   contracts&&=(norm(a).includes(norm("example "+header+":= "+call))||norm(a).includes(norm("example "+header+":= by exact "+call)))&&d.args.split(/\s+/).length===d.full;
 }
 test("complete_public_contracts_and_applications",contracts,"Actual := by delimiter preserves result-level lets; full argument lists checked");
 test("exact_public_inventory",JSON.stringify([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(I.names.map(x=>x.name)),"No unreviewed public theorem omitted");
 if(is010){
   test("physical_growth_shift_and_full_profile",[
    "let r := nextColumns v L","let g := nextColumns r (L + 1)",
    "(carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1))",
    "z + 10 * ((y + 1) / 10) = y + 5 + (y + k) / 10",
    "w + 10 * (z / 10 + (z + j) / 10) = 2 * z + j",
    "x = 4 ∧ y = 9 ∧ z = 4 ∧ b = 1 ∧ k = 0 ∧ j = 1"
   ].every(x=>norm(s).includes(norm(x))),"All same-row ports, middle phases and ten/nine correlation agree with manual review");
 } else {
   test("canonical_map_and_whole_raw_transport",[
    "Canonical (orbit 196 (T - 6)) p L","Canonical (orbit 196 (T - 3)) g W",
    "W = L + 1","(∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i)",
    "rw [hMap 1 hOneW] at hPhysical","refine ⟨hWidth.symm, ?_, hPhysical⟩"
   ].every(x=>norm(s).includes(norm(x)))&&(s.match(/physical001_second_profiles u L hu hL hu0 hcU hcV hcR hRaw/g)||[]).length===1,"One full raw9 call; no caller-supplied map or replacement of supplied G");
 }
 return{schema:"p196-root483-independent-typed-comparison",scope:I.prefix,status:out.every(x=>x.passed)?"PASS_SOURCE_API_NATIVE_PENDING":"FAIL_SOURCE_API",observations:out,passed:out.filter(x=>x.passed).length,failed:out.filter(x=>!x.passed).length,first_invocation:true,author_comparisons_replayed:0,native:0,provider_replay:0,scalar_or_inverse_or_rank_or_model_execution:0};
}
