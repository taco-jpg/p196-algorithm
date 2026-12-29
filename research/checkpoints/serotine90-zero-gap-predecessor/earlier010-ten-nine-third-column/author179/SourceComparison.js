function check010ThirdAuthor(input) {
  const U = Function(input.utility_source + ";return P196RawDataBytes;")();
  const map = Object.fromEntries(input.direct_bodies.map(x => [x.role, x]));
  const out = [];
  const norm = s => s.replace(/\s+/g, "");
  const add = (name, pass, detail) => out.push({name, pass:!!pass, detail});
  const ids = input.direct_bodies.map(x => {
    const got = U.rawIdentity(U.utf8Encode(x.body));
    return {role:x.role, pass:got.computed_git_blob===x.record.computed_git_blob && got.bytes===x.record.bytes && got.sha256===x.record.sha256};
  });
  add("whole_literal_input_identities",ids.every(x=>x.pass),ids);
  function decl(body,name) {
    const p=body.indexOf("theorem "+name);
    if(p<0) throw Error("Missing declaration "+name);
    const a=p+("theorem "+name).length,b=body.indexOf(" := by",a);
    if(b<0) throw Error("Missing public proof separator "+name);
    return body.slice(a,b);
  }
  function args(header) {
    let depth=0,start=-1;const groups=[];
    for(let i=0;i<header.length;i++){
      const c=header[i];
      if(c===":"&&depth===0) break;
      if(c==="("){if(depth===0)start=i+1;depth++;}
      if(c===")"){depth--;if(depth===0){const g=header.slice(start,i);groups.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));}}
    }return groups.filter(Boolean);
  }
  const specs=[
    ["third_source","third_audit","physical010_ten_nine_third_profiles",10],
    ["third_source","third_audit","third_profile_bounds",8],
    ["counter_source","counter_audit","actual_raw010_ten_nine_counterexample",0],
    ["counter_source","counter_audit","sample_numeric_steps",0]
  ];
  const types=specs.map(([s,a,n,arity])=>{
    const h=decl(map[s].body,n),ns=args(h),expected="example"+h+" := "+n+(ns.length?" "+ns.join(" "):"");
    return {name:n,actual_arity:ns.length,expected_arity:arity,whole_header:map[a].body.includes(h),full_example:norm(map[a].body).includes(norm(expected)),arguments:ns};
  });
  add("full_public_types_and_all_application_arguments",types.every(x=>x.actual_arity===x.expected_arity&&x.full_example),types);
  const src=map.third_source.body;
  add("domain_and_exact_parent_call",src.includes("(hL : 3 ≤ L)")&&src.includes("(hG1 : nextColumns (nextColumns (nextColumns u L) L) (L + 1) 1 = 9)")&&
    norm(src).includes(norm("physical010_second_profiles u L hu (by omega) hu0 hcU hcV hcR (Or.inl hG0)"))&&
    src.includes("have hRetained := hBase")&&src.includes("exact ⟨hRetained,"),
    "Full10 physical domain; exact full9 parent call; whole parent retained.");
  const ports=[
    "ThirdProfiles (u 2) (v 2) (r 2) (g 2)",
    "(carry u (L - 3)) (carry v (L - 3)) (carry r (L - 2))",
    "y + 10 * (a / 10 + 1) = 2 * a + b",
    "z + 10 * ((y + 1) / 10) = y + 10",
    "w + 10 * (z / 10 + 1) = 2 * z + j",
    "1 = (a + b) / 10","0 = (y + e) / 10","1 = (z + j) / 10"
  ];
  add("complete_third_ports_and_current_low_carries",ports.every(x=>norm(src).includes(norm(x))),ports);
  const bounds=decl(src,"third_profile_bounds");
  add("both_phases_and_bounds_retained",norm(bounds).includes(norm("9 ≤ a ∧ a ≤ 14 ∧ w ≤ 17"))&&
    norm(bounds).includes(norm("(a = 9 ∨ a = 14) ∧ b = 1 ∧ y = 9 ∧ z = 9 ∧ w = 9 ∧ e = 0 ∧ j = 1"))&&
    norm(bounds).includes(norm("10 ≤ a ∧ a ≤ 14 ∧ y ≤ 8 ∧ y + 20 = 2 * a + b ∧ z = y + 10 ∧ w = 2 * y + j")),
    "Neither phase drops free inward bits or adds a realizability converse.");
  const chain=[62521,75047,149104,551045];
  const numeric=chain.slice(0,-1).map((n,i)=>({input:n,output:n+Number(String(n).split("").reverse().join("")),expected:chain[i+1]}));
  add("new_literal_positive_seed_fixture",numeric.every(x=>x.output===x.expected)&&map.counter_source.body.includes("Canonical 62521 sampleDigits 5")&&map.counter_source.body.includes("sampleG 2 = 1"),
    {literal_non196_step_evaluations:3,steps:numeric,qualification:"New concrete fixture check, not Lean validation or196reachability."});
  const all=[map.third_source.body,map.third_audit.body,map.counter_source.body,map.counter_audit.body];
  const blocked=/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/;
  add("proof_hygiene_imports_and_axiom_queries",all.every(x=>!blocked.test(x))&&
    map.third_source.body.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.Earlier010SecondColumn"&&
    map.counter_source.body.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums"&&
    all.every(x=>(x.match(/#print axioms /g)||[]).length===2),
    "Selected-source hygiene only; native axiom audit remains pending.");
  const tf=JSON.parse(map.third_first.body),cf=JSON.parse(map.counter_first.body);
  add("first_pair_identity_and_no_source_edits",tf.source.git_blob===map.third_source.record.git_blob&&tf.audit.git_blob===map.third_audit.record.git_blob&&
    cf.source.git_blob===map.counter_source.record.git_blob&&cf.audit.git_blob===map.counter_audit.record.git_blob&&
    tf.source_corrections===0&&cf.changes_after_first===0,"Both first complete selected pairs unchanged.");
  add("failed_proposal_and_native_qualification",input.history.proposal_event===15401&&input.history.correction_event===15431&&input.expected_native===0&&
    JSON.parse(map.manual.body).manual_topics.length===16,
    "False broad finite-ray proposal and exact correction retained; all new sources uncompiled.");
  return {schema:"p196.010-third-and-counterexample.author-comparison.v1",status:out.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"FAILED_SOURCE_API_COMPARISON",groups:out,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,native:0,provider_proof_replay:0,inverse_rank_model:0,literal_non196_step_evaluations:3};
}
