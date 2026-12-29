function checkEarlier001(I) {
  const byRole = Object.fromEntries(I.direct_bodies.map(x => [x.role, x.body]));
  const s=byRole.source, a=byRole.audit, f=JSON.parse(byRole.first);
  const norm=x=>x.replace(/\s+/g," ").trim();
  const out=[]; const test=(name,passed,detail)=>out.push({name,passed:!!passed,detail});
  test("canonical_foundation_only", s.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums", "No unverified earlier-history dependency imported");
  test("no_admitted_or_custom_axiom", !/\b(sorry|admit)\b|^\s*(axiom|constant)\s/m.test(s), "Source token check only; actual axiom output remains native-pending");
  test("first_pair_exact",f.source.body===s&&f.audit.body===a,"Whole first source and audit unchanged");
  const publicNames=[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
  test("public_inventory",JSON.stringify(publicNames)===JSON.stringify(["physical001_second_profiles","profile_bounds","profile_after_head_exclusions","nine_profile"]),"Four new public theorem names");
  let contractOk=true;
  for(const d of I.public_interfaces){
    const st=s.indexOf("theorem "+d.name), end=s.indexOf(":= by",st);
    const actual=s.slice(st+("theorem "+d.name).length,end).trim();
    const call="P196.Direct196Nongrowth.Earlier001SecondColumn."+d.name+" "+d.args;
    contractOk &&= norm(actual)===norm(d.header) && norm(a).includes(norm("example "+actual+":= "+call)) && d.args.split(/\s+/).length===d.arity;
  }
  test("full_9_8_10_9_imported_contracts",contractOk,"Actual := by proof separator includes all result lets; full exact application lists");
  const raw=I.public_interfaces[0].header;
  test("same_physical_widths_and_ports",["let v := nextColumns u L","let r := nextColumns v L","let g := nextColumns r L","nextWidth u L = L","nextWidth v L = L","nextWidth r L = L + 1","(carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))"].every(x=>norm(raw).includes(norm(x))),"All three input rows use L; only final output grows");
  const table=s.slice(s.indexOf("def SecondProfiles"),s.indexOf("private theorem bit_cases"));
  const groups=[
    "a = 4 ∧ b = 9 ∧ c = 9 ∧ z = 9 ∧ h = 1 ∧ k = 1 ∧ j = 1",
    "a = 7 ∧ b = 14 ∧ c = 9 ∧ z = 9 ∧ h = 0 ∧ k = 1 ∧ j = 1",
    "a = 7 ∧ b = 15 ∧ c = 10 + k ∧ z = k ∧ h = 1",
    "a = 8 ∧ b = 16 ∧ c = 12 + k ∧ z = 2 + k ∧ h = 0",
    "a = 8 ∧ b = 17 ∧ c = 14 + k ∧ z = 4 + k ∧ h = 1",
    "a = 9 ∧ b = 18 ∧ c = 16 + k ∧ z = 6 + k ∧ h = 0"];
  test("complete_factored_eighteen_profiles",groups.every(x=>norm(table).includes(norm(x)))&&(table.match(/\(a =/g)||[]).length===6&&norm(table).includes("k ≤ 1 ∧ j ≤ 1"),"Two fixed groups plus four two-bit groups; no enumeration or realizability claim");
  const helperNames=["bit_cases","solve_sum"];
  const helpers=helperNames.every(n=>{
    const re=new RegExp("^private theorem "+n+"[^\\n]*$","m");
    return s.match(re)?.[0]===byRole.reference100.match(re)?.[0];
  });
  test("two_small_adapter_statements_and_bodies_reused",helpers,"Exact one-line private helper reuse from already checked reference100");
  test("new_execution_qualification",I.comparisons_before_freeze===0&&I.native_before_freeze===0&&JSON.parse(byRole.history).native===0,"First source comparison only; no proof acceptance inferred");
  return {schema:"p196-earlier001-author-comparison",status:out.every(x=>x.passed)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",observations:out,passed:out.filter(x=>x.passed).length,failed:out.filter(x=>!x.passed).length,new_scalar_evaluations:0,native:0,provider_execution:0,inverse:0,rank:0,model:0};
}
