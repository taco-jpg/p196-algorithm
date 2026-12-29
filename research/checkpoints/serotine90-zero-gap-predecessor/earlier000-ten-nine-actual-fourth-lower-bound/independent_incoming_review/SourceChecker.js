function independentActual000FourthReview(input, ByteUtility) {
  const n = s => s.replace(/\s+/g, " ").trim();
  const rows = Object.fromEntries(input.bodies.map(x => [x.role, x]));
  const body = role => rows[role].body;
  const expectedIds = {
    source: "b06ce0271014031cfd17e925a9678c40172bfce9",
    audit: "d17b2a3df5c8ecefdbf39c8c57d909576058a075",
    combined_provider: "87c0307e89b0939d42c5fa24b7e89c05bbf91e2e",
    combined_provider_audit: "d45bd391c0e2e9e92a31358d0419e2235c816223",
    fourth_provider: "2a116bd2160518e8f584bdc4ad69204a6c7c3101",
    physical_provider: "933bc3a20dcfeae581cf1bbbd52fcadc4b796783",
    physical_provider_audit: "379e2064bd1566da6b5c6222f00f3b12311acb40",
    foundation_provider: "8a865176625283648a8a20dd2411ed77670eb0a2"
  };
  const endpoint = "actual196000_ten_nine_with_predecessors_nine_or_seventeen";
  const parentName = "actual196000_ten_nine_with_predecessors";
  const fourthName = "actual196_one_six_four_fourth_lower_bound";
  const physicalName = "physical000_ten_nine_third_nine_or_seventeen";
  function colonAtZero(s, start) {
    let depth = 0;
    for (let i = start; i < s.length; ++i) {
      if ("({[".includes(s[i])) ++depth;
      if (")}]".includes(s[i])) --depth;
      if (s[i] === ":" && depth === 0) return i;
    }
    throw Error("Missing declaration result colon");
  }
  function declaration(s, name) {
    const prefix = "theorem " + name;
    const start = s.indexOf(prefix);
    if (start < 0) throw Error("Missing theorem " + name);
    const colon = colonAtZero(s, start + prefix.length);
    const end = s.indexOf(" := by", colon);
    if (end < 0) throw Error("Missing theorem proof delimiter " + name);
    const after = s.indexOf("\n#print", end);
    return {header:s.slice(start + prefix.length, colon).trim(),
      result:s.slice(colon + 1, end).trim(),
      proof:s.slice(end + " := by".length, after < 0 ? s.length : after).trim()};
  }
  function audit(s, name) {
    const start = s.indexOf("example\n");
    if (start < 0) throw Error("Missing imported example");
    const colon = colonAtZero(s, start + 7);
    const end = s.indexOf(" :=\n  " + name, colon);
    if (end < 0) throw Error("Missing imported full application");
    const after = s.indexOf("\n#print", end);
    return {header:s.slice(start + 7, colon).trim(),
      result:s.slice(colon + 1, end).trim(),
      application:n(s.slice(end + 3, after < 0 ? s.length : after))};
  }
  function binders(header) {
    const out = [];
    let depth = 0, start = -1;
    for (let i = 0; i < header.length; ++i) {
      if (header[i] === "(") { if (depth === 0) start = i + 1; ++depth; }
      if (header[i] === ")") {
        --depth;
        if (depth === 0) {
          const inner = header.slice(start, i);
          const c = colonAtZero(inner, 0);
          const type = n(inner.slice(c + 1));
          for (const name of inner.slice(0,c).trim().split(/\s+/)) out.push({name,type});
        }
      }
    }
    if (depth !== 0) throw Error("Unbalanced binder header");
    return out;
  }
  function unwrap(s) {
    s = s.trim();
    while (s[0] === "(") {
      let depth = 0, end = -1;
      for (let i=0; i<s.length; ++i) {
        if (s[i] === "(") ++depth;
        if (s[i] === ")") { --depth; if (depth === 0) { end=i; break; } }
      }
      if (end !== s.length - 1) break;
      s = s.slice(1,-1).trim();
    }
    return s;
  }
  function delocal(s) {
    s=unwrap(s);
    for (;;) {
      const m = s.match(/^let\s+\w+\s*:=\s*[^\n]+\n/);
      if (!m) return s;
      s=unwrap(s.slice(m[0].length));
    }
  }
  function andSplit(s) {
    s=delocal(s); let depth=0;
    for (let i=0; i<s.length; ++i) {
      if (s[i] === "(") ++depth;
      if (s[i] === ")") --depth;
      if (s[i] === "∧" && depth === 0) return [s.slice(0,i).trim(),s.slice(i+1).trim()];
    }
    throw Error("Projection requested from a non-conjunction: " + n(s).slice(0,100));
  }
  function projected(s,path) {
    for (const p of path) s=andSplit(s)[p-1];
    return n(delocal(s));
  }
  const current=declaration(body("source"),endpoint);
  const parent=declaration(body("combined_provider"),parentName);
  const fourth=declaration(body("fourth_provider"),fourthName);
  const physical=declaration(body("physical_provider"),physicalName);
  const foundationCanonical=declaration(body("foundation_provider"),"canonical_admissible");
  const imported=audit(body("audit"),endpoint);
  const importedParent=audit(body("combined_provider_audit"),parentName);
  const importedPhysical=audit(body("physical_provider_audit"),physicalName);
  const proof=n(current.proof), source=body("source"), checks=[];
  const hasAll = (s, texts) => texts.every(t => n(s).includes(n(t)));
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  function add(id,ok,details) { checks.push({id,status:ok?"PASS":"FAIL",details}); }

  const identities=input.bodies.map(x => {
    const v=ByteUtility.rawIdentity(ByteUtility.utf8Encode(x.body));
    return {role:x.role,git:v.computed_git_blob,bytes:v.bytes,
      ok:v.computed_git_blob === expectedIds[x.role] &&
        v.computed_git_blob === x.record.git_blob &&
        v.sha256 === x.record.sha256 && v.bytes === x.record.bytes &&
        x.record.readback === "EXACT" &&
        x.author_input_record.git_blob === x.record.git_blob &&
        x.author_input_record.sha256 === x.record.sha256};
  });
  add("exact_selected_bodies",identities.every(x=>x.ok),identities);

  const expectedNames=["T","L","W","p","g","hT","hp","hg","hL","hu0","hcU","hcV","hcR","hG","hG1"];
  const currentBinders=binders(current.header);
  add("unchanged_full15_header",same(currentBinders.map(x=>x.name),expectedNames) &&
    n(current.header)===n(parent.header) &&
    currentBinders.find(x=>x.name==="hT").type==="8 ≤ T" &&
    hasAll(current.header,["Canonical (orbit 196 (T - 6)) p L",
      "Canonical (orbit 196 (T - 3)) g W"]),
    {binders:currentBinders,header_matches_parent:n(current.header)===n(parent.header)});

  const appended="(5 ≤ L ∧ 9 ≤ columnSum p L 3 ∧ (columnSum g W 2 = 9 ∨ columnSum g W 2 = 17))";
  const expectedResult="("+parent.result.trim()+") ∧ "+appended;
  const outer=andSplit(current.result);
  add("complete_parent_retention_same_rows",n(current.result)===n(expectedResult) &&
    n(unwrap(outer[0]))===n(unwrap(parent.result)) &&
    n(outer[1])===n(appended),
    {whole_parent_literal_under_whitespace_normalization:n(current.result)===n(expectedResult),
      new_conjunct:n(outer[1]),new_existential_witnesses:0,
      retained:"Canonical second/third profiles, every complete active map, both predecessor witnesses, every ordinary/reflected carry port."});

  add("complete_imported_audits",n(imported.header)===n(current.header) &&
    n(imported.result)===n(current.result) &&
    imported.application===endpoint+" T L W p g hT hp hg hL hu0 hcU hcV hcR hG hG1" &&
    n(importedParent.header)===n(parent.header) &&
    n(importedParent.result)===n(parent.result) &&
    n(importedPhysical.header)===n(physical.header) &&
    n(importedPhysical.result)===n(physical.result),
    {attachment_full15:true,parent_full15:true,physical_full12:true,
      whole_results_compared:true,compiler_execution:false});

  const projections=[
    {path:[1,1],expected:"W = L",use:"have hWidth : W = L := hOld.1.1"},
    {path:[1,2,1],expected:"∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i",use:"have h := hOld.1.2.1 i hi"},
    {path:[1,2,2,2,1],expected:"u 1 = 6",use:"have hU1 : u 1 = 6 := hOld.1.2.2.2.1"},
    {path:[1,2,2,2,2,1],expected:"u 2 = 4",use:"have hU2 : u 2 = 4 := hOld.1.2.2.2.2.1"}
  ].map(x=>({...x,actual:projected(parent.result,x.path)}));
  add("exact_parent_projection_paths",projections.every(x=>x.actual===x.expected &&
    proof.includes(n(x.use))) &&
    proof.includes(parentName+" T L W p g hT hp hg hL hu0 hcU hcV hcR hG hG1"),
    projections);

  const fourthBinders=binders(fourth.header);
  add("selected_fourth_full9_clock",input.selected_fourth_provider===expectedIds.fourth_provider &&
    input.superseded_fourth_provider_used===false &&
    same(fourthBinders.map(x=>x.name),["t","L","p","ht","hp","hL","h0","h1","h2"]) &&
    n(fourth.result)==="5 ≤ L ∧ 9 ≤ columnSum p L 3" &&
    hasAll(source,[
      "private theorem earlier_two (T : Nat) (hT : 8 ≤ T) : 2 ≤ T - 6 := by omega",
      fourthName+" (T - 6) L p (earlier_two T hT) hp hL hu0 hU1 hU2"]) &&
    hasAll(body("fourth_provider"),[
      "by_cases hFour : 4 ≤ L",
      "simpa only [Nat.reduceAdd, two_sub L, hQ2, hB3, Nat.add_zero]"]),
    {selected:input.selected_fourth_provider,full9:fourthBinders,
      clock:"T ≥ 8 supplies T − 6 ≥ 2; hp refers to precisely orbit 196 (T − 6).",
      original_f15_used:false});

  add("same_canonical_row_admissibility_width",binders(foundationCanonical.header).length===4 &&
    n(foundationCanonical.result)==="Admissible L (columnSum d L)" &&
    hasAll(current.proof,[
      "let u := columnSum p L",
      "NormalizationBridge.canonical_admissible _ _ _ hp",
      "have hL4 : 4 ≤ L := four_from_five L hFourth.1",
      "have hWidth : W = L := hOld.1.1",
      "have hW : 3 ≤ W := by simpa only [hWidth] using hL",
      "exact ⟨hOld, hFourth.1, hFourth.2, hRange⟩"]),
    {admissibility:"Original hp supplies Admissible L u.",
      physical_width:"5 ≤ L from selected fourth provider weakened to 4 ≤ L.",
      output_width:"W = L retained from parent; original hL supplies 3 ≤ W."});

  add("whole_three_step_map_no_growth_reduction",hasAll(current.proof,[
    "let rawG := nextColumns (nextColumns (nextColumns u L) L) L",
    "change carry u L = 0 at hcU",
    "change carry (nextColumns u L) L = 0 at hcV",
    "change carry (nextColumns (nextColumns u L) L) L = 0 at hcR",
    "have hMap : ∀ i, i < W → rawG i = columnSum g W i := by",
    "intro i hi",
    "have h := hOld.1.2.1 i hi",
    "simpa only [iterPairs, nextWidth, hcU, hcV, hcR, if_true] using h"]) &&
    hasAll(body("foundation_provider"),[
      "def iterPairs (q : Nat → Nat) (L : Nat) : Nat → Nat × (Nat → Nat) | 0 => (L,q) | k+1 => let prev := iterPairs q L k (nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)",
      "def nextWidth (q : Nat → Nat) (L : Nat) : Nat := if carry q L = 0 then L else L + 1"]),
    {iterations:3,conditions:["hcU","hcV","hcR"],active_domain:"i < W",
      source_row:"columnSum p L",destination_row:"columnSum g W",
      arbitrary_tail_equality_claimed:false});

  const transfers=[
    "(hMap 0 (zero_lt W hW)).trans hG",
    "(hMap 1 (one_lt W hW)).trans hG1",
    "(hMap 2 (two_lt W hW)).symm.trans hNine",
    "(hMap 2 (two_lt W hW)).symm.trans hSeventeen"
  ];
  add("active_bounds_equality_orientation",hasAll(current.proof,transfers) &&
    hasAll(source,[
      "private theorem zero_lt (W : Nat) (hW : 3 ≤ W) : 0 < W := by omega",
      "private theorem one_lt (W : Nat) (hW : 3 ≤ W) : 1 < W := by omega",
      "private theorem two_lt (W : Nat) (hW : 3 ≤ W) : 2 < W := by omega"]),
    {transfers,head_direction:"rawG = supplied g",conclusion_direction:"supplied g = rawG",
      boundary:"3 ≤ W makes all indices 0, 1, 2 active."});

  const physicalBinders=binders(physical.header);
  add("physical_full12_all_ports_same_rows",same(physicalBinders.map(x=>x.name),
    ["u","L","hu","hL","hu0","hcU","hcV","hcR","hG","hG1","hu2","hu3"]) &&
    hasAll(physical.header,[
      "(hL : 4 ≤ L)","(hu2 : u 2 = 4)","(hu3 : 9 ≤ u 3)",
      "(hcU : carry u L = 0)",
      "(hcV : carry (nextColumns u L) L = 0)",
      "(hcR : carry (nextColumns (nextColumns u L) L) L = 0)"]) &&
    hasAll(current.proof,[
      physicalName+" u L hu hL4 hu0 hcU hcV hcR hRaw0 hRaw1 hU2 hFourth.2",
      "have hRawRange : rawG 2 = 9 ∨ rawG 2 = 17 := hPhysical.2"]) &&
    n(andSplit(physical.result)[1])===
      "(nextColumns (nextColumns (nextColumns u L) L) L 2 = 9 ∨ nextColumns (nextColumns (nextColumns u L) L) L 2 = 17)",
    {full12:physicalBinders,public_extra_assumptions:0,
      carry_reindexing:false,
      prior_physical_review:input.independence.previous_physical_review_index});

  const helperNames=Array.from(source.matchAll(/^private theorem (\w+)/gm)).map(x=>x[1]);
  const helpers=helperNames.map(name=>({name,binders:binders(declaration(source,name).header)}));
  const imports=Array.from(source.matchAll(/^import ([^\n]+)/gm)).map(x=>x[1]);
  const cleanSource=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  const cleanAudit=body("audit").replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  add("small_helpers_no_new_trust_escape",same(helperNames,
    ["earlier_two","four_from_five","zero_lt","one_lt","two_lt"]) &&
    helpers.every(x=>x.binders.filter(b=>b.type==="Nat").length===1) &&
    !/\b(?:omega|decide|native_decide)\b/.test(current.proof) &&
    !/\b(?:sorry|admit|unsafe|implemented_by|run_tac|native_decide)\b/.test(cleanSource+"\n"+cleanAudit) &&
    !/^\s*(?:axiom|constant)\s/m.test(cleanSource+"\n"+cleanAudit) &&
    same(imports,[
      "P196.Direct196Nongrowth.Earlier000TenNineActualPredecessors",
      "P196.Direct196Nongrowth.Earlier000OneSixFourFourth",
      "P196.Direct196Nongrowth.Earlier000TenNineFourthLowerBound"]) &&
    source.includes("#print axioms "+endpoint) &&
    body("audit").includes("#print axioms P196.Direct196Nongrowth.Earlier000TenNineActualFourthLowerBound."+endpoint),
    {helpers,imports,public_solver_calls:0,terminal_imports:0,
      syntax_review:"Existing Std-compatible tactics plus exact, change, simp only, rcases, Or constructors."});

  add("independence_history_no_native_claim",input.comparison_invocations_before===0 &&
    input.native_invocations===0 &&
    input.source_edits_since_selection===0 && input.audit_edits_since_selection===0 &&
    input.independence.mathematical_sources_authored_by_reviewer.length===0 &&
    input.independence.author_comparator_replays===0 &&
    input.independence.prior_provider_comparator_replays===0 &&
    input.author_history_observed.first_result==="12/12PASS",
    {independence:input.independence,author_history:input.author_history_observed,
      source_edits:0,audit_edits:0,native_invocations:0,
      status:"SOURCE_REVIEW_ONLY; successful source checks do not establish Lean compilation."});

  return {schema:"p196-actual000-fourth-independent-comparison-v1",
    reviewer:input.reviewer,scope:"INDEPENDENT_SOURCE_COMPARISON_ONLY_NOT_LEAN",
    execution_number:1,checks,pass_count:checks.filter(x=>x.status==="PASS").length,
    fail_count:checks.filter(x=>x.status==="FAIL").length,
    native_invocations:0,author_comparator_replays:0,provider_comparator_replays:0};
}
