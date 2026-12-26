function reviewDelta17(I) {
  const checks=[],check=(label,pass)=>{checks.push({label,pass:!!pass});if(!pass)throw Error(label);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const extract=eval("("+I.extractor+")");
  for(const [name,r] of Object.entries({source:I.source,generator:I.generator,prior_api:I.api,census:I.census,...I.dependencies}))check("full byte identity "+name,eq(H.pin(r.text),r.pin));
  const s=I.source.text,D=extract(s),M=new Map(D.map(x=>[x.name,x]));
  check("exact direct import",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.W20ScalarT240.ClockZeroFiveRowSelectedCellFinite"]));
  check("exact namespace",s.includes("namespace W20ScalarT240.ClockZeroFiveRowCellFinite\n"));
  check("thirty-eight complete declarations",D.length===38);
  const records=[...s.matchAll(/^def (delta\d+) : Boundary := ⟨([^⟩]+)⟩$/gm)].map(x=>({name:x[1],boundary:x[2].split(",").map(Number)}));
  check("exact seventeen boundaries",records.length===17);
  const prior=new Set(I.prior_cases.map(x=>x.code));check("all 1737 prior cases retained",I.prior_cases.length===1737&&prior.size===1737);
  const w=[512,256,128,64,32,16,8,4,1],seen=new Set(),census=JSON.parse(I.census.text);
  const rejected=new Set(census.rejected);
  for(const [i,r] of records.entries()){
    check("ordered name "+i,r.name==="delta"+String(i).padStart(2,"0"));
    check("boundary field count "+i,r.boundary.length===11);
    check("carry and digit bounds "+i,r.boundary.slice(0,9).every(x=>x===0||x===1)&&r.boundary.slice(9).every(x=>Number.isInteger(x)&&0<=x&&x<10));
    r.canonical=100*r.boundary.slice(0,9).reduce((a,x,j)=>a+w[j]*x,0)+10*r.boundary[9]+r.boundary[10];
    check("new canonical code "+i,!prior.has(r.canonical)&&!seen.has(r.canonical));seen.add(r.canonical);
    if(i)check("strict code order "+i,records[i-1].canonical<r.canonical);
    check("saved zero support both omitted low-bit values "+i,census.outdegree[r.canonical]===0&&census.outdegree[r.canonical+200]===0&&rejected.has(r.canonical)&&rejected.has(r.canonical+200));
    r.saved_support=[{state_code:r.canonical,outdegree:census.outdegree[r.canonical]},{state_code:r.canonical+200,outdegree:census.outdegree[r.canonical+200]}];
    check("exact closed theorem "+i,M.get(r.name+"_closed")?.full==="theorem "+r.name+"_closed : CaseClosed "+r.name+" := by\n  unfold CaseClosed\n  decide +kernel");
  }
  const tree=rs=>rs.length===1?".leaf "+rs[0].name:".branch "+rs[Math.floor(rs.length/2)].canonical+" ("+tree(rs.slice(0,Math.floor(rs.length/2)))+") ("+tree(rs.slice(Math.floor(rs.length/2)))+")";
  const proof=rs=>rs.length===1?rs[0].name+"_closed":"⟨"+proof(rs.slice(0,Math.floor(rs.length/2)))+", "+proof(rs.slice(Math.floor(rs.length/2)))+"⟩";
  check("complete literal tree",M.get("deltaTree").full==="def deltaTree : CaseTree := "+tree(records));
  check("complete structural proof tree",M.get("delta_tree_closed").full==="theorem delta_tree_closed : deltaTree.AllClosed := by\n  exact "+proof(records));
  check("exact extension predicate",M.get("extendedCellB").full==="def extendedCellB (z : Boundary) : Bool := selectedCellB z || deltaTree.contains z");
  check("exact soundness composition",M.get("extended_cell_closed").full===`theorem extended_cell_closed (z : Boundary) (hz : extendedCellB z = true) : CaseClosed z := by
  simp only [extendedCellB, Bool.or_eq_true] at hz
  rcases hz with hbase | hdelta
  · exact CaseTree.membership_closed selectedTree selected_tree_closed z hbase
  · exact CaseTree.membership_closed deltaTree delta_tree_closed z hdelta`);
  const api=JSON.parse(I.api.text).definitions,needed=["Boundary","cellB","CaseClosed","boundaryCode","CaseTree","CaseTree.contains","CaseTree.AllClosed","CaseTree.membership_closed","selectedTree","selected_tree_closed","selectedCellB"];
  const apiRecords=[];
  for(const n of needed){const a=api.find(x=>x.name===n);check("full retained API "+n,!!a&&Object.values(I.dependencies).some(r=>r.text.includes(a.full)));apiRecords.push(a);}
  check("finite domain exact",I.dependencies.definitions.text.includes("∀ q : Fin 19, ∀ Hn hn bn gn kn : Fin 2,"));
  check("omitted fifth low carry is absent from cellB",!api.find(x=>x.name==="cellB").full.includes("uLow"));
  check("membership uses exact boundary equality",api.find(x=>x.name==="CaseTree.contains").full.includes("| .leaf a, b => decide (b = a)"));
  check("previous predicate definitional transport",api.find(x=>x.name==="selectedCellB").full==="def selectedCellB (z : Boundary) : Bool := selectedTree.contains z");
  check("only two planned prints",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["delta_tree_closed","extended_cell_closed"]));
  check("no untrusted proof escape",!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom /m.test(s));
  check("seventeen explicit CaseClosed unfolds",[...s.matchAll(/^  unfold CaseClosed$/gm)].length===17);
  check("seventeen kernel decisions",[...s.matchAll(/^  decide \+kernel$/gm)].length===17);
  check("generator exact module",I.generator.text.includes('module:"P196.W20ScalarT240.ClockZeroFiveRowDeltaCellFinite"'));
  check("generator maps same nine carry weights",I.generator.text.includes("[512,256,128,64,32,16,8,4,1]"));
  check("generator emits required unfold",I.generator.text.includes('"  unfold CaseClosed"'));
  return {schema:"p196-clock-five-delta17-independent-comparison-v1",status:"SOURCE_MATH_API_STRUCTURAL_PASS_NOT_INVOKED",source:I.source.pin,generator:I.generator.pin,census:I.census.pin,prior_source_index:I.prior_index,prior_review:I.prior_review,checks,check_count:checks.length,declarations:D,full_called_apis:apiRecords,records,expected_tree:tree(records),expected_proof:proof(records),counts:{declarations:38,new_cases:17,existing_cases:1737,combined_distinct_cases:1754,planned_prints:2,assignments_per_closed_case:608},execution:{Lean:0,kernel:0,generator:0,model:0,selector:0,census:0},qualification:"The saved zero-support entries were read directly. No cell arithmetic or generator was evaluated. The closed Lean decisions still require their first native invocation. Structural tree soundness is inherited, with exact Boundary equality at leaves and no ordering or key-injectivity premise."};
}
