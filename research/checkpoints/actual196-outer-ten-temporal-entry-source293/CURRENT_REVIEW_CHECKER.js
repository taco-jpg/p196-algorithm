function review293(x,makeTypeReader,fingerprint) {
 const checks=[]; const add=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 const R=makeTypeReader(),S=R.strip(x.source),A=R.strip(x.audit),F=R.strip(x.foundation);
 const sd=R.declaration(x.source,"same_actual196_outer_ten_temporal_descent");
 const ad=R.declaration(x.audit,"same_actual196_outer_ten_temporal_descent_literal");
 const defs={};
 for(const [name,raw] of [["Canonical",x.foundation],["OuterTenEntry",x.source],["FourStepTenReturn",x.source]]) {
  const d=R.defFrom(raw,name);defs[name]={params:d.params,ast:d.ast};
  add("actual_definition_"+name,JSON.stringify(defs[name])===JSON.stringify(x.types.definitions[name]),"Exact original defining text parsed independently");
 }
 const N=R.normalizer(defs),same=(a,b)=>JSON.stringify(N(a))===JSON.stringify(N(b));
 add("full_arity",sd.groups.length===5&&ad.groups.length===5,"5 source inputs / 5 full literal inputs");
 add("exact_caller_names",sd.groups.map(g=>g.name).join(",")==="t,d,W,hc,houter","No additional caller history or width guard");
 for(let i=0;i<sd.groups.length;i++) add("literal_input_"+sd.groups[i].name,same(sd.groups[i].ast,ad.groups[i].ast),"Full normalized input");
 add("literal_entire_result",same(sd.resultAst,ad.resultAst),"Complete result, including every state/edge and conditional first occurrence");
 add("literal_exact_application",ad.body==="by\n  exact same_actual196_outer_ten_temporal_descent t d W hc houter","Exact sole public theorem application");
 add("types_exact_current_header",sd.header===x.types.public_contract.header,"Current source full header");
 add("sole_source_import",JSON.stringify([...S.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]),"Accepted Foundation only");
 add("sole_audit_import",JSON.stringify([...A.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]))===JSON.stringify(["Actual196OuterTenTemporalEntryCore"]),"Current module only");
 add("public_inventory",[...S.matchAll(/^theorem\s+(\S+)/gm)].map(m=>m[1]).join(",")===sd.name,"One public endpoint");
 add("audit_inventory",[...A.matchAll(/^theorem\s+(\S+)/gm)].map(m=>m[1]).join(",")===ad.name,"One full literal endpoint");
 for(const [label,raw,name] of [["source",S,sd.name],["audit",A,ad.name]]) {
  add(label+"_check_inventory",JSON.stringify([...raw.matchAll(/^#check\s+(\S+)/gm)].map(m=>m[1]))===JSON.stringify([name]),"Exact query");
  add(label+"_axiom_inventory",JSON.stringify([...raw.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]))===JSON.stringify([name]),"Exact query");
  add(label+"_no_untrusted_proof_escape",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(?=\s|$)/m.test(raw),"No custom axiom, admitted proof or native_decide");
 }
 add("source_namespace",S.includes("namespace P196.Research.Actual196OuterTenTemporalEntry\n"),"Actual namespace retained");
 add("audit_namespace",A.includes("namespace P196.Research.Actual196OuterTenTemporalEntry\n"),"Literal uses exact existing namespace");
 add("finite_heartbeats",S.includes("set_option maxHeartbeats 8000000")&&!/maxHeartbeats\s+0\b/.test(S),"Finite unchanged source setting");
 add("type_reader_identity",fingerprint(x.types.reader.text).git_blob_sha1==="4e2bf96be8d4f8c3e11bfc23b455e269a67594fb","Exact reader, no author checker executed");
 for(const d of x.types.computational_definitions) {
  const actual=R.declaration(x.source,d.name);
  add("computational_definition_"+d.name,actual.header===d.header&&actual.body===d.body,"Complete exact current definition, not an inferred convention");
 }
 const api=[
 ["iterPairs_representation","Canonical (orbit n k) e (iterPairs q L k).1","columnSum e (iterPairs q L k).1 i = (iterPairs q L k).2 i"],
 ["iterPairs_admissible","(ha : Admissible L q)","Admissible (iterPairs q L k).1 (iterPairs q L k).2"],
 ["canonical_admissible","(hc : Canonical n d L)","Admissible L (columnSum d L)"],
 ["carry_bounded","q i ≤ 18","i ≤ L → carry q i ≤ 1"],
 ["folded_carry_transition","q j = q (L - 1 - j)","carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
 ["next_column_no_overflow","(hc : carry q L = 0)","2 * q i + carry q i + carry q (L - 1 - i)"],
 ["next_column_overflow_outer","(hc : carry q L = 1)","nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"],
 ["decimalLength_of_canonical","(hc : Canonical n d L)","decimalLength n = L"],
 ["value_injective","value a L = value b L","∀ i, i < L → a i = b i"]];
 for(const [name,p,q] of api) {
  const m=new RegExp("^(?:private )?theorem\\s+"+name+"\\b","m").exec(F);
  const h=m?F.slice(m.index,F.indexOf(":=",m.index)):"";
  add("public_supplier_"+name,!!m&&!m[0].startsWith("private ")&&h.includes(p)&&h.includes(q),"Whole accepted Foundation declaration, exact required hypotheses and result");
 }
 add("actual_iterPairs_recurrence",F.includes("(nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)"),"Actual changing-width recurrence used by definitional equalities");
 const patterns=[
 ["fixed_seed","seed_canonical","Canonical 196 SeedDigits 3"],
 ["same_admissibility","actual_admissible","CarryHistory.iterPairs_admissible (columnSum SeedDigits 3) 3 t"],
 ["same_numeric_history","actual_representation","iterPairs_representation 196 SeedDigits (columnSum SeedDigits 3) 3 t"],
 ["nongrowing_exact_width","width_nongrowing","simp only [nextWidth, hg, if_true]"],
 ["growing_exact_width","width_growing","simp only [nextWidth, hg, Nat.one_ne_zero, if_false]"],
 ["head_symmetry_guard","exact_head_preimages","folded_carry_transition q N 0 hq.1 hq.2.2.2.1"],
 ["bounded_final_carry","exact_head_preimages","carry_bounded q N hq.2.2.1 N (Nat.le_refl N)"],
 ["exhaustive_growth_split","exact_head_preimages","by_cases zero : g=0"],
 ["nongrowing_exact_row","exact_head_preimages","next_column_no_overflow q N 0 hq.1 hq.2.2.2.1 nongrowing"],
 ["growing_exact_row","exact_head_preimages","next_column_overflow_outer q N hq.1 growing"],
 ["first_entry9","first_route_or_return","⟨a,rfl,aNine,aGrow,width_growing a aGrow⟩"],
 ["second_entry14","first_route_or_return","⟨b,rfl,bFourteen,aFive,bGrow,aFlat,width_two b bGrow aFlat⟩"],
 ["third_entry11","first_route_or_return","width_three c cGrow bFlat aFlat"],
 ["same_four_step_edge","first_route_or_return","dGrow,cFlat,bFlat,aFlat,width_four d dGrow cFlat bFlat aFlat"],
 ["finite_time_induction","finite_temporal_descent","induction t using Nat.strong_induction_on"],
 ["strict_earlier_time","finite_temporal_descent","have earlier : s<t := by omega"],
 ["same_recursive_head","finite_temporal_descent","ih s earlier edge.1"],
 ["same_time_join","finite_temporal_descent","time.trans (four_step_join s r count oldTime)"],
 ["old_all_heads","finite_temporal_descent","exact heads j previous"],
 ["old_all_edges","finite_temporal_descent","exact edges j previous"],
 ["append_exact_edge","finite_temporal_descent","rw [←oldTime]\n          exact edge"],
 ["exact_width_projection","finite_temporal_descent","edge.2.2.2.2.2.2.2.2.2"],
 ["current_canonical_join",sd.name,"same_canonical_columns (orbit 196 t) e d W represented hc i hi"],
 ["same_descent_once",sd.name,"finite_temporal_descent t hten"],
 ["all_actual_history",sd.name,"exact actual_representation u"],
 ["conditional_first_guard",sd.name,"first r earlier originHead"]];
 for(const [label,name,p] of patterns) {const d=R.declaration(x.source,name);add(label,(d.header+"\n"+d.body).includes(p),"Current proof span read independently");}
 add("no_time_subtraction",!R.declaration(x.source,"first_route_or_return").body.includes("t-"),"Successor cases preserve all small times");
 add("four_terminal_seed_cases",(R.declaration(x.source,"first_route_or_return").body.match(/ActualHead 0≠/g)||[]).length===4,"Exact seed head7 closes times0..3");
 add("first_occurrence_guard_is_result",sd.result.includes("((∀ u, u<t → ActualHead u≠10) → r=t ∧ count=0)")&&!sd.groups.some(g=>g.type.includes("ActualHead")),"No hidden first-occurrence caller assumption or unconditional origin-minimum claim");
 add("complete_width_rank",sd.result.includes("W=ActualWidth r+count"),"Width increment equals same return count");
 for(const [path,file] of Object.entries(x.files)) {
  const pin=fingerprint(file.raw);
  const row=x.index.members.find(y=>y.path===path),rb=x.readback.rows.find(y=>y.path===path);
  add("current_whole_binding:"+path,row&&rb&&row.git_blob_sha1===pin.git_blob_sha1&&row.sha256===pin.sha256&&row.bytes===pin.bytes&&rb.git_blob_sha1===pin.git_blob_sha1&&rb.whole_readback===true,"Own current whole body bound independently to author index/readback");
 }
 add("source_pin_exact",fingerprint(x.source).git_blob_sha1==="4f9779f0ba4b70312aca26cd562c394f194d91f9","Frozen source");
 add("audit_pin_exact",fingerprint(x.audit).git_blob_sha1==="a0ed5b6c1694258737f34243b6a4e090e57a5e8f","Frozen full audit");
 add("foundation_pin_exact",fingerprint(x.foundation).git_blob_sha1==="8a865176625283648a8a20dd2411ed77670eb0a2","Whole accepted supplier source");
 return {schema:"P196_SOURCE293_GENUINE_CURRENT_COMPARISONS_V1",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),author_checker_executed:false,old_suite_executed:false,native_executed:false};
}
