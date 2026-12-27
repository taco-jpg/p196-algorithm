function consumeRegisterSourceAPI(generic,focused,review,prereq,readback,describe) {
 const rows=[];const eq=(name,got,want)=>{const pass=JSON.stringify(got)===JSON.stringify(want);rows.push({name,got,want,pass});if(!pass)throw Error(name);};
 eq("generic/source",describe(generic),review.generic_donor.source);
 eq("focused/source",describe(focused),review.source);
 eq("generic/source_status",review.generic_donor.status,"PASS_SOURCE_API_UNCOMPILED");
 eq("focused/source_status",review.status,"PASS_ADAPTIVE_THIRD_PREFIX_REGISTER_SOURCE_API");
 eq("peer_failures",review.current_comparisons.failed,0);
 eq("peer_comparisons",review.current_comparisons.passed,632);
 eq("peer_observations",review.static_observations,18);
 eq("peer_blockers",review.identified_source_blockers,[]);
 eq("peer_readback",readback.all_exact,true);
 eq("base_imports",prereq.accepted_base_count,13);
 eq("generic/closure",prereq.stages[0].total_closure,14);
 eq("focused/closure",prereq.stages[1].total_closure,15);
 eq("generic/import",generic.split("\n")[0],"import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core");
 eq("focused/import",focused.split("\n")[0],"import P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001");
 for(const [label,source,statements] of [["generic",generic,review.generic_donor.public_statement_evidence],["focused",focused,review.public_statement_evidence]]) {
  eq(label+"/endpoints",statements.length,5);
  eq(label+"/forbidden_proof_terms",/\b(?:sorry|admit|native_decide|unsafe)\b/.test(source),false);
  eq(label+"/axiom_declarations",/^\s*(?:private\s+)?axiom\s/m.test(source),false);
  for(const st of statements)eq(label+"/statement/"+st.name,source.includes(st.type+" := by"),true);
  eq(label+"/axiom_commands",(source.match(/^#print axioms /gm)||[]).length,5);
  eq(label+"/seed_premise",source.includes("(hseed : M.accepts ⟨[7], some 18⟩)"),true);
  eq(label+"/center_preserved",source.includes("final s c := M.final (projectState s) c"),true);
 }
 return {schema:"p196.root.register_source_API_consumption.v1",status:"PASS_CURRENT_SOURCE_API_BINDINGS_ONLY",passed:rows.length,failed:0,rows,old_632_comparisons_replayed:0,compiler_calls:0,kernel_calls:0,actual_full_acceptance:false,P196:"UNRESOLVED"};
}