function check010ProofRepair(input) {
 const U=Function(input.utility_source+";return P196RawDataBytes;")();
 const c=input.correction,rows=[];
 let stage="third",body=c.first_third_body;
 const details=[];
 for(const x of c.changes){
   if(x.label.startsWith("counter")&&stage!=="counter"){if(body!==c.repaired_third_body)throw Error("Third final body mismatch");stage="counter";body=c.first_counter_body;}
   const identity=U.rawIdentity(U.utf8Encode(body));
   const count=body.split(x.from).length-1;
   if(identity.computed_git_blob!==x.before.computed_git_blob||count!==x.occurrences)throw Error("Original patch operand mismatch "+x.label);
   body=body.split(x.from).join(x.to);
   if(U.rawIdentity(U.utf8Encode(body)).computed_git_blob!==x.after.computed_git_blob)throw Error("Patch successor mismatch "+x.label);
   details.push({label:x.label,occurrences:count,pass:true});
 }
 rows.push({name:"complete_exact_private_proof_edit_chain",pass:body===c.repaired_counter_body,detail:details});
 function header(s,n){const a=s.indexOf("theorem "+n)+("theorem "+n).length,b=s.indexOf(" := by",a);if(a<("theorem "+n).length||b<0)throw Error("Missing header "+n);return s.slice(a,b);}
 const pubs=[["third","physical010_ten_nine_third_profiles"],["third","third_profile_bounds"],["counter","actual_raw010_ten_nine_counterexample"],["counter","sample_numeric_steps"]];
 const h=pubs.map(([k,n])=>({name:n,pass:header(c["first_"+k+"_body"],n)===header(c["repaired_"+k+"_body"],n)}));
 rows.push({name:"all_four_public_types_byte_unchanged",pass:h.every(x=>x.pass),detail:h});
 const unavailable=/\b(?:norm_num|interval_cases|by_contra|sorry|admit|axiom|native_decide|unsafe)\b/;
 rows.push({name:"selected_source_uses_available_core_proof_tactics",pass:!unavailable.test(c.repaired_third_body)&&!unavailable.test(c.repaired_counter_body)&&c.repaired_counter_body.includes("rcases hCases with rfl | rfl | rfl | rfl | rfl"),detail:"Explicit bounded cases, simp only constant reductions, omega and decide; no additional imports or axioms."});
 const identities=[["third",input.selected_third],["counter",input.selected_counter]].map(([k,r])=>({role:k,pass:U.rawIdentity(U.utf8Encode(c["repaired_"+k+"_body"])).computed_git_blob===r.git_blob}));
 rows.push({name:"selected_pair_binding_and_history",pass:identities.every(x=>x.pass)&&input.original_author_result.failed===0&&input.original_author_result.passed===9&&input.no_old_checker_replay===true,detail:{identities,original_author:"9PASS retained without replay; tactic availability issue is new peer finding",native:0}});
 return {schema:"p196.010-third-proof-repair.focused-result.v1",status:rows.every(x=>x.pass)?"PASS_SOURCE_REPAIR_ONLY":"FAILED",groups:rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,old_author_checker_replay:0,numeric_fixture_replay:0,provider_replay:0,native:0};
}
