function review285Repair(input){
 const R=new Function(input.reader+";return makeTypeReader();")(),H=input.hash;
 const checks=[],add=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence});
 const d=JSON.parse(input.delta),g=d.groups[0],old=input.old_source,now=input.new_source,audit=input.audit;
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,t)=>s.split(t).length-1;
 add("single_exact_group",d.groups.length===1&&g.occurrences===1);
 add("old_source_whole_pin",eq(H(old),d.old_source),H(old));
 add("new_source_whole_pin",eq(H(now),d.new_source),H(now));
 add("unchanged_audit_whole_pin",eq(H(audit),d.unchanged_audit),H(audit));
 add("unique_forward_match",count(old,g.old)===1);
 add("unique_inverse_match",count(now,g.new)===1);
 add("whole_forward_reconstruction",old.replace(g.old,g.new)===now);
 add("whole_inverse_reconstruction",now.replace(g.new,g.old)===old);
 const inventory=t=>[...R.strip(t).matchAll(/^(?:private\s+)?(theorem|def)\s+([A-Za-z0-9_]+)/gm)].map(x=>({kind:x[1],name:x[2],private:x[0].startsWith("private")}));
 const before=inventory(old),after=inventory(now);
 add("declaration_inventory_exact",eq(before,after),{before:before.length,after:after.length});
 for(const x of before){
  const a=R.declaration(old,x.name),b=R.declaration(now,x.name);
  add("header_exact_"+x.name,a.header===b.header);
  if(x.name!=="low010_high111_above_sixteen")add("body_exact_"+x.name,a.body===b.body);
 }
 const prefix=t=>t.slice(0,t.indexOf("private theorem row_bit"));
 add("all_imports_opens_options_comments_exact",prefix(old)===prefix(now));
 const queries=t=>[...R.strip(t).matchAll(/^#(?:check|print axioms) (\S+)/gm)].map(x=>x[0]);
 add("source_queries_exact",eq(queries(old),queries(now)));
 add("audit_four_queries_preserved",queries(audit).length===4);
 const publicNames=before.filter(x=>!x.private&&x.kind==="theorem").map(x=>x.name);
 add("same_public_18_22_inputs",eq(publicNames.map(n=>R.declaration(now,n).groups.length),[18,22]),publicNames);
 const current=R.declaration(now,"low010_high111_above_sixteen");
 add("private_false_proposition_unchanged",current.result==="False"&&current.groups.length===15,current.groups.map(x=>x.name));
 add("exact_closed_finite_domain",current.body.includes("∀ (v : Fin 17) (x y z : Fin 2),"));
 add("actual_first_row_in_closed_formula",current.body.includes("let nextT := v.val%10+(v.val+x.val)%10"));
 add("actual_second_row_in_closed_formula",current.body.includes("let nextR := (nextT+1)%10+(nextT+y.val)%10"));
 add("all_three_actual_high_quotients",current.body.includes("(v.val+x.val)/10=1 →")&&current.body.includes("(nextT+y.val)/10=1 →")&&current.body.includes("(nextR+z.val)/10=1 → False := by decide"));
 add("existing_equalities_substitute_actual_t_r",current.body.includes("subst t\n  subst r"));
 add("only_existing_bounds_build_finite_values",current.body.includes("⟨u, Nat.lt_succ_of_le _uBound⟩")&&current.body.includes("⟨a, Nat.lt_succ_of_le _aBit⟩")&&current.body.includes("⟨b, Nat.lt_succ_of_le _bBit⟩")&&current.body.includes("⟨c, Nat.lt_succ_of_le _cBit⟩"));
 add("actual_high_facts_discharge_closed_implication",current.body.endsWith("⟨c, Nat.lt_succ_of_le _cBit⟩ _uHigh _tHigh _rHigh"));
 add("no_new_proof_escape",!(/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(R.strip(now))));
 add("reported_failure_location_matches_old_body",old.split("\n")[72].trim()==="have tBound : t≤13 := by omega",d.actual_failure);
 return{schema:"p196-source285-proof-repair-genuine-current-evidence-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),scope:"Exact one-private-proof successor only. No original source suite, author scalar screen, provider verification, or native execution."};
}
