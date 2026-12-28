function run(input,H){
  const checks=[];const add=(name,ok)=>checks.push({name,pass:!!ok});
  const extract=(s)=>{const m=[...s.matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)];const out={};for(let i=0;i<m.length;i++){const end=i+1<m.length?m[i+1].index:s.indexOf("\nend ",m[i].index);out[m[i][1]]=s.slice(m[i].index,end).trimEnd()+"\n";}return out;};
  const blocks=extract(input.source),donor=extract(input.donor_source),api=input.api;
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  add("source_pin",same(H(input.source),input.status.source));
  add("audit_pin",same(H(input.audit),input.status.audit));
  add("module_namespace",input.source.includes("namespace "+api.module+"\n")&&input.source.includes("\nend "+api.module+"\n"));
  add("two_endpoints",api.endpoints.length===2);
  add("28_declarations",Object.keys(blocks).length===28);
  add("no_proof_holes_or_axiom_declarations",!/(^|\s)(sorry|admit)(\s|$)|^\s*(axiom|opaque|unsafe)\s/m.test(input.source));
  add("no_native_decide",!input.source.includes("native_decide"));
  add("source_only_status",input.status.status==="SOURCE_ONLY_UNCOMPILED"&&input.status.compile_attempted===false&&input.status.native_acceptance===false);
  add("unresolved_original196",input.status.p196_status==="UNDECIDED");
  for(const name of input.delta.literal_helpers)add("literal_helper:"+name,blocks[name]===donor[name]);
  add("20_literal_helpers",input.delta.literal_helpers.length===20);
  for(const row of input.delta.changed_declarations){const name=row.after.match(/^(?:private )?theorem\s+(\w+)/)?.[1];add("donor_before:"+row.before_name,donor[row.before_name]===row.before);add("current_after:"+name,blocks[name]===row.after);}
  const expectedOrders=[["k","W","d","hcanon","hW","h0","h1","h2","h3"],["k","W","d","e","he","hcanon","hW","h0","h1","h2","h3"]];
  for(let i=0;i<api.endpoints.length;i++){const key=api.endpoints[i],name=key.slice(api.module.length+1),block=blocks[name];const raw=block?.slice(("theorem "+name).length,block.indexOf(":= by"));add("raw_public:"+name,api.raw_public_types[key]===raw);add("raw_expanded:"+name,api.raw_expanded_types[key]===raw);add("full_public:"+name,api.full_public_types[key]===raw?.trim());add("full_expanded:"+name,api.full_expanded_types[key]===raw?.trim());add("argument_order:"+name,same(api.argument_order[key],expectedOrders[i]));add("argument_count:"+name,api.explicit_argument_counts[key]===expectedOrders[i].length);add("explicit_imported_type:"+name,input.audit.includes("example"+raw+":= by\n  exact "+key+"\n    "+expectedOrders[i].join(" ")));add("source_and_imported_axiom_print:"+name,input.source.includes("#print axioms "+key)&&input.audit.includes("#print axioms "+key));add("raw_pin:"+name,same(H(raw),input.status.raw_type_pins[key]));}
  add("all_maps_have_exact_endpoint_set",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"].every(n=>same(Object.keys(api[n]),api.endpoints)));
  add("two_imported_examples",(input.audit.match(/^example$/gm)||[]).length===2&&api.explicit_imported_types===2);
  add("two_accepted_dependencies_literal",same(input.dependencies.accepted_dependencies,input.accepted_donor_dependencies));
  add("two_pending_dependencies",input.dependencies.pending_dependencies.length===2&&input.dependencies.pending_dependencies.every(x=>x.native_acceptance===false));
  const pinOnly=({bytes,sha256,git_blob})=>({bytes,sha256,git_blob});
  add("task52_dependency_source_pin",same(H(input.task52_source),pinOnly(input.dependencies.pending_dependencies[0].source)));
  add("lowfourth_dependency_source_pin",same(H(input.lowfourth_source),pinOnly(input.dependencies.pending_dependencies[1].source)));
  add("exact_four_imports",same(input.source.split("\n").filter(x=>x.startsWith("import ")),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",...input.dependencies.pending_dependencies.map(x=>x.module)].map(x=>"import "+x)));
  const incoming=blocks.actual196_one_five_ten_ten_incoming,frontier=blocks.actual196_ten_four_six_five_seven_nongrowing_frontier;
  add("source_width_five",incoming.includes("have hL5 := one_five_ten_ten_source_width_five")&&incoming.includes("(k-1) (W-1) p b c hbb hcb hcanP hL5"));
  add("incoming_second_forced_zero",incoming.includes("have ha0 : a = 0")&&incoming.includes("[10,4,6+9*b,4+9*c]"));
  add("standalone_boundary_six",incoming.includes("6 ≤ W")&&incoming.includes("W = 6 → b = 0 ∧ c = 0"));
  add("retained_same_initial_choice",frontier.includes("hnextP,hjoinP,hcases',?_")&&frontier.includes("intro hngP")&&frontier.includes("have hpre := hng.2.2.1"));
  add("original_growing_branch_kept",frontier.includes("[9,14,1+9*a,4+2*e+9*v]")&&frontier.includes("(L = 7 → v = 0)"));
  add("Task52_width_and_incoming_reused",frontier.includes(".actual196_ten_four_six_fifteen_width_lower")&&frontier.includes(".actual196_ten_four_six_fifteen_incoming"));
  add("same_q_predecessor",frontier.includes("actual_predecessor (k-1) W p hkP hcanP hW"));
  add("same_r_predecessor",frontier.includes("actual_predecessor ((k-1)-1) W q hkQ hcanQ hW"));
  add("same_s_predecessor",frontier.includes("(((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1 hr.2.2.2"));
  add("four_clock_public_canonical",api.full_public_types[api.endpoints[1]].includes("Canonical (orbit 196 ((((k-1)-1)-1)-1)) s (W-1)"));
  add("original_e_highcarry_retained",frontier.includes("[0,1,0,0,e]"));
  add("new_diagnostics_once",input.scalar_evidence.executions===1&&same(input.scalar_evidence.cases.map(x=>[x.states,x.satisfying,x.failures.length]),[[76,1,0],[152,8,0]]));
  add("no_old_scalar_replay",input.delta.prior_replays===0);
  add("no_native_processes",input.dependencies.native_processes===0);
  return {status:checks.every(x=>x.pass)?"PASS":"FAIL",qualification:"Author source/API checks only; not Lean compilation.",checks,total:checks.length,failed:checks.filter(x=>!x.pass).length};
}
module.exports={run};
