function validateTwoSevenSources(P,S,K,M,H,inspect){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(name,v)=>{checks.push({name,passed:!!v});if(!v)throw Error(name);};
 const manifest=JSON.parse(P["manifest.json"]),registry=JSON.parse(P["registry.json"]).PhaseTenTwoSevenSource,headers=JSON.parse(P["endpoint_statements.json"]),deps=JSON.parse(P["dependency_bindings.json"]);
 check("two_modules_four_endpoints",manifest.module_count===2&&manifest.endpoint_count===4&&manifest.modules.length===2);
 const all=[];const parsed={};
 for(const row of manifest.modules){
  const t=P[row.path],p=inspect(t);parsed[row.module]=p;
  check("source_pin_"+row.module,H.sha256(t)===row.sha256&&H.utf8(t).length===row.utf8_bytes);
  check("imports_"+row.module,eq(p.imports,row.imports));check("audits_"+row.module,eq(p.audits,row.endpoints));
  check("no_proof_holes_"+row.module,!/\bsorry\b|\badmit\b|^\s*axiom\s|^\s*unsafe\s|^\s*opaque\s/m.test(t));
  for(const ep of row.endpoints){const declared=p.declarations[ep],rec=headers.find(x=>x.endpoint===ep);check("complete_header_"+ep,!!declared&&!!rec&&declared.header.replace(/\s*:=\s*$/,"").trim()===rec.statement&&rec.source_sha256===row.sha256);}
  all.push(...row.endpoints);
 }
 check("registry_ordered_modules",eq(registry.modules,manifest.modules.map(x=>x.module)));
 check("registry_ordered_four_endpoints",eq(registry.endpoints,all)&&new Set(all).size===4&&headers.length===4);
 check("registry_endpoint_module_map",eq(registry.endpoint_modules,Object.fromEntries(manifest.modules.flatMap(x=>x.endpoints.map(e=>[e,x.module])))));
 const by=new Map(K.pairs.map(x=>[x.module,x]));check("new_modules_not_accepted",manifest.modules.every(x=>!by.has(x.module)));
 for(const [path,t] of Object.entries(S)){const base=path.split("/").pop().replace(/\.lean\.txt$/,""),module=base==="NeutralRunInverse"?"P196.N152CarrySeparation.NeutralRunInverse":"P196.UniformCapLeftTailDynamics."+base;
  check("accepted_support_"+base,by.has(module)&&H.sha256(t)===by.get(module).source_sha256);
 }
 check("exact_accepted439_core",K.pairs.length===439&&deps.accepted_count===439&&deps.accepted_core_sha256==="dbc7ac56a96907f0a969587a44878f1ac414e6096897f9b826981d3cfc6ce1d7");
 for(const row of deps.pending_completion30.modules){const current=M.targets.find(x=>x.module===row.module),name=row.module.split(".").pop();check("pending30_pin_"+name,!!current&&eq(current,row)&&H.sha256(P["api/"+name+".lean.txt"])===row.source_sha256&&!by.has(row.module));}
 const raw=parsed["P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoSevenSource"],prior=inspect(P["api/RootEightPhaseTenTwoEightExclusion.lean.txt"]);
 for(const n of ["first10","second10","phase10_nine_second","first12","second12"]){const a=raw.declarations["UniformCapLeftTailDynamics.PhaseTenTwoSevenSource."+n],b=prior.declarations["UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion."+n];check("private_API_exact_"+n,!!a&&!!b&&a.header.replace(/\s+/g," ")===b.header.replace(/\s+/g," "));}
 const r=P["RootEightPhaseTenTwoSevenSource.lean"],p=P["RootEightPhaseTenTwoSevenPhysical.lean"];
 check("five_explicit_private_aliases",(r.match(/Lean\.mkPrivateNameCore/g)||[]).length===5&&!r.includes("run_tac")&&!r.includes("evalTactic"));
 check("complete_terminal_retained",r.includes("(digits A 0++[(z+exitCarry A 0)%10])")&&r.includes("(0::(digits A.reverse ((z+1)/10)).reverse)"));
 check("actual_quotient_retained",r.includes("have hqform : q=(r+e)/10")&&r.includes("have hin : (a+c)/10=1"));
 check("physical_same_B_producer_once",(p.match(/returning_phase10_two_early_branch_states Q h R z hz hrow10/g)||[]).length===1&&p.includes("refine ⟨B,htrace,?_⟩"));
 check("physical_both_true_T_ports",p.includes("exitCarry T 1=1 ∧ exitCarry T.reverse 1=0"));
 check("physical_nil_source_uses_full_terminal",p.includes("rw [hTimage,hnil] at hf")&&p.includes("rcases hz with rfl|rfl <;> simp [zeroShift,digits,exitCarry] at hf"));
 check("outside30_pending_scope",manifest.outside_frozen_completion30===true&&manifest.status==="SOURCE_ONLY_INDEPENDENT_REVIEW_AND_PROOF_GATES_PENDING");
 return {schema:"p196-two-seven-independent-text-validation/v1",status:"PASS_CLOUD_SOURCE_TEXT_METADATA",check_count:checks.length,checks,native_calls:0,compiler_calls:0,checker_calls:0,numeric_queries:0,proof_execution:false};
}
