return function checkScalarProposal(I,H){
 const P=JSON.parse(I.proposal),R=JSON.parse(I.ready),F=JSON.parse(I.guard),G=JSON.parse(I.registry),checks=[];
 function ck(name,b){checks.push({name,pass:!!b});}function pinEq(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob}
 const C=JSON.parse(I.original_config),foundation=R.restored_accepted_objects.find(r=>r.module==="P196.Foundations.LychrelDigitSums");
 ck("Proposal disabled after first measured result",P.status==="UNSELECTED_POST_646137_MEASURED_RESULT_REQUIRED"&&P.existing_first_entry.actual_result===null);
 ck("Frozen646 tuple unchanged",pinEq(P.existing_first_entry.adapter,JSON.parse(I.frozen_config).adapter_pin)&&pinEq(P.existing_first_entry.guard,H.pin(I.guard))&&pinEq(P.existing_first_entry.config,H.pin(I.frozen_config))&&pinEq(P.existing_first_entry.map,H.pin(I.frozen_map))&&pinEq(P.existing_first_entry.expected_rebind,H.pin(I.frozen_rebind)));
 ck("Original ready exact",pinEq(P.prepared_basis.ready,H.pin(I.ready)));
 ck("125 original copied providers remain original",R.provider_count===125&&R.restored_accepted_objects.length===125);
 ck("1497 original runtime records",P.prepared_basis.runtime_inventory_count===1497&&R.runtime_records.length===1497);
 for(const k of ["official_checker","lean"]){const p=P.prepared_basis[k];ck(k+" original runtime identity",R.runtime_records.some(r=>r.path===p.path&&pinEq(r,p)&&r.permissions===p.permissions));}
 ck("All native and provider actions zero",["native_actions","provider_replays","restoration_actions","artifact_downloads","ref_actions"].every(k=>P[k]===0));
 ck("Original execution limits",JSON.stringify(P.execution_policy.limits)===JSON.stringify(C.limits)&&P.execution_policy.runner_budget_seconds===750&&P.execution_policy.finalization_reserve_seconds===30);
 ck("Two independent one-provider contexts",P.targets.length===2&&P.scope.per_context.accepted_providers===1&&P.scope.per_context.pending_providers===0&&P.scope.per_context.targets===1&&P.scope.per_context.project_nodes===2&&P.scope.per_context.project_edges===1&&P.scope.two_entries_are_independent===true&&P.scope.target_iteration_automatic===false);
 for(let i=0;i<2;i++){
  const t=P.targets[i],m=I.materials[i],plan=JSON.parse(m.plan),old=plan.targets[0],peer=JSON.parse(m.peer),s=t.target_spec,pre=t.id+" ";
  ck(pre+"module/source/plan exact",t.module===old.module&&pinEq(t.source,H.pin(m.source))&&pinEq(t.plan,H.pin(m.plan)));
  ck(pre+"literal full/imported exact",pinEq(t.full,H.pin(m.full))&&pinEq(t.imported,H.pin(m.imported)));
  ck(pre+"distinct source peer exact",pinEq(t.distinct_source_peer,H.pin(m.peer))&&pinEq(peer.source,t.source)&&pinEq(peer.plan,t.plan)&&peer.review==="INDEPENDENT_SOURCE_API_REVIEW_CLOSED"&&peer.failures===0);
  ck(pre+"one original Foundation",Object.keys(plan.providers).length===1&&plan.providers["P196.Foundations.LychrelDigitSums"].imports.join(",")==="Std"&&plan.pending_provider_count===0);
  ck(pre+"disabled target",s.enabled===false&&s.activation_authority==="NONE_UNACTIVATED_REVIEW_REQUIRED");
  ck(pre+"public counts",s.public_theorem_declarations===2&&s.predicate_declarations===1&&s.literal_declarations===3);
  ck(pre+"five input files",t.provider_copies.length===2&&t.original_source_staging.length===3);
  for(const c of t.provider_copies){const kind=c.kind,row=plan.providers["P196.Foundations.LychrelDigitSums"][kind];ck(pre+kind+" exact original copied identity",pinEq(c.pin,row)&&c.from===foundation[kind+"_path"]&&c.mode===292&&c.network_acquisition===false&&c.provider_execution===false&&c.to.startsWith(t.context+"/work/"));}
  const texts={source:m.source,imported_axiom:m.imported,audit:m.full};
  for(const [kind,text]of Object.entries(texts)){
    const commands=text.split("\n").filter(l=>l.trimStart().startsWith("#"));
    ck(pre+kind+" complete literal command sequence",JSON.stringify(commands)===JSON.stringify(s[kind+"_commands"]));
    ck(pre+kind+" complete event order",commands.length===s[kind+"_queries"].length&&commands.every((line,j)=>{const q=s[kind+"_queries"][j];return line.startsWith(q[0]==="check"?"#check ":"#print axioms ")&&line.endsWith(q[1].split(".").pop());}));
    ck(pre+kind+" exact source pin",s[kind+"_git_sha1"]===H.pin(text).git_blob&&s[kind+"_pin"][0]===H.pin(text).bytes&&s[kind+"_pin"][1]===H.pin(text).sha256);
    ck(pre+kind+" correct imports",JSON.stringify([...text.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(r=>r[1]))===JSON.stringify(s[kind+"_imports"]));
    ck(pre+kind+" staged exact source",t.original_source_staging.some(r=>r.kind===kind&&pinEq(r.pin,H.pin(text))&&r.mode===292&&r.to===t.context+"/work/source/"+s[kind+"_path"]));
  }
  ck(pre+"3/0/6/3 complete query events",JSON.stringify(t.proposed_four_stage_event_counts)==="[3,0,6,3]");
  ck(pre+"original3/0/3/3 retained",JSON.stringify(t.original_plan_count_field)==="[3,0,3,3]"&&JSON.stringify(t.axiom_only_counts)==="[3,0,3,3]");
  ck(pre+"separate source consumption path",t.consumption_path===C.consumption_root+"/"+t.source.git_blob+".json");
  ck(pre+"unconsumed in exact bounded snapshot",!F.consumed_source_ids.includes(t.source.git_blob)&&!F.reserved_source_ids.includes(t.source.git_blob));
  ck(pre+"no existing canonical source/module",G.every(r=>r.module!==t.module&&r.source.git_blob!==t.source.git_blob));
  ck(pre+"isolated project import path",t.runtime_environment.LEAN_PATH===t.context+"/work/objects:"+C.toolchain+"/lib/lean");
  ck(pre+"stage count/order",t.four_stage_commands.length===4&&t.four_stage_commands.map(r=>r.kind).join(",")==="compile,default_replay,imported_axiom_audit,full_literal_audit");
  ck(pre+"same official checker",t.four_stage_commands[1].argv[0]===P.prepared_basis.official_checker.path&&t.four_stage_commands[1].argv[1]===t.module);
  ck(pre+"commands do not execute",t.four_stage_commands.every(r=>r.execute===false&&r.cwd===t.context+"/work/source"));
  ck(pre+"no source/audit/provider edits",t.source_provider_or_audit_change===false&&t.native_actions===0);
 }
 ck("No current context paths overwritten",P.targets.every(t=>t.context!==R.context&&t.provider_copies.every(r=>r.from!==r.to)&&t.original_source_staging.every(r=>!r.to.startsWith(R.context+"/"))));
 ck("Distinct next contexts",new Set(P.targets.map(t=>t.context)).size===2);
 return{schema:"p196.scalar-minimal-selection-data-check.v1",status:checks.every(r=>r.pass)?"PASS_UNSELECTED_DATA_ONLY":"FAIL",comparisons:checks.length,failures:checks.filter(r=>!r.pass),checks,new_math_proofs:0,python_executions:0,lean_executions:0,provider_replays:0,activation_actions:0};
};