function checkIncomingNine(api, baseline, P) {
  const checks=[],findings=[];
  function check(label,condition){const pass=condition===true;checks.push({label,pass});if(!pass)findings.push({label});}
  function sameId(a,b){return !!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
  const whole=new Map(api.whole_sources.map(s=>[s.module,s]));
  const nodes=new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
  const decls=[...api.retained_defining_contracts,...api.own_declarations],seen=new Set();
  const key=d=>(d.visibility==="private"?d.module+"::":"")+d.qualified_name;
  check("own-source-count",api.subjects.length===2);
  check("whole-module-unique",whole.size===api.whole_sources.length);
  check("whole-current-counts",P.equal(api.counts,baseline.expected_counts));
  check("all-execution-flags-false",Object.values(api.execution).every(v=>v===false));
  check("independent-peer-pending",api.independent_peer==="PENDING_CURRENT_PAIR");
  for(const s of api.subjects){
    const b=baseline.own_source_identities.find(b=>b.module===s.module);
    check("subject-pin:"+s.module,sameId(P.textPin(s.full_source),s.source));
    check("subject-baseline:"+s.module,!!b&&sameId(s.source,b.source));
    check("subject-imports:"+s.module,P.equal([...s.full_source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),s.imports));
    check("subject-options:"+s.module,P.equal([...s.full_source.matchAll(/^set_option [^\n]+$/gm)].map(m=>m[0]),s.options));
    check("subject-audit-order:"+s.module,P.equal([...s.full_source.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]),s.audits));
    check("subject-audit-records:"+s.module,P.equal(s.audit_records,b.audits));
    check("subject-whole-identity:"+s.module,whole.has(s.module)&&sameId(whole.get(s.module).source,s.source));
    check("subject-no-placeholder:"+s.module,!/^\s*(axiom |unsafe )|\b(sorry|admit|native_decide)\b|#eval|#reduce/m.test(s.full_source));
    for(const a of s.audit_records){
      const d=api.own_declarations.find(d=>d.module===s.module&&d.name===a.name);
      check("audit-defining-public:"+s.module+":"+a.name,!!d&&d.visibility==="public"&&a.private===false);
      check("audit-exact-print-name:"+s.module+":"+a.name,!!d&&a.expected_printed_name===d.qualified_name);
    }
  }
  for(const s of api.whole_sources){
    check("whole-pin:"+s.module,sameId(P.textPin(s.full_source),s.source));
    check("whole-node:"+s.module,nodes.has(s.module)&&sameId(nodes.get(s.module).source,s.source));
    check("whole-imports:"+s.module,P.equal([...s.full_source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),s.imports));
  }
  for(const d of decls){
    const s=whole.get(d.module);
    check("decl-unique:"+key(d),!seen.has(key(d)));seen.add(key(d));
    check("decl-source:"+d.module+":"+d.name,!!s&&sameId(s.source,d.source));
    check("decl-whole-occurrence:"+d.module+":"+d.name,!!s&&s.full_source.includes(d.full_declaration));
    check("decl-body-id:"+d.module+":"+d.name,sameId(P.textPin(d.full_declaration),d.declaration_identity));
    check("decl-type-prefix:"+d.module+":"+d.name,d.full_declaration.startsWith(d.full_type));
  }
  for(const b of baseline.retained_defining_identities){
    const d=api.retained_defining_contracts.find(d=>d.module===b.module&&d.qualified_name===b.qualified_name);
    check("retained-identity:"+b.module+":"+b.qualified_name,!!d&&sameId(d.source,b.source)&&sameId(d.declaration_identity,b.declaration_identity));
  }
  for(const u of baseline.type_overlay.updates){
    const d=api.retained_defining_contracts.find(d=>d.qualified_name===u.qualified_name&&sameId(d.source,u.source));
    check("inherited-type-correction:"+u.qualified_name,!!d&&d.full_type===u.after&&d.full_declaration===u.full_defining_declaration);
  }
  for(const d of api.direct_contracts){
    const f=decls.find(c=>c.module===d.module&&c.qualified_name===d.qualified_name);
    check("direct-full-contract:"+d.module+":"+d.name,!!f&&P.equal(f,d));
  }
  for(const a of api.direct_private_helper_bindings){
    const binding=whole.get(a.binding_module),target=whole.get(a.target_module);
    check("alias-binding-source:"+a.local_alias,!!binding&&sameId(binding.source,a.binding_source));
    check("alias-binding-full:"+a.local_alias,!!binding&&binding.full_source.includes(a.full_binding));
    check("alias-target-source:"+a.local_alias,!!target&&sameId(target.source,a.target_source));
    check("alias-target-full:"+a.local_alias,!!target&&target.full_source.includes(a.target_declaration.full_declaration));
    check("alias-local-full:"+a.local_alias,api.subjects[1].full_source.includes(a.local_declaration));
  }
  const edgeRows=api.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));
  check("exact-import-edge-list",P.equal(edgeRows,api.current_boundary.edges));
  const order=new Map(api.current_boundary.topological_modules.map((m,i)=>[m,i]));
  const selected=new Map(baseline.selected_rows.map(s=>[s.module,s]));
  for(const n of api.current_boundary.nodes){
    check("node-topological-presence:"+n.module,order.has(n.module));
    const s=selected.get(n.module);
    if(s){
      check("selected63-exact-source:"+n.module,sameId(n.source,s.source));
      check("selected63-exact-index:"+n.module,n.current_selection.candidate_index===s.index);
      check("selected63-no-outcome:"+n.module,n.status==="FROZEN_NATIVE63_SOURCE_OUTCOME_UNKNOWN");
      check("selected63-authority:"+n.module,n.current_selection.git_blob===baseline.frozen_selection63.git_blob);
    } else if(n.status==="ACCEPTED1073_RESTORE_ONLY"){
      check("accepted1073-authority:"+n.module,n.authority.git_blob==="6d8c7a26a398814bc7a44013688b59583fd61bf7");
    } else {
      check("outside63-not-accepted:"+n.module,/SOURCE_ONLY/.test(n.status)&&!n.accepted_object);
    }
  }
  for(const e of edgeRows){
    check("edge-target:"+e.from+"->"+e.to,e.kind==="sdk"?["Std","Lean"].includes(e.to):nodes.has(e.to));
    if(e.kind==="project")check("edge-order:"+e.from+"->"+e.to,order.get(e.to)<order.get(e.from));
  }
  check("no-missing-or-cycle",api.current_boundary.missing.length===0&&api.current_boundary.cycles.length===0);
  check("canonical-consumption756",api.current_boundary.canonical.consumed.git_blob==="158850b76bffd6fe59bd920059f896f363f5940b");
  for(const op of baseline.inverse.operations){
    const s=api.subjects.find(s=>s.relative_source===op.path);
    check("addition-whole:"+op.path,op.before===""&&!!s&&op.after===s.full_source&&sameId(op.after_identity,s.source));
  }
  const pc=baseline.inverse.partial_completion,part=baseline.partial;
  const current=api.subjects[1].full_source,prefix=part.raw.slice(0,pc.common_prefix_utf16);
  check("partial-before-pin",sameId(P.textPin(part.raw),pc.before));
  check("partial-after-pin",sameId(P.textPin(current),pc.after));
  check("partial-whole-forward",prefix+pc.after_suffix===current);
  check("partial-whole-reverse",prefix+pc.before_suffix===part.raw);
  check("partial-declarations-unchanged",current.startsWith(prefix));
  const own=api.own_declarations,original=own.find(d=>d.name==="OriginalProfile"),builder=own.find(d=>d.name==="profile_original");
  const field=original.full_declaration.match(/  prior : ([^\n]+)/);
  check("full105-prior-type",!!field&&field[1].startsWith("Terminal69FiveThirteenLateOne.OriginalProfile width rows base "));
  check("full105-prior-order",!!field&&field[1].split(" ").slice(4).join(" ")===baseline.original105_argument_order.join(" "));
  check("full105-exact-prior-assignment",builder.full_declaration.includes("exact {prior:=old,incoming_columns:=incoming_columns,actual_bounds:=actual_bounds}"));
  check("same-seven-prior-R13-root5",builder.full_declaration.includes("old.prior.prior.prior.prior.prior.prior.prior.thirteen"));
  check("same-conditional-LateOne-object",own.find(d=>d.name==="profile_late_incoming").full_declaration.includes("prior:=old"));
  check("fresh-cut-shape",P.equal(api.witnesses.new.fresh_cuts,[[69,9],[70,9],[71,9],[72,9],[73,8]]));
  check("exact-crops",P.equal(api.crops,[[69,9,9],[70,9,9],[71,9,9],[72,9,8],[73,8,8]]));
  check("width-internal",api.width.internal===true&&api.width.new_public_premise===false);
  return {schema:"P196_R13_INCOMING_NINE_AUTHOR_TEXT_CHECKS_V1",scope:"TEXT_AND_METADATA_ONLY",counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,findings:findings.length},findings,checks,execution:api.execution};
}
