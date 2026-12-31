function checkFourPairs(x, textPin) {
  const checks=[];
  const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(!ok?{detail}: {})});
  const a=x.api, W=new Map(a.whole_sources.map(s=>[s.module,s])), N=new Map(a.current_boundary.nodes.map(n=>[n.module,n]));
  const R=new Map(x.registry.map(r=>[r.module,r])), S=new Map(x.selection.subjects.map(s=>[s.module,s])), C=new Set(x.ledger.consumed_source_ids);
  const importOf=raw=>Array.from(raw.matchAll(/^import\s+([^\n]+)$/gm)).flatMap(m=>m[1].trim().split(/\s+/));
  const auditsOf=raw=>Array.from(raw.matchAll(/^#print axioms\s+(.+)$/gm),m=>m[1].trim());
  const optionOf=raw=>Array.from(raw.matchAll(/^set_option\s+.+$/gm),m=>m[0]);
  const simplepin=(p,q)=>eq(pin(p),pin(q));
  add("API.three_subjects",a.subjects.length===3);
  add("API.whole_sources_unique",W.size===97&&W.size===a.whole_sources.length);
  add("API.own_declaration_count",a.own_declarations.length===82);
  add("API.retained_declaration_count",a.retained_defining_contracts.length===1276);
  add("API.direct_count",a.direct_defining_contracts.length===23);
  add("API.private_alias_count",a.direct_private_helper_bindings.length===2);
  add("API.public_alias_count",a.public_alias_bindings.length===1);
  for(const s of a.whole_sources) {
    const pref="whole."+s.module;
    add(pref+".hash",simplepin(textPin(s.full_source),s.source));
    add(pref+".imports",eq(importOf(s.full_source),s.imports));
    add(pref+".node",!!N.get(s.module)&&simplepin(s.source,N.get(s.module).source));
    add(pref+".node_imports",eq(s.imports,N.get(s.module)?.imports));
  }
  const dSets=[["own",a.own_declarations],["retained",a.retained_defining_contracts],["direct",a.direct_defining_contracts]];
  for(const [set,ds] of dSets) {
    for(const [i,d] of ds.entries()) {
      const key=set+"."+i+"."+d.qualified_name,s=W.get(d.module);
      add(key+".source",!!s&&simplepin(s.source,d.source));
      add(key+".fullbody_offset",!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
      add(key+".declaration_hash",simplepin(textPin(d.full_declaration),d.declaration_identity));
      add(key+".header_nonempty",typeof d.full_type==="string"&&d.full_type.length>0&&d.full_declaration.startsWith(d.full_type));
      const rem=d.full_declaration.slice(d.full_type.length).trimStart();
      add(key+".header_boundary",/^(?::=|where\b|\||$|deriving\b)/.test(rem),rem.slice(0,120));
    }
  }
  for(const s of a.subjects) {
    const pref="subject."+s.module;
    add(pref+".hash",simplepin(textPin(s.full_source),s.source));
    add(pref+".wholebody",s.full_source===W.get(s.module)?.full_source);
    add(pref+".imports",eq(importOf(s.full_source),s.imports));
    add(pref+".options",eq(optionOf(s.full_source),s.options));
    add(pref+".ordered_print_lines",eq(auditsOf(s.full_source).map(n=>"#print axioms "+n),s.ordered_audits.map(row=>row.command)));
    const expected=auditsOf(s.full_source).map(n=>n.includes(".")?n:s.namespace+"."+n);
    add(pref+".public_audit_names",eq(expected,s.audits.map(q=>q.qualified_name))&&eq(expected,s.expected_printed_names));
    add(pref+".audited_declarations_public",expected.every(q=>a.own_declarations.some(d=>d.module===s.module&&d.qualified_name===q&&d.visibility==="public")));
    add(pref+".unconsumed",!C.has(s.source.git_blob));
    add(pref+".not_in_65",!S.has(s.module));
    add(pref+".not_accepted",!R.has(s.module));
    add(pref+".no_prohibited_proof_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.full_source.replace(/^#print axioms.*$/gm,"").replace(/\/-[\s\S]*?-\//g,"")));
  }
  add("subjects.bytes",a.subjects.reduce((n,s)=>n+s.source.bytes,0)===101079);
  add("subjects.audit_total",a.subjects.reduce((n,s)=>n+s.audits.length,0)===26);
  const inv=x.inverse,cur=a.subjects[2].full_source,delta=x.identifierInverse;
  add("inverse.absent_before",inv.before.kind==="absent");
  add("inverse.forward_body",inv.forward.length===1&&inv.forward[0].operation==="create_file"&&inv.forward[0].full_text===cur);
  add("inverse.after_hash",simplepin(inv.after,textPin(cur)));
  add("inverse.reverse_exact",inv.reverse.length===1&&inv.reverse[0].operation==="remove_exact_file"&&simplepin(inv.reverse[0].expected,textPin(cur)));
  add("inverse.same_path",inv.forward[0].path===inv.reverse[0].path&&inv.forward[0].path===a.subjects[2].relative_source);
  add("identifier.before_hash",simplepin(textPin(delta.full_before),delta.before));
  add("identifier.after_hash",simplepin(textPin(delta.full_after),delta.after));
  add("identifier.current_body",delta.full_after===cur&&simplepin(delta.after,a.subjects[2].source));
  let fwd=delta.full_before,rev=delta.full_after;
  for(const [i,e]of delta.operations.entries()){add("identifier.forward_unique."+i,fwd.split(e.before).length===2);fwd=fwd.replace(e.before,e.after);}
  for(const [i,e]of delta.reverse_operations.entries()){add("identifier.reverse_unique."+i,rev.split(e.before).length===2);rev=rev.replace(e.before,e.after);}
  add("identifier.whole_forward",fwd===delta.full_after);
  add("identifier.whole_reverse",rev===delta.full_before);
  add("identifier.audit_preservation",eq(auditsOf(delta.full_before),auditsOf(delta.full_after)));
  for(const d of a.subjects[2].declarations)add("identifier.header_preserved."+d.name,delta.full_before.includes(d.full_type));
  const statuses={};
  for(const n of a.current_boundary.nodes) {
    const pref="graph."+n.module; statuses[n.status]=(statuses[n.status]||0)+1;
    add(pref+".unique",a.current_boundary.nodes.filter(z=>z.module===n.module).length===1);
    if(n.status==="ACCEPTED1084_RESTORE_ONLY") {
      const r=R.get(n.module);
      add(pref+".accepted_source",!!r&&simplepin(n.source,r.source));
      add(pref+".accepted_imports",!!r&&eq(n.imports,r.imports));
      add(pref+".accepted_object",!!r&&n.accepted_object.bytes===r.object.bytes&&n.accepted_object.sha256===r.object.sha256&&(!n.accepted_object.git_blob||n.accepted_object.git_blob===r.object.git_blob));
      add(pref+".registry_authority",n.authority.git_blob===a.baseline.registry.git_blob);
    } else if(n.status==="SELECTED_NATIVE65_NO_OUTCOME_ASSERTED") {
      const s=S.get(n.module);
      add(pref+".selected_source",!!s&&simplepin(n.source,s.source));
      add(pref+".selected_imports",!!s&&eq(n.imports,s.imports));
      add(pref+".selected_index",!!s&&n.selection_index===s.index);
      add(pref+".selected_review",!!s&&eq(n.source_review_authority,s.source_review_authority));
      add(pref+".unconsumed",!C.has(n.source.git_blob));
      add(pref+".selection_authority",n.authority.git_blob===a.baseline.native65_selection.git_blob);
    } else {
      add(pref+".unconsumed",!C.has(n.source.git_blob));
      add(pref+".outside_selection",!S.has(n.module));
      add(pref+".not_accepted",!R.has(n.module));
      if(n.status==="SOURCE_ONLY_CLOSED_PEER_EXTERNAL_OUTSIDE_NATIVE65"){
        const p=x.externalPeers.find(p=>p.source.git_blob===n.source.git_blob&&p.module===n.module);
        add(pref+".exact_closed_peer",!!p&&p.status==="CLOSED_SOURCE_ONLY_NO_ACCEPTANCE"&&simplepin(p.source,n.source));
      }else add(pref+".own_source",a.subjects.some(s=>s.module===n.module&&simplepin(s.source,n.source)));

    }
  }
  add("graph.status_counts",eq(statuses,a.current_boundary.status_counts),statuses);
  const edges=a.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));
  const sig=e=>e.from+"|"+e.to+"|"+e.kind;
  add("graph.exact_edges",eq(edges.map(sig).sort(),a.current_boundary.edges.map(sig).sort()));
  add("graph.edge_unique",new Set(edges.map(sig)).size===edges.length);
  const project=edges.filter(e=>e.kind==="project"),sdk=edges.filter(e=>e.kind==="sdk");
  add("graph.nodes_count",N.size===599);
  add("graph.project_edges",project.length===1252);
  add("graph.sdk_edges",sdk.length===31);
  add("graph.sdk_names",eq([...new Set(sdk.map(e=>e.to))].sort(),["Lean","Std"]));
  const pos=new Map(a.current_boundary.topological_modules.map((m,i)=>[m,i]));
  add("graph.topological_domain",pos.size===N.size&&[...N.keys()].every(m=>pos.has(m)));
  for(const e of project) {
    add("edge."+e.from+"->"+e.to+".present",N.has(e.to));
    add("edge."+e.from+"->"+e.to+".ordered",pos.get(e.to)<pos.get(e.from));
  }
  const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const dep of N.get(m)?.imports||[])if(dep.startsWith("P196."))visit(dep);}
  a.subjects.forEach(s=>visit(s.module));
  add("graph.complete_exact_closure",reached.size===N.size&&[...N.keys()].every(m=>reached.has(m)));
  add("graph.no_reported_gaps",a.current_boundary.missing.length===0&&a.current_boundary.cycles.length===0);
  for(const [i,b] of a.direct_private_helper_bindings.entries()) {
    const pref="alias.private."+i;
    add(pref+".local_body",W.get(b.use_module)?.full_source.includes(b.local_declaration.full_declaration));
    add(pref+".binding_body",W.get(b.binding_module)?.full_source.includes(b.full_binding));
    add(pref+".target_body",W.get(b.target_module)?.full_source.includes(b.target_declaration.full_declaration));
    add(pref+".target_private",b.target_declaration.visibility==="private");
    add(pref+".private_target",b.full_binding.includes("`"+b.target_module)&&b.full_binding.includes("`"+b.target_qualified_name));
    for(const [tag,route] of [["binding_route",b.import_route],["target_route",b.target_import_route]]) {
      add(pref+"."+tag+".endpoints",route[0]===(tag==="binding_route"?b.use_module:b.binding_module)&&route.at(-1)===(tag==="binding_route"?b.binding_module:b.target_module));
      for(let j=1;j<route.length;j++)add(pref+"."+tag+"."+j,N.get(route[j-1])?.imports.includes(route[j]));
    }
  }
  for(const [i,b] of a.public_alias_bindings.entries()) {
    add("alias.public."+i+".local",W.get(b.local_declaration.module)?.full_source.includes(b.local_declaration.full_declaration));
    add("alias.public."+i+".target",W.get(b.target_declaration.module)?.full_source.includes(b.target_declaration.full_declaration)&&b.target_declaration.visibility==="public");
    for(let j=1;j<b.import_route.length;j++)add("alias.public."+i+".route."+j,N.get(b.import_route[j-1])?.imports.includes(b.import_route[j]));
  }
  add("caller.105_count",a.original_caller.ordered_witnesses.length===105);
  add("caller.no_extra_entrance",a.original_caller.new_public_width_or_carry_premises===false);
  for(const item of a.original_caller.same_prior_chain) {
    const d=[...a.own_declarations,...a.retained_defining_contracts].find(d=>d.qualified_name===item.name);
    add("caller.prior."+item.depth+".source",!!d&&d.source.git_blob===item.source);
    add("caller.prior."+item.depth+".target",!!d&&d.full_declaration.includes("prior : "+item.prior+".OriginalProfile"));
  }
  for(const overlay of a.current_source_overlays) {
    const n=N.get(overlay.module),s=S.get(overlay.module);
    add("overlay."+overlay.module+".current_source",!!n&&!!s&&simplepin(overlay.current_source,n.source)&&simplepin(overlay.current_source,s.source));
    add("overlay."+overlay.module+".current_imports",!!n&&eq(overlay.current_imports,n.imports));
    add("overlay."+overlay.module+".changed_identity",overlay.historical_source.git_blob!==overlay.current_source.git_blob);
    add("overlay."+overlay.module+".old_consumed",C.has(overlay.historical_source.git_blob));
  }
  add("overlay.boundary_same",eq(x.overlay.graph,a.current_boundary));
  const priorDecls=new Map([...x.parentApi.own_declarations,...x.parentApi.retained_defining_contracts,...x.composedApi.own_declarations,...x.composedApi.retained_defining_contracts].map(d=>[d.module+"|"+d.qualified_name+"|"+d.source_start_utf16,d]));
  for(const d of a.retained_defining_contracts){
    const key=d.module+"|"+d.qualified_name+"|"+d.source_start_utf16,old=priorDecls.get(key);
    if(old){
      add("retained.exact_prior_type."+key,old.full_type===d.full_type);
      add("retained.exact_prior_body."+key,old.full_declaration===d.full_declaration&&simplepin(old.source,d.source));
    }else{
      const allowed=["P196.W20ScalarT240.Terminal11SixFourthActual","P196.W20ScalarT240.Terminal11SixFourthAlgebra","P196.W20ScalarT240.Terminal17BackwardActual","P196.W20ScalarT240.Terminal17BackwardAlgebra"];
      const raw=d.full_declaration;
      const end=d.kind==="structure"?raw.indexOf(" where"):d.kind==="theorem"?raw.search(/:=\s*by\b/):raw.indexOf(":=");
      add("retained.additional_accepted_source."+key,allowed.includes(d.module)&&R.has(d.module)&&simplepin(R.get(d.module).source,d.source));
      add("retained.additional_complete_type."+key,end>=0&&raw.slice(0,end).trimEnd()===d.full_type);
    }
  }
  for(const d of a.own_declarations){
    const raw=d.full_declaration;
    let i=d.kind==="structure"?raw.indexOf(" where"):d.kind==="theorem"||d.kind==="instance"?raw.indexOf(":= by"):raw.indexOf(":=");
    add("own.outer_type."+d.module+"."+d.name,i>=0&&raw.slice(0,i).trimEnd()===d.full_type);
  }
  for(const n of x.parentApi.current_boundary.nodes){
    const cur=N.get(n.module);
    add("parent.current_source."+n.module,!!cur&&simplepin(cur.source,n.source));
    add("parent.current_imports."+n.module,!!cur&&eq(cur.imports,n.imports));
  }
  add("baseline.registry_count",x.registry.length===1084);
  add("baseline.ledger_count",x.ledger.count===773&&C.size===773);
  add("baseline.selection_count",x.selection.subjects.length===62);
  return {schema:"P196_FOUR_PAIRS_INDEPENDENT_STATIC_CHECKS_V1",scope:"Text/hash/declaration/import/status/inverse checks only. No source, finite classifier, provider or native execution.",count:checks.length,failed:checks.filter(c=>!c.ok),checks};
}

