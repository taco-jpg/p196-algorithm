function checkSeventhRefined(x, textPin) {
  const checks=[], ck=(name,ok,detail)=>checks.push({name,ok:!!ok,...(!ok?{detail}: {})});
  const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const pin=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const pe=(a,b)=>!!a&&!!b&&eq(pin(a),pin(b));
  const imports=raw=>Array.from(raw.matchAll(/^import\s+([^\n]+)$/gm)).flatMap(m=>m[1].trim().split(/\s+/));
  const options=raw=>Array.from(raw.matchAll(/^set_option .+$/gm),m=>m[0]);
  const audits=raw=>Array.from(raw.matchAll(/^#print axioms\s+(.+)$/gm),m=>m[1].trim());
  const a=x.api,p=x.parentApi,pa=x.pureApi;
  const W=new Map(a.whole_sources.map(s=>[s.module,s])),N=new Map(a.current_boundary.nodes.map(n=>[n.module,n]));
  const PW=new Map(p.whole_sources.map(s=>[s.module,s])),PN=new Map(p.current_boundary.nodes.map(n=>[n.module,n]));
  const R=new Map(x.registry.map(r=>[r.module,r])),S=new Map(x.selection.subjects.map(s=>[s.module,s]));
  const C=new Set(x.ledger.consumed_source_ids);
  const key=d=>d.module+"|"+d.qualified_name+"|"+d.source_start_utf16;
  const priorD=new Map([...p.own_declarations,...p.retained_defining_contracts].map(d=>[key(d),d]));
  const pureD=new Map(pa.own_declarations.map(d=>[key(d),d]));
  const allD=new Map([...a.own_declarations,...a.retained_defining_contracts].map(d=>[key(d),d]));
  ck("api.two_subjects",a.subjects.length===2);
  ck("api.own60_retained1421_direct16",a.own_declarations.length===60&&a.retained_defining_contracts.length===1421&&a.direct_defining_contracts.length===16);
  ck("api.whole101_unique",W.size===101&&a.whole_sources.length===101);
  ck("api.alias_counts",a.direct_private_helper_bindings.length===1&&a.public_alias_bindings.length===0);
  for(const w of a.whole_sources){
    const q="whole."+w.module;
    ck(q+".hash",pe(textPin(w.full_source),w.source));
    ck(q+".imports",eq(imports(w.full_source),w.imports));
    ck(q+".graph_pin",pe(N.get(w.module)?.source,w.source));
    ck(q+".graph_imports",eq(N.get(w.module)?.imports,w.imports));
    const old=PW.get(w.module);
    ck(q+".unchanged_parent_or_new",old?old.full_source===w.full_source&&pe(old.source,w.source):a.subjects.some(s=>s.module===w.module&&s.full_source===w.full_source));
  }
  for(const [set,ds] of [["own",a.own_declarations],["retained",a.retained_defining_contracts],["direct",a.direct_defining_contracts]]){
    for(const [i,d]of ds.entries()){
      const q=set+"."+i+"."+d.qualified_name,w=W.get(d.module);
      ck(q+".source",pe(w?.source,d.source));
      ck(q+".exact_span",!!w&&w.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
      ck(q+".identity",pe(textPin(d.full_declaration),d.declaration_identity));
      ck(q+".type_prefix",typeof d.full_type==="string"&&d.full_type.length>0&&d.full_declaration.startsWith(d.full_type));
      ck(q+".type_boundary",/^(?::=|where\b|\||$|deriving\b)/.test(d.full_declaration.slice(d.full_type.length).trimStart()));
      if(set==="retained"){
        const old=priorD.get(key(d));
        ck(q+".prior_type",!!old&&old.full_type===d.full_type);
        ck(q+".prior_body",!!old&&old.full_declaration===d.full_declaration&&pe(old.source,d.source));
      }
      if(set==="direct"){
        const exact=allD.get(key(d));
        ck(q+".complete_catalogue_binding",!!exact&&eq(exact,d));
      }
      if(set==="own"){
        if(d.module.endsWith("Algebra")){
          const old=pureD.get(key(d));
          ck(q+".author_pure_type",!!old&&old.full_type===d.full_type);
          ck(q+".author_pure_body",!!old&&old.full_declaration===d.full_declaration&&pe(old.source,d.source));
        }else{
          const sep=d.kind==="structure"?d.full_declaration.indexOf(" where"):(d.kind==="theorem"||d.kind==="instance")?d.full_declaration.indexOf(":= by"):d.full_declaration.indexOf(":=");
          ck(q+".independent_outer_type",sep>=0&&d.full_declaration.slice(0,sep).trimEnd()===d.full_type);
        }
      }
    }
  }
  for(const s of a.subjects){
    const q="subject."+s.module;
    ck(q+".full_source",s.full_source===W.get(s.module)?.full_source&&pe(textPin(s.full_source),s.source));
    ck(q+".imports",eq(imports(s.full_source),s.imports));
    ck(q+".options",eq(options(s.full_source),s.options));
    const names=audits(s.full_source),expected=names.map(n=>n.includes(".")?n:s.namespace+"."+n);
    ck(q+".literal_ordered_audits",eq(names.map(n=>"#print axioms "+n),s.ordered_audits));
    ck(q+".audit_objects",eq(s.audits.map(d=>d.command),s.ordered_audits));
    ck(q+".expected_names",eq(expected,s.expected_printed_names)&&eq(expected,s.audits.map(d=>d.expected_output_name)));
    ck(q+".public_audits",expected.every(n=>a.own_declarations.some(d=>d.module===s.module&&d.qualified_name===n&&d.visibility==="public")));
    ck(q+".subject_declarations",eq(s.declarations,a.own_declarations.filter(d=>d.module===s.module).map(d=>d.name)));
    ck(q+".no_current_entry",!C.has(s.source.git_blob)&&!S.has(s.module)&&!R.has(s.module));
    ck(q+".no_proof_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.full_source.replace(/^#print axioms.*$/gm,"").replace(/\/-[\s\S]*?-\//g,"")));
  }
  const raw=a.subjects[1].full_source,actualDecls=a.own_declarations.filter(d=>d.module===a.subjects[1].module);
  const heads=[...raw.matchAll(/^(?:private\s+)?(theorem|def|abbrev|structure)\s+([A-Za-z0-9_']+)/gm)];
  ck("actual14_named_headers",heads.length===14&&eq(heads.map(h=>h[2]),actualDecls.map(d=>d.name)));
  for(const [i,d]of actualDecls.entries())ck("actual.header_offset."+d.name,heads[i].index===d.source_start_utf16);
  ck("subjects.total_bytes",a.subjects.reduce((n,s)=>n+s.source.bytes,0)===56778);
  ck("subjects.audit_count",a.subjects.reduce((n,s)=>n+s.audits.length,0)===19);
  const iv=x.inverse,op=iv.development.operation,ro=iv.development.reverse_operation;
  ck("inverse.addition_absent",iv.addition.before===null);
  ck("inverse.addition_full",iv.addition.full_after===raw&&pe(iv.addition.after,textPin(raw))&&pe(iv.current,textPin(raw)));
  ck("inverse.partial_full",iv.development.full_before===x.partial.raw&&pe(iv.saved_partial,x.partial.pin)&&pe(textPin(iv.development.full_before),iv.development.before));
  ck("inverse.forward_slice",iv.development.full_before.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);
  ck("inverse.forward_complete",iv.development.full_before.slice(0,op.offset_utf16)+op.after+iv.development.full_before.slice(op.offset_utf16+op.before.length)===raw);
  ck("inverse.reverse_operation",ro.offset_utf16===op.offset_utf16&&ro.before===op.after&&ro.after===op.before);
  ck("inverse.reverse_slice",raw.slice(ro.offset_utf16,ro.offset_utf16+ro.before.length)===ro.before);
  ck("inverse.reverse_complete",raw.slice(0,ro.offset_utf16)+ro.after+raw.slice(ro.offset_utf16+ro.before.length)===iv.development.full_before);
  ck("inverse.no_existing_changes",iv.existing_sources_modified===0&&Object.values(iv.execution).every(v=>v===false));
  ck("inverse.parents_unchanged",pe(iv.unchanged_pure,a.subjects[0].source)&&eq(iv.unchanged_parent,p.subjects.map(s=>({module:s.module,source:s.source}))));
  const qual=iv.unpublished_draft_qualification;
  ck("draft.current_identity",pe(qual.after_identity,textPin(raw)));
  ck("draft.qualified_type_once",raw.split(qual.new_text).length===2);
  ck("draft.reverse_exact_identity",pe(textPin(raw.replace(qual.new_text,qual.old_text)),qual.before_identity));
  ck("pure_inverse.complete",x.pureInverse.before===null&&x.pureInverse.after===a.subjects[0].full_source&&pe(x.pureInverse.source,textPin(x.pureInverse.after)));
  ck("pure_inverse.no_existing_changes",x.pureInverse.changed_existing_sources===0);
  const counts={};
  for(const n of a.current_boundary.nodes){
    const q="graph."+n.module;counts[n.status]=(counts[n.status]||0)+1;
    ck(q+".unique",a.current_boundary.nodes.filter(r=>r.module===n.module).length===1);
    const priorNode=PN.get(n.module);
    ck(q+".prior_or_own_source",priorNode?pe(priorNode.source,n.source):a.subjects.some(s=>s.module===n.module&&pe(s.source,n.source)));
    ck(q+".prior_or_own_imports",priorNode?eq(priorNode.imports,n.imports):a.subjects.some(s=>s.module===n.module&&eq(s.imports,n.imports)));
    if(priorNode&&!p.subjects.some(s=>s.module===n.module))ck(q+".historical_status_retained",priorNode.status===n.status);
    const old=PN.get(n.module);
    if(old){ck(q+".parent_source_preserved",pe(old.source,n.source));ck(q+".parent_imports_preserved",eq(old.imports,n.imports));}
  }
  ck("graph.counts_literal",eq(counts,a.current_boundary.status_counts));
  const es=a.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));
  const sig=e=>e.from+"|"+e.to+"|"+e.kind;
  ck("graph.exact_edges",eq(es.map(sig).sort(),a.current_boundary.edges.map(sig).sort()));
  ck("graph.unique_edges",new Set(es.map(sig)).size===es.length);
  ck("graph.node_count",N.size===603);
  ck("graph.project_sdk_counts",es.filter(e=>e.kind==="project").length===1261&&es.filter(e=>e.kind==="sdk").length===31);
  ck("graph.sdk_only_Lean_Std",eq([...new Set(es.filter(e=>e.kind==="sdk").map(e=>e.to))].sort(),["Lean","Std"]));
  const pos=new Map(a.current_boundary.topological_modules.map((m,i)=>[m,i]));
  ck("graph.topological_domain",pos.size===N.size&&[...N.keys()].every(m=>pos.has(m)));
  for(const e of es.filter(e=>e.kind==="project")){ck("edge.present."+e.from+"->"+e.to,N.has(e.to));ck("edge.order."+e.from+"->"+e.to,pos.get(e.to)<pos.get(e.from));}
  const reach=new Set();function visit(m){if(reach.has(m))return;reach.add(m);for(const k of N.get(m)?.imports||[])if(k.startsWith("P196."))visit(k);}
  a.subjects.forEach(s=>visit(s.module));
  ck("graph.exact_transitive_closure",reach.size===N.size&&[...N.keys()].every(m=>reach.has(m)));
  ck("graph.no_gaps",a.current_boundary.missing.length===0&&a.current_boundary.cycles.length===0&&a.current_boundary.unreachable.length===0);
  for(const b of a.direct_private_helper_bindings){
    const q="private_alias."+b.alias;
    ck(q+".local",W.get(b.use_module)?.full_source.includes(b.local_declaration.full_declaration)&&pe(W.get(b.use_module)?.source,b.use_source));
    ck(q+".binding",W.get(b.binding_module)?.full_source.includes(b.full_binding)&&pe(W.get(b.binding_module)?.source,b.binding_source));
    ck(q+".target",W.get(b.target_module)?.full_source.includes(b.target_declaration.full_declaration)&&pe(W.get(b.target_module)?.source,b.target_source));
    ck(q+".private_name_exact",b.target_declaration.visibility==="private"&&b.full_binding.includes("`"+b.target_module)&&b.full_binding.includes("`"+b.target_qualified_name));
    for(const [tag,route,end]of [["binding",b.import_route,b.binding_module],["target",b.target_import_route,b.target_module]]){
      ck(q+"."+tag+".endpoints",route[0]===b.use_module&&route.at(-1)===end);
      for(let j=1;j<route.length;j++)ck(q+"."+tag+".edge"+j,N.get(route[j-1])?.imports.includes(route[j]));
    }
  }
  for(const b of a.public_alias_bindings){
    ck("public_alias."+b.alias+".local",W.get(b.local_declaration.module)?.full_source.includes(b.local_declaration.full_declaration));
    ck("public_alias."+b.alias+".target",W.get(b.target_declaration.module)?.full_source.includes(b.target_declaration.full_declaration)&&b.target_declaration.visibility==="public");
    for(let j=1;j<b.import_route.length;j++)ck("public_alias."+b.alias+".edge"+j,N.get(b.import_route[j-1])?.imports.includes(b.import_route[j]));
  }
  ck("caller.105ordered",a.original_caller.retained_witness_count===105&&a.original_caller.ordered_witnesses.length===105&&eq(a.original_caller.ordered_witnesses,p.original_caller.ordered_witnesses));
  ck("caller.original_hypotheses",eq(a.original_caller.unchanged_hypotheses,p.original_caller.unchanged_hypotheses));
  ck("caller.no_extra_width_or_carry",Array.isArray(a.original_caller.new_public_width_or_carry_premises)&&a.original_caller.new_public_width_or_carry_premises.length===0);
  ck("caller.no_new_coordinate",a.original_caller.new_conditional_coordinate_witnesses.length===0);
  ck("caller.no_new_cut",a.original_caller.new_conditional_cut_witnesses.length===0);
  ck("caller.retained16_sixth_cuts",eq(a.original_caller.retained_sixth_cut_witnesses,p.original_caller.new_conditional_cut_witnesses));
  ck("caller.retained38cuts",eq(a.original_caller.retained_all_conditional_cuts,[...a.original_caller.retained_fourpairs_cut_witnesses,...a.original_caller.retained_sixth_cut_witnesses]));
  ck("caller.same22_oldcuts",eq(a.original_caller.retained_fourpairs_cut_witnesses,["A","B","C","D","E","F","G","J","K","L","M","N","O","P","R","S","a","b","c","d","e","f"]));
  for(const item of a.original_caller.same_prior_chain){
    const d=[...a.own_declarations,...a.retained_defining_contracts].find(d=>d.qualified_name===item.name);
    ck("caller.chain."+item.depth+".source",!!d&&d.source.git_blob===item.source);
    ck("caller.chain."+item.depth+".prior",!!d&&d.full_declaration.includes("prior : "+item.prior+".OriginalProfile"));
  }
  ck("historical_overlay.unchanged",eq(a.retained_current_source_overlays,p.retained_current_source_overlays));
  ck("baseline.historical_literal",eq(a.baseline,p.baseline));
  ck("retained.domain_exact",priorD.size===a.retained_defining_contracts.length&&a.retained_defining_contracts.every(d=>priorD.has(key(d))));
  const m=x.map,ind=x.index;
  ck("index.api",pe(ind.complete_api,x.apiPin));
  ck("index.inverse",pe(ind.actual_inverse,x.inversePin));
  ck("map.index",pe(m.index,x.indexPin));
  ck("map.handoff",pe(m.handoff,x.handoffPin));
  ck("map29_entries",m.files.length===29&&m.entries.length===29&&m.entry_count===29);
  const seen=new Set();for(const e of m.entries){ck("map.path_unique."+e.path,!seen.has(e.path));seen.add(e.path);ck("map.blob_mode."+e.path,e.mode==="100644"&&e.type==="blob");}
  for(const file of m.files)ck("map.file."+file.name,m.entries.some(e=>e.path===m.root+"/"+file.name&&e.sha===file.git_blob));
  for(const file of ind.files)ck("index.file."+file.name,m.files.some(f=>f.name===file.name&&pe(f,file)));
  ck("map.no_activation",m.activation_paths.length===0&&Object.values(m.execution).every(v=>v===false));
  return {schema:"P196_SEVENTH_REFINED_INDEPENDENT_STATIC_CHECKS_V1",scope:"Exact source, declaration, import, historical status, inverse, alias, caller and custody comparisons. No Lean/provider/classifier/certificate/native execution.",count:checks.length,failed:checks.filter(c=>!c.ok),checks};
}

