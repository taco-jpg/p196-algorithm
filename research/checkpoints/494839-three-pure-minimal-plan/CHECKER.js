function checkThreePure(x,H){
 const p=x.plan,checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok}),eq=H.equal,R=new Map(x.registry.map(r=>[r.module,r])),S=new Set(x.selection.subjects.map(s=>s.module)),C=new Set(x.ledger.consumed_source_ids),ds=[...x.api.own_declarations,...x.api.retained_defining_contracts];
 const providers=p.accepted_provider_restore_order,N=new Map([...providers,...p.subjects].map(r=>[r.module,r])),pos=new Map([...providers.map(r=>r.module),...p.subjects.map(r=>r.module)].map((m,i)=>[m,i]));
 ck("three_subjects",p.subjects.length===3);ck("six_providers",providers.length===6);ck("nine_module_closure",N.size===9);ck("forty_audits",p.subjects.reduce((n,s)=>n+s.audits.length,0)===40);ck("185751_source_bytes",p.subjects.reduce((n,s)=>n+s.source.bytes,0)===185751);
 ck("canonical1093_786",x.registry.length===1093&&x.ledger.count===786);
 for(const s of p.subjects){
  const q=s.module;ck(q+".hash",eq(H.textPin(s.full_source),s.source));ck(q+".unconsumed",!C.has(s.source.git_blob));ck(q+".not_accepted",!R.has(s.module));ck(q+".not_native67",!S.has(s.module));ck(q+".not_selected",s.selected===false);
  ck(q+".imports",eq([...s.full_source.matchAll(/^import\s+([^\n]+)$/gm)].map(m=>m[1].trim()),s.imports));
  ck(q+".same_boundary_only",eq(s.imports,["P196.W20ScalarT240.Terminal76BoundaryAlgebra"]));
  ck(q+".options",eq([...s.full_source.matchAll(/^set_option .+$/gm)].map(m=>m[0]),s.options));
  const names=[...s.full_source.matchAll(/^#print axioms\s+(.+)$/gm)].map(m=>m[1].trim());
  ck(q+".literal_audits",eq(names.map(n=>"#print axioms "+n),s.literal_ordered_audits));
  ck(q+".expected_names",eq(names.map(n=>n.includes(".")?n:s.namespace+"."+n),s.audits));
  for(const name of s.audits)ck(q+".public."+name,ds.some(d=>d.module===s.module&&d.qualified_name===name&&d.visibility==="public"));
  const peer=x.peers.find(r=>r.pin.git_blob===s.source_review_authority.independent_peer.git_blob);
  ck(q+".peer_closed",!!peer&&peer.data.status.startsWith("CLOSED"));
  ck(q+".peer_exact_source",!!peer&&JSON.stringify(peer.data).includes(s.source.git_blob));
 }
 for(const r of providers){
  const current=R.get(r.module);ck(r.module+".registry_row",!!current&&eq({module:r.module,source:r.source,imports:r.imports,object:r.object,destination:r.destination,provider:r.provider},current));
  ck(r.module+".restore_only",r.mode==="RESTORE_EXACT_ACCEPTED_OBJECT_ONLY"&&r.source_invocations===0);
  ck(r.module+".canonical_destination",r.destination===r.module.replaceAll(".","/")+".olean");
  for(const dep of r.imports)if(dep.startsWith("P196."))ck(r.module+".provider_order."+dep,N.has(dep)&&pos.get(dep)<pos.get(r.module));else ck(r.module+".sdk."+dep,dep==="Std");
 }
 const legacy=providers.filter(r=>r.provider.kind==="original_partial_archive_member"),mapped=new Map(x.mapping.members.map(r=>[r.module,r]));
 ck("legacy_five_of_exact62",legacy.length===5&&x.mapping.members.length===62);
 for(const r of legacy){const m=mapped.get(r.module),c=x.cache.files[r.provider.member];ck(r.module+".map_source",eq(m?.source,r.source));ck(r.module+".map_object",eq(m?.object,r.object));ck(r.module+".map_provider",eq(m?.current_provider,r.provider));ck(r.module+".map_destination",m?.current_destination===r.destination);ck(r.module+".member_exact",m?.checkout_archive_member===r.provider.member);ck(r.module+".cache_exact",eq(c,m?.checkout_member));ck(r.module+".member_regular",c?.archive_type==="regular"&&c.bytes===r.object.bytes&&c.sha256===r.object.sha256);}

 const zip=p.transport.legacy_checkout_archive;ck("legacy26parts",zip.parts.length===26&&zip.parts.every((r,i)=>r.index===i));ck("legacy_part_bytes",zip.parts.reduce((n,r)=>n+r.bytes,0)===zip.zip.bytes);ck("legacy_equality_pin",eq(H.textPin(x.mappingRaw),zip.equality_map));ck("legacy_cache_pin",eq(H.textPin(x.cacheRaw),zip.cache_manifest));ck("legacy_subset_adapter_explicit",p.transport.reduced_legacy_compatibility.status==="NEW_EXACT_SUBSET_ADAPTER_REQUIRED_FOR_SIX_PROVIDER_PLAN");
 const b=providers.find(r=>r.provider.kind==="retained_gzip_carriers"),meta=x.boundary;
 ck("one_boundary_gzip",providers.filter(r=>r.provider.kind==="retained_gzip_carriers").length===1);
 ck("boundary_meta_pin",H.textPin(x.boundaryRaw).git_blob===b.provider.metadata_git_blob);
 ck("boundary_source",eq(meta.source,b.source));ck("boundary_raw_object",eq(meta.raw_object,b.object));ck("boundary_parts",eq(meta.parts,b.provider.parts));ck("boundary_compressed",eq(meta.compressed,b.provider.compressed));ck("boundary_receipt",eq(meta.original_receipt,b.provider.receipt));ck("boundary_two_parts",meta.parts.length===2&&meta.parts[0].offset===0&&meta.parts[1].offset===meta.parts[0].part.bytes);ck("boundary_part_total",meta.parts.reduce((n,r)=>n+r.part.bytes,0)===meta.compressed.bytes);
 const allEdges=[...N.values()].flatMap(n=>n.imports.filter(m=>m.startsWith("P196.")).map(to=>({from:n.module,to,kind:"project"})));
 ck("all_edges_exact",eq(allEdges.map(e=>e.from+"|"+e.to).sort(),p.project_edges.map(e=>e.from+"|"+e.to).sort()));
 ck("no_missing_project_import",allEdges.every(e=>N.has(e.to)));
 for(const s of p.subjects)ck("subject_after_import."+s.module,s.imports.every(m=>pos.get(m)<pos.get(s.module)));
 const reach=new Set();function visit(m){if(reach.has(m))return;reach.add(m);for(const d of N.get(m).imports)if(d.startsWith("P196."))visit(d);}p.subjects.forEach(s=>visit(s.module));
 ck("exact_minimal_closure",reach.size===9&&[...N.keys()].every(m=>reach.has(m)));
 ck("zero67_outcomes",p.counts.native67_outcomes_required===0&&p.native67.outcome_dependency===false);
 ck("zero_other_pending",p.counts.other_source_only_parents_required===0);
 ck("no_authorization",p.authorization.subjects_selected===false&&p.authorization.activation_authorized===false&&p.authorization.controller_mutation===false);
 ck("limits1200_6GiB_1",p.limits_to_preserve.timeout_seconds===1200&&p.limits_to_preserve.address_space_bytes===6442450944&&p.limits_to_preserve.jobs===1);
 return{schema:"P196_THREE_PURE_MINIMAL_PLAN_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(q=>!q.ok),checks,qualification:"Static source/hash/dependency/admission/carrier-metadata comparisons only. No provider object or archive was fetched, decoded, checked by a kernel, or executed; no source/controller/guard invocation."};
}

function checkContracts(x,H){const checks=[];for(const c of x.control.contracts)checks.push({name:"retained_control."+c.name,ok:x.controller.slice(c.source_start_utf16,c.source_start_utf16+c.full_body.length)===c.full_body});for(const s of x.public.whole_sources)checks.push({name:"accepted_source."+s.module,ok:H.equal(H.textPin(s.full_source),s.source)});for(const d of x.public.public_types){const s=x.public.whole_sources.find(s=>s.module===d.module);checks.push({name:"public_type."+d.name,ok:!!s&&s.full_source.slice(d.source_start_utf16).startsWith(d.full_type)});}return checks;}
