function verifyTwelfthZeroData(input, H) {
  const checks=[];
  function need(name, pass) { checks.push({name,pass:!!pass}); }
  const files=input.files;
  const get=p=>{if(typeof files[p]!=="string")throw Error("Missing complete input "+p);return files[p];};
  const parse=p=>JSON.parse(get(p));
  const types=parse("PUBLIC_TYPES.json"), closure=parse("EXACT_SOURCE_CLOSURE.json");
  const ib=parse("INPUT_BINDINGS.json"), prior=JSON.parse(input.parent_input_bindings);
  const source=get(types.source.file), audit=get(types.audit.file);
  for (const [label,pin] of [["source",types.source],["audit",types.audit]]) {
    const body=get(pin.file),fp=H.fingerprint(body);
    need(label+"_bytes",fp.bytes===pin.bytes);
    need(label+"_sha256",fp.sha256===pin.sha256);
    need(label+"_git",fp.git_blob_sha1===pin.git_blob_sha1);
  }
  const name=types.endpoint.split(".").pop();
  need("single_public_endpoint",(source.match(/^theorem /gm)||[]).length===1);
  need("complete_source_type",source.includes("theorem "+name+types.complete_source_type+" := by"));
  need("complete_literal_audit",audit.includes("example"+types.complete_literal_audit_type+" := by"));
  need("full_telescope_exact",types.complete_source_type.startsWith(types.public_telescope));
  need("literal_telescope_exact",types.complete_literal_audit_type.startsWith(types.public_telescope));
  need("original_17_14_five",types.original_binders===17&&types.original_premises===14&&types.conclusion_implications===5&&types.new_premises===0);
  need("retained_prior_source",types.retained_source_type===parse("reference/twelfth_seven/PUBLIC_TYPES.json").complete_source_type);
  need("retained_prior_literal",types.retained_literal_type===parse("reference/twelfth_seven/PUBLIC_TYPES.json").complete_literal_audit_type);
  const branch="columnSum d L 9 = 18 →";
  need("old_conclusion_retained",types.complete_source_type.includes(types.retained_source_type.slice(types.retained_source_type.indexOf(branch)+branch.length).trim()));
  need("old_literal_retained",types.complete_literal_audit_type.includes(types.retained_literal_type.slice(types.retained_literal_type.indexOf(branch)+branch.length).trim()));
  need("new_conditional_in_source_and_audit",types.complete_source_type.endsWith(types.new_conditional)&&types.complete_literal_audit_type.endsWith(types.new_conditional));
  need("no_tuple_exclusion",types.tuple_exclusions.length===0);
  need("no_forbidden_proof",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(source));
  need("one_actual_witness_source",source.split("have hEarlier :=").length===2);
  need("one_canonical_A",source.includes("canonical_admissible (orbit 196 (t - 2)) a V ha"));
  need("one_canonical_P",source.includes("canonical_admissible (orbit 196 (t - 1)) p W hp"));
  need("frame_actual_terminal_bound",source.includes("hD := hFuture.2"));
  need("frame_actual_growth_A",source.includes("hAP := hAP"));
  need("frame_actual_growth_P",source.includes("hPU := hPU"));
  need("nonzero_cases_explicit",source.includes("twelfth_one_impossible")&&source.includes("twelfth_two_impossible"));
  need("same_width_induction_present",source.includes("private theorem incoming_nine_impossible"));
  need("actual_future_pair_present",source.includes("private theorem future_one_nine_impossible"));
  need("exact_pending_import",(source.match(/^import (.+)$/gm)||[]).join("\n")==="import P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenZeroTwelfthSeven");
  const comp=parse("SOURCE_COMPOSITION.json");
  for(const c of comp.copies){
    const current=source.slice(c.current_start_utf16,c.current_start_utf16+c.exact_declaration.length);
    const provider=get(c.provider_file).slice(c.provider_start_utf16,c.provider_start_utf16+c.exact_declaration.length);
    need("copy_current_"+c.name,current===c.exact_declaration);
    need("copy_provider_"+c.name,provider===c.exact_declaration);
    need("copy_sha_"+c.name,H.fingerprint(c.exact_declaration).sha256===c.sha256);
    need("copy_utf8_"+c.name,H.utf8(source.slice(0,c.current_start_utf16)).length===c.current_start_utf8);
    if(c.accepted_original_provider){
      const p=c.accepted_original_provider,b=get(p.file);
      need("accepted_original_"+c.name,H.fingerprint(b).sha256===p.sha256);
    }
  }
  const decl=parse("DECLARATION_BINDINGS.json");
  const starts=[...source.matchAll(/^(private )?(theorem|def|abbrev|structure) ([A-Za-z0-9_]+)/gm)];
  need("declaration_count",starts.length===decl.counts.declarations);
  need("unique_declarations",new Set(starts.map(x=>x[3])).size===starts.length);
  for(let i=0;i<starts.length;i++){
    const m=starts[i],d=decl.declarations[i];
    const end=i+1<starts.length?starts[i+1].index:source.indexOf("\nend ",m.index);
    const body=source.slice(m.index,end).trimEnd()+"\n";
    need("declaration_name_"+i,m[3]===d.name);
    need("declaration_body_"+i,H.fingerprint(body).sha256===d.sha256);
    need("declaration_header_"+i,body.startsWith(d.header));
    need("declaration_offset_"+i,m.index===d.start_utf16&&H.utf8(source.slice(0,m.index)).length===d.start_utf8);
  }
  for(const a of parse("API_BINDINGS.json").apis){
    const body=get(a.provider_source.file),text=a.header??a.exact_definition;
    need("api_provider_"+a.called_as,H.fingerprint(body).sha256===a.provider_source.sha256);
    need("api_text_"+a.called_as,body.slice(a.start_utf16,a.start_utf16+text.length)===text);
    need("api_utf8_"+a.called_as,H.utf8(body.slice(0,a.start_utf16)).length===a.start_utf8);
  }
  need("accepted_records_preserved",JSON.stringify(ib.accepted_records)===JSON.stringify(prior.accepted_records));
  need("provider_maps_preserved",JSON.stringify(ib.accepted_provider_maps)===JSON.stringify(prior.accepted_provider_maps));
  need("accepted_count_46",ib.accepted_records.length===46&&ib.accepted_inputs===46);
  const rows=new Map(input.source_rows.map(x=>[x.path,x]));
  for(const r of ib.accepted_records){
    const bind=closure.accepted_source_bindings[r.module],row=rows.get(bind.file);
    need("accepted_source_"+r.module,!!row&&row.sha256===r.source.sha256&&row.bytes===r.source.bytes&&row.git_blob_sha1===bind.git_blob_sha1);
    need("accepted_imports_"+r.module,JSON.stringify(closure.graph[r.module])===JSON.stringify(r.imports));
    if(files[bind.file]!==undefined)need("accepted_cached_body_"+r.module,H.fingerprint(files[bind.file]).git_blob_sha1===bind.git_blob_sha1);
  }
  const keys=Object.keys(closure.graph),edges=Object.entries(closure.graph).flatMap(([from,to])=>to.map(x=>({from,to:x,kind:x==="Std"?"standard":"project"})));
  need("49_nodes",keys.length===49&&closure.nodes===49);
  need("85_project_edges",edges.filter(x=>x.kind==="project").length===85&&closure.project_edges===85);
  need("5_standard_edges",edges.filter(x=>x.kind==="standard").length===5&&closure.standard_edges===5);
  need("exact_edges",JSON.stringify(edges)===JSON.stringify(closure.edges));
  for(const e of edges)need("closed_edge_"+e.from+"_"+e.to,e.to==="Std"||keys.includes(e.to));
  const seen=new Set(),active=new Set();let cycle=false;
  function walk(n){if(n==="Std")return;if(active.has(n)){cycle=true;return;}if(seen.has(n))return;active.add(n);for(const d of closure.graph[n])walk(d);active.delete(n);seen.add(n);}
  walk(types.module);need("entire_reachable_closure",!cycle&&seen.size===49);
  need("two_pending",closure.pending_source_bindings.length===2&&ib.pending_inputs===2);
  for(const p of closure.pending_source_bindings){
    need("pending_no_object_"+p.module,p.object===null&&p.native_receipt===null&&p.admission===null);
    need("pending_source_"+p.module,H.fingerprint(get(p.source.file)).sha256===p.source.sha256);
    need("pending_audit_"+p.module,H.fingerprint(get(p.audit.file)).sha256===p.audit.sha256);
    const imports=[...get(p.source.file).matchAll(/^import (.+)$/gm)].map(x=>x[1]);
    need("pending_imports_"+p.module,JSON.stringify(imports)===JSON.stringify(closure.graph[p.module]));
  }
  const zr=parse("reference/zero_tail/INDEPENDENT_SOURCE_REVIEW.json");
  need("genuine_zero_tail_candidate",zr.candidate.commit==="f4f12b94ce941472a744f712eb0c30eb6929dfd1");
  need("genuine_zero_tail_status",zr.schema===1&&zr.status==="PASS_UNCOMPILED");
  need("genuine_zero_tail_source",zr.source.sha256===H.fingerprint(get("reference/zero_tail/Source.lean.txt")).sha256);
  need("genuine_zero_tail_audit",zr.audit.sha256===H.fingerprint(get("reference/zero_tail/FullTypeAudit.lean.txt")).sha256);
  const zt=parse("reference/zero_tail/PUBLIC_TYPES.json");
  need("genuine_zero_tail_complete_type",zr.complete_source_type===zt.complete_source_type);
  need("genuine_zero_tail_literal_type",zr.complete_literal_audit_type===zt.complete_literal_audit_type);
  need("qfive_acceptance_hash",H.fingerprint(get("authority/QFIVESIX_ROOT_ACCEPTANCE.json")).sha256==="77c2d76cc3f08204700a4194a11da43d26aa7f0aa61ea7ceafbf4783e43e9fab");
  need("original45_spec",H.fingerprint(get("authority/ORIGINAL_INPUT_SPEC45.json")).sha256===prior.original45_spec.sha256);
  for(const r of input.early_rows)need("early_unchanged_"+r.path,H.fingerprint(get(r.path)).git_blob_sha1===r.git_blob_sha1);
  for(const [path,body]of Object.entries(input.bound_files)){
    const fp=H.fingerprint(get(path));
    need("whole_body_"+path,fp.bytes===body.bytes&&fp.sha256===body.sha256&&fp.git_blob_sha1===body.git_blob_sha1);
  }
  return {schema:1,status:checks.every(x=>x.pass)?"PASS_AUTHOR_DATA_ONLY":"FAIL_AUTHOR_DATA_ONLY",check_count:checks.length,failed:checks.filter(x=>!x.pass),checks,qualification:"String/JSON/hash/graph checks only. No Lean, source proof, model, controller or project helper was executed."};
}
