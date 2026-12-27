function verifyThreeNineSeventeenthPacket(files, H) {
  const checks = [];
  const check = (name, ok, evidence = null) => checks.push({name, pass: ok === true, evidence});
  const parse = p => JSON.parse(files[p]);
  const same = (a,b) => H.canon(a) === H.canon(b);
  const fp = p => H.fingerprint(files[p]);
  const identity = (name, actual, expected) => {
    for (const k of ['bytes','sha256','git_blob_sha1','mode'])
      if (expected[k] !== undefined) check(name + ':' + k, actual[k] === expected[k]);
  };
  const recipe = parse('AUTHOR_DATA_INPUT_RECIPE.json');
  check('recipe_explicit_data_only', recipe.execution === 'PURE_DATA_ONLY');
  check('recipe_unique_paths', new Set(recipe.rows.map(r=>r.file)).size === recipe.rows.length);
  for (const row of recipe.rows) {
    check('whole_body_present:' + row.file, typeof files[row.file] === 'string');
    identity('whole_body_identity:' + row.file, fp(row.file), row);
  }
  const t = parse('PUBLIC_TYPES.json'), scope = parse('SOURCE_SCOPE.json');
  const source = files[t.source.file], audit = files[t.audit.file];
  const endpoint = t.endpoint.split('.').at(-1);
  const priorTypes = parse('reference/Prior_PUBLIC_TYPES.json');
  const priorSource = files['reference/Prior_OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.lean.txt'];
  const priorAudit = files['reference/Prior_FullTypeAudit.lean.txt'];
  const priorEndpoint = priorTypes.endpoint.split('.').at(-1);
  const sourceType = source.split('theorem ' + endpoint)[1].split(' := by\n')[0];
  const auditType = audit.split('example')[1].split(' := by\n')[0];
  identity('current_source', fp(t.source.file), t.source);
  identity('current_audit', fp(t.audit.file), t.audit);
  check('exact_source_type', sourceType === t.complete_source_type);
  check('exact_literal_audit_type', auditType === t.complete_literal_audit_type);
  check('prior_actual_source_type', priorSource.split('theorem '+priorEndpoint)[1].split(' := by\n')[0] === priorTypes.complete_source_type);
  check('prior_actual_audit_type', priorAudit.split('example')[1].split(' := by\n')[0] === priorTypes.complete_literal_audit_type);
  const arrow = 'columnSum d L 9 = 17 →\n';
  function extend(s) { const [a,b] = s.split(arrow); return a+arrow+'    (\n'+b+'\n    ) ∧\n'+t.new_appendix; }
  check('whole_prior_source_conclusion_preserved', sourceType === extend(priorTypes.complete_source_type));
  check('whole_prior_literal_conclusion_preserved', auditType === extend(priorTypes.complete_literal_audit_type));
  const telescope = priorTypes.complete_source_type.split(' :\n')[0];
  check('identical_original_public_telescope', sourceType.split(' :\n')[0] === telescope);
  check('identical_literal_public_telescope', auditType.split(' :\n')[0] === telescope);
  const binderNames = [...telescope.matchAll(/\(([A-Za-z][A-Za-z0-9]*)\s*:/g)].map(m=>m[1]);
  check('original_17_names', same(binderNames,['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']));
  check('original_17_14_five_metadata', t.original_binders===17 && t.original_premises===14 && t.conclusion_implications===5);
  check('five_old_arrows_unchanged', sourceType.split(arrow)[0] === priorTypes.complete_source_type.split(arrow)[0]);
  check('source_single_import', same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[priorTypes.module]));
  check('audit_single_import', same([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[t.module]));
  check('audit_applies_full_endpoint', audit.includes('  exact '+t.endpoint+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree'));
  check('audit_no_duplicate_binder_intro', !audit.includes('intro t ht d L'));
  for (const token of ['sorry','admit','native_decide','axiom','unsafe','by_contra'])
    check('no_proof_escape:'+token,!new RegExp('\\b'+token+'\\b').test(source));
  for (const line of ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 1024','set_option maxHeartbeats 8000000'])
    check('exact_option:'+line,source.includes(line) && audit.includes(line));
  check('no_warning_suppression', !/set_option\s+linter/.test(source));
  check('source_axiom_stdout_contract',source.includes('#print axioms '+endpoint));
  check('audit_axiom_stdout_contract',audit.includes('#print axioms '+t.endpoint));
  check('one_public_endpoint',[...source.matchAll(/^theorem /gm)].length===1);
  check('target_source_only',scope.status==='SOURCE_ONLY_UNCOMPILED' && scope.genuine_current_source_review===null);
  for (const k of ['model_executions','native_executions','original_acquisitions','ref_mutations']) check('zero_execution:'+k,scope[k]===0);
  const clauseStrings = [
    'columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →',
    '20 ≤ L','Q (columnSum d L) L 14 = 18','Q (columnSum d L) L 15 = 0',
    'columnSum d L 16 = 18','T (columnSum d L) L 16 = 17','R (columnSum d L) L 16 = 14','Q (columnSum d L) L 16 = 9',
    'columnSum d L 17 = 10','T (columnSum d L) L 17 = 1','R (columnSum d L) L 17 = 3',
    'Q (columnSum d L) L 17 = 7 ∨ Q (columnSum d L) L 17 = 8',
    'Q (columnSum d L) L 17 = 7 + carry (R (columnSum d L) L) (L - 18)'];
  for (let i=0;i<clauseStrings.length;i++) check('new_literal_clause:'+i,t.new_appendix.includes(clauseStrings[i]));
  function declarations(s) {
    const hits=[...s.matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)];
    return Object.fromEntries(hits.map((m,i)=>{
      let text=s.slice(m.index,i+1<hits.length?hits[i+1].index:s.length).trimEnd()+'\n';
      if(text.includes('\n#print axioms'))text=text.split('\n#print axioms')[0].trimEnd()+'\n';
      return [m[1],text];
    }));
  }
  const decls=declarations(source),priorDecls=declarations(priorSource),composition=parse('SOURCE_COMPOSITION.json');
  check('total_theorem_header_count',Object.keys(decls).length===composition.total_theorem_headers && composition.total_theorem_headers===36);
  check('exact_copy_count',composition.exact_copies.length===20);
  for(const c of composition.exact_copies){
    const before=declarations(files[c.provider_file])[c.name];
    check('exact_copied_declaration:'+c.name,decls[c.name]===before);
    identity('exact_copy_pin:'+c.name,H.fingerprint(before),c.declaration);
  }
  const adapt=composition.adapted_declaration;
  let forward=priorDecls[adapt.name],inverse=decls[adapt.name];
  identity('adapted_before',H.fingerprint(forward),adapt.before);
  identity('adapted_after',H.fingerprint(inverse),adapt.after);
  check('two_span_witness_extension',adapt.groups.length===2);
  for(let i=0;i<adapt.groups.length;i++){
    const g=adapt.groups[i];check('unique_forward_span:'+i,forward.split(g.before).length===2);
    forward=forward.replace(g.before,g.after);
  }
  for(const [i,g] of [...adapt.groups].reverse().entries()){
    check('unique_inverse_span:'+i,inverse.split(g.after).length===2);inverse=inverse.replace(g.after,g.before);
  }
  check('full_two_span_forward',forward===decls[adapt.name]);
  check('full_two_span_inverse',inverse===priorDecls[adapt.name]);
  check('same_P1_extraction',decls.actual_incoming_three_seed.includes('hPU, hP0, hP1, hSeed'));
  const structureChecks={
    internal_W19:'have hW19 : 19 ≤ W',
    same_P16:'have hP16 : P 16 = 8',
    same_P17_cases:'have hP17 : P 17 = 1 ∨ P 17 = 10',
    incoming_U18_bound:'U 17 = 9 → U 18 ≤ 11',
    reflected_index:'N - 1 - i = N - (i + 1)',
    genuine_future_transport:'actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal',
    terminal_bound:'have hd17 : nextColumns C (L + 1) 17 ≤ 9 := hsmall 17',
    low_width_no_extra_premise:'have hL20 : 20 ≤ L := by omega',
    U17_nine_contradiction:'have ht18bound : T (columnSum d L) L 18 ≤ 4 := by omega'
  };
  for(const [k,s] of Object.entries(structureChecks))check('proof_structure:'+k,source.includes(s));
  for(const file of ['IncomingPrefix.lean.part','ActualFuture.lean.part','RowAndScalar.lean.part','FutureLemmas.lean.part','IncomingContinuation.lean.part','NewPublicProof.lean.part'])
    check('complete_author_part:'+file,source.includes(files['author_build/'+file]));
  const apis=parse('API_BINDINGS.json');check('ten_actual_API_headers',apis.headers.length===10);
  for(const a of apis.headers){
    const provider=files[a.provider_file];const index=provider.indexOf(a.header);
    check('API_exact_header:'+a.name,index>=0 && provider.split(a.header).length===2);
    check('API_actual_name:'+a.name,new RegExp('^theorem '+a.name+'\\b').test(a.header));
    check('API_UTF8_offset:'+a.name,H.fingerprint(provider.slice(0,index)).bytes===a.provider_utf8_start);
    identity('API_provider:'+a.name,H.fingerprint(provider),a.provider_identity);
    identity('API_header_pin:'+a.name,H.fingerprint(a.header),a.header_identity);
  }
  const graph=parse('EXACT_SOURCE_CLOSURE.json'),oldGraph=parse('reference/Prior_EXACT_SOURCE_CLOSURE.json');
  check('54_accepted_3_pending_1_new',graph.accepted_inputs===54 && graph.pending_dependencies===3 && graph.new_modules===1 && graph.endpoints===1);
  check('58_95_5_metadata',graph.total_nodes===58 && graph.project_edges===95 && graph.standard_edges===5);
  check('prior_graph_exact',same(graph.graph.slice(0,-1),oldGraph.graph));
  check('single_new_import_edge',same(graph.graph.at(-1),[t.module,[priorTypes.module]]));
  check('accepted_graph_exact',same(graph.accepted_graph,oldGraph.accepted_graph));
  check('all_54_accepted_records_exact',same(graph.accepted_records,oldGraph.accepted_records));
  const byModule=new Map(graph.graph),seen=new Set();
  check('unique_graph_nodes',byModule.size===58);
  let pe=0,se=0;
  for(const [m,imports] of graph.graph){
    check('graph_unique_imports:'+m,new Set(imports).size===imports.length);
    for(const d of imports){
      if(d.startsWith('P196.')){pe++;check('resolved_project_edge:'+m+'->'+d,byModule.has(d));}
      else{se++;check('standard_edge:'+m+'->'+d,d==='Std'||d.startsWith('Std.'));}
    }
  }
  check('computed_edge_totals',pe===95&&se===5);
  for(const m of graph.topological_order){
    check('topological_node:'+m,byModule.has(m)&&!seen.has(m));
    for(const d of byModule.get(m)||[])if(d.startsWith('P196.'))check('dependency_before_consumer:'+m+'->'+d,seen.has(d));
    seen.add(m);
  }
  check('complete_topological_order',seen.size===58);
  const reached=new Set();function walk(m){if(reached.has(m))return;reached.add(m);for(const d of byModule.get(m)||[])if(d.startsWith('P196.'))walk(d);}walk(t.module);
  check('complete_transitive_cone',reached.size===58);
  for(let i=0;i<graph.accepted_records.length;i++){
    const r=graph.accepted_records[i],old=oldGraph.accepted_records[i];
    check('original_provider_record:'+r.module,same(r,old));
    check('accepted_graph_imports:'+r.module,same(byModule.get(r.module),r.imports));
    check('accepted_source_digest:'+r.module,/^[0-9a-f]{64}$/.test(r.source.sha256));
    check('accepted_object_digest:'+r.module,/^[0-9a-f]{64}$/.test(r.object.sha256));
  }
  const inputs=parse('INPUT_BINDINGS.json');
  check('input_records_exact',same(inputs.accepted_records,oldGraph.accepted_records));
  for(const file of inputs.accepted_source_bodies_read_in_this_preparation){
    const p=fp(file);const matches=graph.accepted_records.filter(r=>r.source.sha256===p.sha256&&r.source.bytes===p.bytes);
    check('accepted_complete_source:'+file,matches.length===1);
  }
  for(const p of graph.pending_targets){
    identity('pending_source:'+p.module,fp(p.source_file),p.source);
    identity('pending_audit:'+p.module,fp(p.audit_file),p.audit);
    check('pending_module_present:'+p.module,byModule.has(p.module));
  }
  const rev=parse('authority/PriorThreeFifteenth_INDEPENDENT_SOURCE_REVIEW.json');
  check('genuine_prior_review_status',rev.schema===1&&rev.status==='PASS_UNCOMPILED');
  check('genuine_prior_candidate',rev.candidate.commit==='a42a05cb5db71675306a6ff5761b034103b013a8');
  check('genuine_prior_source',rev.source.sha256===priorTypes.source.sha256);
  check('genuine_prior_audit',rev.audit.sha256===priorTypes.audit.sha256);
  check('genuine_prior_full_type',rev.complete_source_type===priorTypes.complete_source_type);
  check('genuine_prior_full_audit',rev.complete_literal_audit_type===priorTypes.complete_literal_audit_type);
  const claim=parse('authority/SOURCE_OWNERSHIP.json');
  check('genuine_root_claim',claim.taskId==='p196-r64-fourteen-three-fifteenth-nine-seventeenth-source'&&claim.agentNumber===64&&claim.owner==='bowen'&&claim.fence===1);
  check('claim_issuance_snapshot',claim.updatedAt===1798328015505&&claim.expiresAt===1798328915505&&claim.status==='active'&&claim.resultEventId===null);
  check('current_target_object_absent',graph.current_target.object===null&&graph.current_target.native_admission===null);
  check('all_early_math_unchanged',parse('FINAL_STATUS.json').early_source_audit_types_claim_unchanged===true);
  return {schema:1,kind:'AUTHOR_PURE_DATA_VERIFICATION',status:checks.every(c=>c.pass)?'PASS_DATA_ONLY':'FAIL_DATA_ONLY',check_count:checks.length,failed:checks.filter(c=>!c.pass),checks,execution:{Lean:0,models:0,controllers:0,helpers:0,original_acquisitions:0,ref_mutations:0},qualification:'Text/hash/API/type/graph inspection only; no Lean elaboration, kernel acceptance, or model evaluation.'};
}
