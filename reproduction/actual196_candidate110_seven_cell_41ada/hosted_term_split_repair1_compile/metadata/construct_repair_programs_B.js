function constructSevenCellRepair1ProgramsB(input,H){
 const parent=input.parent,cfg=input.config,data=input.data,oldCfg=input.old_config;
 const out={},pins={},derivations={},checks=[];
 const eq=(name,actual,expected)=>checks.push({name,passed:JSON.stringify(actual)===JSON.stringify(expected),actual,expected});
 function edit(path,build){
  let current=parent[path];if(typeof current!=="string")throw Error("Missing exact parent "+path);const operations=[];
  const replace=(oldText,newText,count)=>{
   if(oldText===newText)return;
   const observed=current.split(oldText).length-1;
   if(!observed||(count!==undefined&&observed!==count))throw Error("Exact source replacement mismatch "+path+" "+oldText.slice(0,100)+" "+observed);
   operations.push({old:oldText,new:newText,occurrences:observed});current=current.split(oldText).join(newText);
  };
  build(replace);
  let inverse=current;
  for(const op of operations.slice().reverse()){if(inverse.split(op.new).length-1!==op.occurrences)throw Error("Ambiguous inverse "+path+" "+op.new.slice(0,60));inverse=inverse.split(op.new).join(op.old);}
  eq("exact_inverse:"+path,inverse,parent[path]);
  out[path]=current;pins[path]=H.pinText(current);
  derivations[path]={schema:"p196.seven_cell.term_split_repair1.exact_program_derivation.v1",parent_commit:cfg.donor_commit,parent_path:oldCfg.prefix+"/"+path,parent:H.pinText(parent[path]),current:pins[path],operations,operation_count:operations.length,substitutions:operations.reduce((n,x)=>n+x.occurrences,0),forward_exact:true,inverse_exact:inverse===parent[path]};
 }
 const runtime=(replace)=>{replace(oldCfg.runtime,cfg.runtime);};
 edit("compile_source/harness/compile_new_module.py",replace=>{
  runtime(replace);
  replace("/tmp/p196_candidate110_seven_cell_first_compile_staging",cfg.staging,1);
  replace(H.pinText(parent["compile_source/harness/execution_inputs.json"]).sha256,data.pins["compile_source/harness/execution_inputs.json"].sha256,1);
  replace("len(rows)!=35 or len({row[\"path\"] for row in rows})!=35","len(rows)!=44 or len({row[\"path\"] for row in rows})!=44",1);
 });
 edit("require_actual_dependencies.py",replace=>{
  runtime(replace);
  replace("plan['source_bytes'] == 3410","plan['source_bytes'] == 4184",1);
  replace("'PASS_CANDIDATE110_SEVEN_CELL_OBSTRUCTION_SOURCE_API'","'"+cfg.current_source_API_status+"'",1);
  replace("source_inventory['source_bytes'] == 3410","source_inventory['source_bytes'] == 4184",1);
  const insertion="    need(verification['schema'] == original['report_schema'] == 1 and\n";
  const failureGate=`    failure_contract = contracts['prior_failed_compile']
    failure = json.loads(read(package, failure_contract['verification']))
    failed_receipt = json.loads(read(package, failure_contract['receipt']))
    failed_log = read(package, failure_contract['log'])
    previous = json.loads(read(package, failure_contract['prior_requirements']))
    material = json.loads(read(package, failure_contract['material_derivation']))
    old_source = (package / 'history/accepted_parent_packet/compile_source/Candidate110SevenCellObstruction.lean.txt').read_bytes()
    current_source = (package / 'compile_source/Candidate110SevenCellObstruction.lean.txt').read_bytes()
    need(failure_contract['verification_commit'] == '${cfg.failure_verification_commit}' and
         failure['status'] == 'VERIFIED_COMPILER_ERROR_UNAVAILABLE_BY_CONTRA_TACTIC' and
         failure['source'] == failure_contract['failed_source'] and
         failure['actual']['source_commit'] == failure_contract['failed_actual_source_commit'] ==
         '${cfg.prior_actual_source}' and
         failure['actual']['run_id'] == failure_contract['run_id'] == ${cfg.prior_run_id} and
         failure['actual']['job_id'] == failure_contract['job_id'] == ${cfg.prior_job_id} and
         failure['actual']['run_attempt'] == 1 and failure['returncode'] == 1 and
         failure['object'] is None and failure['accepted_mathematical_endpoints'] == 0 and
         failure['full_kernel_acceptance'] is False,
         'Exact closed failed original source, not a successful-source rerun')
    need(failure['original_requests'] == failure['decoder_invocations'] == 1 and
         failure['archive_requests'] == 0 and failure['original_and_decoder_scopes_permanently_closed'] is True and
         failure_contract['scopes_permanently_closed'] is True,
         'Prior original and decoder remain permanently closed')
    need(failed_receipt['status'] == 'COMPILER_ERROR' and failed_receipt['returncode'] == 1 and
         failed_receipt['source_sha256'] == failure['source']['sha256'] and
         failed_receipt['compiler_log_sha256'] == failure['compiler_log']['sha256'] == digest(failed_log) and
         failure_contract['receipt']['sha256'] == failure['compiler_receipt']['sha256'] and
         failed_receipt.get('object_sha256') is None and
         failed_receipt['protected_inputs_unchanged'] is True and
         failed_receipt['protected_inputs_before'] == failed_receipt['protected_inputs_after'] and
         len(failed_receipt['protected_inputs_before']) == 36 and
         failed_receipt['timeout_seconds'] == 60 and failed_receipt['virtual_memory_limit_bytes'] == 8589934592,
         'Genuine failed receipt and all prior compile protections retained')
    need(previous['required_paths'] == len(previous['destinations']) == 35 and
         previous['distinct_payloads'] == len(previous['contents']) == 35 and
         all(requirements['contents'].get(key) == value for key, value in previous['contents'].items()) and
         requirements['destinations'][:35] == previous['destinations'],
         'All thirty-five prior destinations and locators remain byte-identical')
    operation = material['operation']
    old_text, current_text = old_source.decode('utf-8'), current_source.decode('utf-8')
    need(digest(old_source) == failure['source']['sha256'] and len(old_source) == 3410 and
         digest(current_source) == plan['source_sha256'] and len(current_source) == 4184 and
         material['parent_source'] == failure['source'] and
         material['new_source']['sha256'] == plan['source_sha256'] and
         operation['occurrences'] == old_text.count(operation['old']) == 1 and
         old_text.replace(operation['old'], operation['new']) == current_text and
         plan['source_sha256'] != failure['source']['sha256'],
         'Exactly the reviewed material final-proof replacement')
`;
  replace(insertion,failureGate+insertion,1);
  replace("plan['protected_paths'] == 35","plan['protected_paths'] == 44",1);
  replace("len(contents) == 35","len(contents) == 43",1);
  replace("len({row['path'] for row in destinations}) == 35","len({row['path'] for row in destinations}) == 44",1);
  replace("len({row['path'] for row in protected}) == 35","len({row['path'] for row in protected}) == 44",1);
  replace("'Exact thirty-five protected inputs, thirteen imports and fresh review'","'Exact forty-four protected inputs, thirteen imports and current repair review'",1);
  const a=parent["require_actual_dependencies.py"].indexOf("    expected = dict(accepted_files)\n");
  const b=parent["require_actual_dependencies.py"].indexOf("    need({row['path']: row for row in protected} == expected",a);
  const oldBlock=parent["require_actual_dependencies.py"].slice(a,b);
  const evidence=data.evidence.map(row=>"        ("+row.map(x=>JSON.stringify(x)).join(", ")+")").join(",\n");
  const newBlock=`    expected = {row['path']: {key: row[key] for key in ('path', 'sha256', 'bytes')}
                for row in previous['destinations']}
    need(all(expected.get(path) == row for path, row in accepted_files.items()),
         'All accepted pair identities remain in the prior protected map')
    evidence_paths = [
${evidence}]
    for destination, source in evidence_paths:
        raw = (package / relative(source)).read_bytes()
        path = str(D / relative(destination))
        need(path not in expected, 'Fresh current repair evidence destination')
        expected[path] = {'path': path, 'sha256': digest(raw), 'bytes': len(raw)}
`;
  replace(oldBlock,newBlock,1);
  replace("'Exactly twenty-six pair files, two tools and seven evidence files'","'Exactly all thirty-five prior files plus nine current repair evidence files'",1);
  replace("len(git_rows) == 20 and len(index['entries']) == 20","len(git_rows) == 28 and len(index['entries']) == 28",1);
  replace("transport['checkout']['unique_payloads'] == 20","transport['checkout']['unique_payloads'] == 28",1);
  replace("'protected_paths': 35","'protected_paths': 44",1);
 });
 edit("restore_inputs.py",replace=>{
  runtime(replace);
  replace(H.pinText(parent["requirements.json"]).sha256,data.pins["requirements.json"].sha256,2);
  replace(H.pinText(parent["checkout_payload_index.json"]).sha256,data.pins["checkout_payload_index.json"].sha256,1);
  replace("CHECKOUT_INDEX_BYTES = 4521","CHECKOUT_INDEX_BYTES = "+data.pins["checkout_payload_index.json"].bytes,1);
  replace("CHECKOUT_TREE = '786a68a33a31d4876b2acee22cbd8db93948b907'","CHECKOUT_TREE = '"+data.counts.checkout_tree+"'",1);
  replace("len(index['entries']) == 20","len(index['entries']) == 28",1);
  replace("index['entry_count'] == 20","index['entry_count'] == 28",1);
  replace("index['total_payload_bytes'] == 1233791","index['total_payload_bytes'] == "+data.counts.checkout_total_bytes,1);
  replace("int('35') and len(contents) == int('35')","int('44') and len(contents) == int('43')",1);
  replace("requirements['required_paths'] == int('35')","requirements['required_paths'] == int('44')",1);
 });
 edit("workflow.yml.draft",replace=>{
  runtime(replace);
  replace(oldCfg.prefix,cfg.prefix,1);
  replace(oldCfg.source_prefix,cfg.source_prefix,2);
  replace("research-41ada-candidate110-seven-cell-first-compile","research-41ada-candidate110-seven-cell-term-split-repair1-compile",2);
  replace(oldCfg.branch,cfg.branch,1);
  replace("p196-candidate110-seven-cell-first-compile-","p196-candidate110-seven-cell-term-split-repair1-compile-",1);
  replace("/tmp/p196_candidate110_seven_cell_first_compile_staging",cfg.staging,1);
  replace("name: First standalone Candidate110SevenCellObstruction strict compile","name: First Candidate110SevenCellObstruction term-split repair1 strict compile",1);
 });
 edit("print_retained_diagnostics.py",replace=>{
  runtime(replace);replace(oldCfg.prefix,cfg.prefix,1);
  replace("/tmp/p196_candidate110_seven_cell_first_compile_staging",cfg.staging,1);
  replace("p196-candidate110-seven-cell-owned-original-stage-stdout-v1",cfg.protocol,1);
 });
 edit("decoder/decode_owned_original.js",replace=>{
  runtime(replace);replace(oldCfg.prefix,cfg.prefix,1);
  replace("/tmp/p196_candidate110_seven_cell_first_compile_staging",cfg.staging,1);
  replace("p196-candidate110-seven-cell-owned-original-stage-stdout-v1",cfg.protocol,1);
  replace("decodeCandidate110SevenCellObstructionOwnedCompileDiagnostics",cfg.decoder_function,1);
 });
 const projection=JSON.parse(parent["decoder/role_projection.json"]);
 const pstr=JSON.stringify(projection).split(oldCfg.runtime).join(cfg.runtime).split(oldCfg.prefix).join(cfg.prefix).split("/tmp/p196_candidate110_seven_cell_first_compile_staging").join(cfg.staging).split("p196-candidate110-seven-cell-owned-original-stage-stdout-v1").join(cfg.protocol);
 const roleProjection=JSON.parse(pstr);
 roleProjection.producer_sha256=pins["print_retained_diagnostics.py"].sha256;roleProjection.decoder_sha256=pins["decoder/decode_owned_original.js"].sha256;
 out["decoder/role_projection.json"]=JSON.stringify(roleProjection,null,2)+"\n";pins["decoder/role_projection.json"]=H.pinText(out["decoder/role_projection.json"]);
 for(const path of Object.keys(derivations)){
  eq("new_body_hash:"+path,H.pinText(out[path]),pins[path]);
 }
 eq("role_count",roleProjection.roles.length,23);
 eq("roles_order_unchanged",roleProjection.roles.map(x=>x.role),projection.roles.map(x=>x.role));
 return {out,pins,derivations,checks,role_projection:roleProjection};
}
return constructSevenCellRepair1ProgramsB;