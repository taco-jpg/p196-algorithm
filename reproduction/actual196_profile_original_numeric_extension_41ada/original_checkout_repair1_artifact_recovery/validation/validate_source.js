function validateRecoverySource(files,H) {
  const checks=[];
  function need(v,m){checks.push(m);if(!v)throw Error(m);}
  function parsed(p){need(typeof files[p]==='string','raw '+p);return JSON.parse(files[p]);}
  const plan=parsed('plan.json'),contract=parsed('selection_contract.json'),dc=parsed('decoder_contract.json');
  const script=files['export_original_compile_evidence.py'],decoder=files['decode_original_compile_stdout.js'],workflow=files['workflow.yml.draft'];
  const pairs=[['script','history/accepted_joint_exporter.py.txt','export_original_compile_evidence.py'],['workflow','history/accepted_joint_workflow.yml.txt','workflow.yml.draft'],['decoder','history/accepted_joint_decoder.js','decode_original_compile_stdout.js']];
  for(const [name,parentPath,childPath] of pairs){
    const d=parsed('derivations/'+name+'.json');let forward=files[parentPath];
    need(H(forward).sha256===d.parent_sha256&&H(forward).bytes===d.parent_bytes,'parent pin '+name);
    need(d.operation_count===d.operations.length&&d.replacement_count===d.operations.reduce((n,r)=>n+r.count,0),'derivation counters '+name);
    for(const op of d.operations){
      need(H(forward).sha256===op.input_sha256,'step input '+name);
      const positions=[];for(let at=0;;){const p=forward.indexOf(op.from,at);if(p<0)break;positions.push(p);at=p+op.from.length;}
      need(positions.length===op.count&&JSON.stringify(positions)===JSON.stringify(op.positions_in_input),'literal count/offset '+name);
      forward=forward.split(op.from).join(op.to);need(H(forward).sha256===op.output_sha256,'step output '+name);
    }
    need(forward===files[childPath]&&H(forward).sha256===d.output_sha256&&H(forward).bytes===d.output_bytes,'full forward '+name);
    let back=forward;
    for(const op of d.operations.slice().reverse())for(const at of op.positions_in_output.slice().reverse()){
      need(back.slice(at,at+op.to.length)===op.to,'inverse anchor '+name);
      back=back.slice(0,at)+op.from+back.slice(at+op.to.length);
    }
    need(back===files[parentPath]&&d.forward_exact&&d.inverse_exact,'full inverse '+name);
  }
  const pythonBlock=(s,name)=>{const a=s.indexOf('\ndef '+name+'('),c=s.indexOf('\nclass '+name+'('),p=a>=0?a:c;need(p>=0,'python declaration '+name);let ends=[s.indexOf('\ndef ',p+1),s.indexOf('\nclass ',p+1)].filter(x=>x>=0);return s.slice(p,ends.length?Math.min(...ends):s.length);};
  for(const name of ['need','sha','strict_json','fields','safe_name','immutable','emit','NoRedirect','download_original_artifact'])
    need(pythonBlock(script,name)===pythonBlock(files['history/accepted_joint_exporter.py.txt'],name),'unchanged Python '+name);
  const parentDecoder=files['history/accepted_joint_decoder.js'];
  need(decoder.slice(0,decoder.indexOf('function utf8Bytes'))===parentDecoder.slice(0,parentDecoder.indexOf('function decodeJoint')),'unchanged SHA256 byte helper');
  for(const [from,to] of [['  function encode(bytes) {','  function decode(value) {'],['  function decode(value) {','  const files={}']]){
    need(decoder.slice(decoder.indexOf(from),decoder.indexOf(to))===parentDecoder.slice(parentDecoder.indexOf(from),parentDecoder.indexOf(to)),'unchanged canonical helper '+from);
  }
  const hashSource=files['validation/metadata_hash.js'];
  need(decoder.includes(hashSource.slice(hashSource.indexOf('function utf8Bytes'),hashSource.indexOf('\nfunction sha256Text'))),'exact existing UTF8 helper');
  for(const [field,path] of [['script_sha256','export_original_compile_evidence.py'],['workflow_sha256','workflow.yml.draft'],['decoder_sha256','decode_original_compile_stdout.js'],['decoder_contract_sha256','decoder_contract.json'],['selection_contract_sha256','selection_contract.json']])need(plan[field]===H(files[path]).sha256,'named plan digest '+field);
  need(dc.decoder_sha256===H(decoder).sha256&&dc.selection_contract_sha256===H(files['selection_contract.json']).sha256,'decoder contract pins');
  const identity=JSON.parse(script.match(/IDENTITY = json.loads\(r'''([^\n]+)'''\)/)[1]);
  for(const [k,v] of Object.entries(identity))need(JSON.stringify(plan[k])===JSON.stringify(v)&&JSON.stringify(contract[k])===JSON.stringify(v)&&JSON.stringify(dc[k])===JSON.stringify(v),'four way fixed identity '+k);
  const rows=JSON.parse(script.match(/SELECTED = json.loads\(r'''([^\n]+)'''\)/)[1]);
  need(rows.length===8&&JSON.stringify(rows)===JSON.stringify(plan.selected_members)&&JSON.stringify(rows)===JSON.stringify(contract.selected_members)&&JSON.stringify(rows)===JSON.stringify(dc.fixed_original_members),'four way selected rows');
  const flat=rows.flatMap(r=>r.candidates);need(new Set(flat).size===flat.length,'no selected path aliases between roles');
  for(const row of rows){need(row.candidates.length>=1&&row.candidates.length<=2,'bounded exact candidates '+row.role);for(const path of row.candidates)need(!path.startsWith('/')&&!path.includes('..')&&!path.includes('\\')&&path.split('/').every(Boolean),'safe exact candidate '+path);need(row.minimum_bytes>=0&&row.maximum_bytes<=4194304&&row.minimum_bytes<=row.maximum_bytes,'role size '+row.role);}
  need(rows.map(r=>r.role).join('|')==='compile_receipt|compiled_object|source_snapshot|compiler_log|compiled_only_report|native_runtime_ready|execution_context|completion','eight necessary unique roles');
  const originalPlan=parsed('reference/original_hosted_plan.json'),coordinator=files['reference/original_coordinator.py.txt'];
  need(originalPlan.source_sha256===rows[2].expected_sha256&&originalPlan.source_bytes===rows[2].maximum_bytes&&rows[2].minimum_bytes===6994,'actual source input pin');
  need(originalPlan.workflow_sha256===H(files['reference/original_workflow.yml.txt']).sha256&&originalPlan.stdout_diagnostic.sha256===H(files['reference/original_producer.py.txt']).sha256,'original workflow and producer');
  for(const literal of ["stage / 'receipt.json'","stage / 'module.olean'","stage / 'source.lean.snapshot'","stage / 'compiler.log'","STATE / 'compiled_only_report.json'","evidence / 'context.json'","evidence / 'completion.json'"])
    need(coordinator.includes(literal),'original writer source '+literal);
  need(files['reference/original_workflow.yml.txt'].includes('hosted_runtime/NATIVE_RUNTIME_READY.json'),'original READY upload');
  const run=parsed('reference/provider_run.json'),jobs=parsed('reference/provider_jobs.json'),artifacts=parsed('reference/provider_artifacts.json'),failure=parsed('reference/log_transport_failure.json'),commit=parsed('reference/original_activation_commit.json');
  need(run.id===plan.original_run&&run.head_sha===plan.original_source&&run.run_attempt===1&&run.conclusion==='success'&&run.status==='completed','original observed provider run');
  need(jobs.jobs.length===1&&jobs.jobs[0].id===plan.original_job&&jobs.jobs[0].run_id===run.id&&jobs.jobs[0].conclusion==='success','original observed job');
  need(artifacts.artifacts.length===1&&artifacts.artifacts[0].id===plan.original_artifact&&artifacts.artifacts[0].size_in_bytes===plan.original_artifact_bytes&&artifacts.artifacts[0].digest==='sha256:'+plan.original_artifact_sha256,'original observed artifact');
  need(commit.sha===run.head_sha&&commit.parents.length===1&&commit.parents[0].sha===plan.original_parent,'retained actual original parent');
  need(failure.original_log_acquisition_attempts===1&&failure.raw_log_received===false&&failure.decoder_invocations===0&&failure.artifact_acquisitions===0&&failure.no_automatic_original_log_retry===true,'held no-text original log attempt');
  need(plan.original_file_count===null&&contract.original_file_count===null&&plan.actual_original_compile_receipt_sha256===null&&plan.actual_original_object_sha256===null,'unknown originals not reconstructed');
  need(Object.values(dc.actual_binding_template).filter(x=>x===null).length===9,'nine future recovery-binding slots null');
  const expectedLabels=['provider/export_source_commit.json','provider/export_source_runs.json','provider/original_run.json','provider/original_artifact.json','selected_directory_metadata.json',...rows.map(r=>'original/'+r.role),'execution_receipt.json'];
  need(JSON.stringify(dc.labels)===JSON.stringify(expectedLabels),'decoder exact fourteen labels');
  need(decoder.includes('const allowed='+JSON.stringify(expectedLabels)),'decoder label literal');
  const budget=parsed('export_budget.json');
  need(budget.per_file_upper_bounds.length===14,'fourteen budget rows');
  let total64=0;for(const [i,r] of budget.per_file_upper_bounds.entries()){need(r.label===dc.labels[i]&&r.maximum_raw_bytes===dc.limits[i]&&r.base64_upper_bytes===4*Math.ceil(r.maximum_raw_bytes/3)&&r.maximum_chunks===Math.ceil(r.maximum_raw_bytes/3072),'exact per-file base64 and chunk arithmetic '+i);total64+=r.base64_upper_bytes;}
  need(total64===budget.sum_per_file_base64_upper_bound,'per-file padding total');
  need(budget.metadata_raw_maximum===4*262144+2*65536&&budget.aggregate_raw_maximum===8388608+budget.metadata_raw_maximum&&budget.aggregate_raw_maximum<10485760,'selected+metadata raw limit');
  need(script.indexOf('download_original_artifact(archive)')<script.indexOf('with zipfile.ZipFile(archive)')&&script.indexOf('total <= MAX_SELECTED_TOTAL')<script.indexOf("with saved.open(info, 'r')"),'hash archive then directory then bounded selected bodies');
  need((script.match(/download_original_artifact\(archive\)/g)||[]).length===1&&(script.match(/zipfile.ZipFile\(archive\)/g)||[]).length===1&&(script.match(/saved.open\(info, 'r'\)/g)||[]).length===1,'one explicit acquisition/directory/body loop');
  need(script.includes("raw = stream.read(info.file_size + 1)")&&!script.includes('saved.read(')&&!script.includes('.extract')&&!script.includes('endswith('),'bounded exact member reads only');
  need(script.includes("record.update(phase='ONE_CENTRAL_DIRECTORY_READ', central_directory_reads=1,\n            original_archive_preserved=True")&&workflow.includes('if: always()')&&workflow.includes('compression-level: 0')&&workflow.includes('p196_original_numeric_extension_artifact_recovery_51890834209/'),'whole ZIP retained in always output');
  for(const text of ['subprocess','os.system','/actions/jobs/','/logs','create_blob','extractall','eval(','exec('])need(!script.includes(text),'no executable forbidden operation '+text);
  need(!workflow.includes('workflow_dispatch')&&workflow.includes('contents: read')&&workflow.includes('actions: read')&&workflow.includes('persist-credentials: false')&&workflow.includes('cancel-in-progress: false'),'reviewed read-only fresh workflow');
  need(decoder.includes('logPin.bytes<=33554432&&logPin.sha256===binding.log_sha256'),'actual UTF8 log byte bound');
  need(!Object.keys(files).some(p=>p==='dispatch.json'||p==='independent_review.json'||p.startsWith('.github/')),'no active execution gate in source packet');
  for(const [path,raw] of Object.entries(files))need(typeof raw==='string'&&H(raw).bytes>0,'retained source bytes '+path);
  return {schema:'p196-extension-recovery-metadata-source-validation-v1',status:'PASS_SOURCE_METADATA_ONLY',checks:checks.length,check_names:checks,derivation_operations:{script:16,workflow:7,decoder:10},unchanged_python_helpers:9,unchanged_decoder_helpers:3,additional_exact_utf8_helper:1,selected_original_roles:8,maximum_stdout_bodies:14,actual_recovery_binding_nulls:9,subject_calls:0,decoder_calls:0,fixture_calls:0,ast_calls:0,original_log_requests:0,artifact_downloads:0,archive_scans:0,proof_calls:0};
}
