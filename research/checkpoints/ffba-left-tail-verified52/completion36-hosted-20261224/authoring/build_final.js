// Final literal binding of the reviewed Completion36 generator. No runtime imports.
const fs=require('fs'),path=require('path'),vm=require('vm'),crypto=require('crypto');
const root='/workspace/scratch/ffba608bf883';
const base=path.join(root,'provenance/completion36_assembly'),dir=path.join(base,'controller');
const out=path.join(dir,'final'),frozen=path.join(base,'frozen');
const H=x=>crypto.createHash('sha256').update(x).digest('hex'),J=x=>JSON.stringify(x,null,2)+'\n';
const read=p=>fs.readFileSync(p,'utf8'),json=p=>JSON.parse(read(p));
const put=(p,data)=>{fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,data);};
const copy=(from,to)=>put(path.join(out,to),fs.readFileSync(from));
const checks=[];function check(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
const original=json(path.join(dir,'parameters.json')),p=structuredClone(original);
const manifestText=read(path.join(frozen,'manifest.json')),manifest=JSON.parse(manifestText);
const aggregateText=read(path.join(frozen,'source_interface_review.json')),aggregate=JSON.parse(aggregateText);
const registryText=read(path.join(frozen,'registry.json'));
const bindingText=read(path.join(base,'source36_publication_binding.json')),binding=JSON.parse(bindingText);
const intakeRoot=path.join(root,'p196-runtime/accepted501-preparation');
const intakeBindingText=read(path.join(intakeRoot,'publication_binding.json')),intakeBinding=JSON.parse(intakeBindingText);
const handoff=json(path.join(intakeRoot,'frozen/handoff.json'));
const reviewPath=path.join(root,'p196-runtime/root35/intake501_independent_review/standard_interface_review.json');
const reviewText=read(reviewPath),review=JSON.parse(reviewText);
const prefix='research/checkpoints/ffba-left-tail-verified52/completion36-hosted-20261224';
check('Frozen source952',binding.actual_tree_file_readbacks.length===952);
check('Frozen intake1004',intakeBinding.files.length===1004);
check('Source actual sole intake parent',binding.parents.length===1&&binding.parents[0]===intakeBinding.commit&&binding.base_tree===intakeBinding.tree);
check('Fixed24/61',manifest.targets.length===24&&manifest.targets.reduce((n,r)=>n+r.endpoints.length,0)===61);
check('Root standard501 wrapper',H(reviewText)==='8b3c0642425957b166aa1ff5b7d936f40098a2ecf23c4b93920bee12b742382c'&&review.status==='PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA');
check('Exact original35 binding',review.pins.original_bindings_sha256==='d09bdad80832015b913fd8dea0dc1172ee7bd391f2a50cc8146eb9e2b8f613fb');
check('Exact final adapter',review.pins.intake_adapter_sha256==='96e1953200d5fcb5492d6cdf3359487f82c53fd04d59d8a84422e7472e4ae5e4');
check('Exact final config',review.pins.config_sha256==='8ecf35c34687d7245721ef24967d88febbcf58457c9eb8efa84ad310abc43a94');
p.schema='p196-completion36-final-controller-parameters/v1';
Object.assign(p.runner,{
  originalBindingsSha:review.pins.original_bindings_sha256,intakeAdapterSha:review.pins.intake_adapter_sha256,
  intakeReviewSha:H(reviewText),sourceReviewSha:H(aggregateText),manifestSha:H(manifestText),registrySha:H(registryText),
  sourceBindingSha:H(bindingText),sourceCommit:binding.source_commit,sourceTree:binding.source_tree,
  sourcePrefix:binding.source_prefix,bindingStatus:binding.status,sourceParents:binding.parents,
  sourceBaseTree:binding.base_tree,rootCount:5,directAcceptedCount:13,sourceFileCount:952,sourceBytes:13769288,
  sourceReviewStatus:aggregate.status,intakeReviewStatus:review.status,manifestStatus:manifest.status,
  acceptedContext:manifest.accepted_context,targetScope:manifest.scope,targets:manifest.targets
});
Object.assign(p.validator,{originalBindingsSha:review.pins.original_bindings_sha256,
 parserRelative:handoff.public_adapter.parser_relative_path,executionPins:1966,intakeFiles:1004});
p.workflow.originalBindingsSha=review.pins.original_bindings_sha256;
const generator=read(path.join(dir,'generate_controller.js'));
check('Reviewed generator unchanged',H(generator)==='b58eeba0d4a0c0f118f82bb18a42805110ae3e7a2de1e17f2f05caefdd6826ce');
const api=vm.runInNewContext(generator+';({runner:buildCompletion36Runner,baseValidator:buildCompletion36Validator,validator:buildCompletion36OptionalValidator,workflow:buildCompletion36Workflow,control:buildCompletion36ControlManifest})');
const runner=api.runner(p.runner),baseValidator=api.baseValidator(p.validator),validator=api.validator(p.validator);
const fn=(s,n)=>{const a=s.indexOf('def '+n+'(');if(a<0)throw Error(n);const b=s.indexOf('\ndef ',a+1);return s.slice(a,b<0?s.length:b);};
for(const n of ['gate_targets','read_plan','main'])check('Exact baseline35 '+n,fn(runner,n)===fn(original.runner.baseline,n));
for(const [n,s]of Object.entries({runner,validator,baseValidator}))check('No unbound literal in '+n,!/PENDING_(FINAL|ACTUAL|REVIEWED)/.test(s));
fs.mkdirSync(out,{recursive:true});
for(const name of ['parameters.json','completion36_runner.py','validate_static.base.py','validate_static.py','workflow.base.yml.txt','workflow.optional_candidate.yml.txt','draft_report.json'])copy(path.join(dir,name),'history/reviewed_unbound_draft/'+name);
copy(path.join(dir,'build_draft.js'),'history/reviewed_unbound_draft/build_draft.js');
copy(path.join(dir,'baseline35/completion35_runner.py'),'authoring/baseline35_runner.py');
copy(path.join(dir,'baseline35/validate_static.py'),'authoring/baseline35_validator.py');
copy(path.join(dir,'baseline35/workflow.yml.txt'),'authoring/baseline35_workflow.yml.txt');
copy(path.join(root,'provenance/completion35_assembly/controller/published/baseline_completion13_runner.py'),'baseline_completion13_runner.py');
copy(path.join(frozen,'source_interface_review.json'),'source_interface_review.json');
copy(path.join(base,'source36_publication_binding.json'),'source_tree_binding.json');
copy(reviewPath,'intake_independent_review.json');
copy(path.join(root,'p196-runtime/root35/intake501_independent_review/review.json'),'intake_independent_review_inner.json');
copy(path.join(intakeRoot,'actual_metadata/report.json'),'intake_data_validation.json');
copy(path.join(root,'p196-runtime/root35/original35_acceptance/root_acceptance.json'),'original35_terminal_root_review.json');
copy(path.join(intakeRoot,'publication_binding.json'),'intake_publication_binding.json');
copy(path.join(intakeRoot,'frozen/handoff.json'),'intake_handoff.json');
copy(path.join(root,'p196-runtime/root35/completion36_final_context_review/review.json'),'source_independent_review.json');
copy(path.join(root,'p196-runtime/root35/completion36_selection_root_review/review.json'),'source_selection_root_review.json');
copy(path.join(dir,'optional_toolkit/export_existing_runtime.py'),'optional_toolkit/export_existing_runtime.py');
put(path.join(out,'completion36_runner.py'),runner);put(path.join(out,'validate_static.py'),validator);
put(path.join(out,'authoring/validate_static.base.py'),baseValidator);
const copyTree=(from,to)=>{for(const e of fs.readdirSync(from,{withFileTypes:true})){const a=path.join(from,e.name),b=path.join(to,e.name);if(e.isDirectory())copyTree(a,b);else put(b,fs.readFileSync(a));}};
copyTree(path.join(dir,'reviews'),path.join(out,'adopted_reviews'));
copyTree(path.join(dir,'history'),path.join(out,'history/prior_controller_deltas'));
for(const name of ['tree_mutation_receipts.json','fresh_blob_readbacks.json','current_tree_validation.json','source_commit.json','exact_tree_delta.json'])copy(path.join(base,'publication_staging',name),'source_publication/'+name);
const rootNames=['baseline_completion13_runner.py','completion36_runner.py','intake_data_validation.json','intake_independent_review.json','original35_terminal_root_review.json','source_interface_review.json','source_tree_binding.json','validate_static.py','optional_toolkit/export_existing_runtime.py'];
const controlRows=rootNames.map(name=>{const data=fs.readFileSync(path.join(out,name));return{path:prefix+'/'+name,sha256:H(data),bytes:data.length};});
const sourceRows=binding.actual_tree_file_readbacks.map(r=>({path:r.path,sha256:r.sha256,bytes:r.utf8_bytes}));
const intakeRows=intakeBinding.files.map(r=>({path:r.path,sha256:r.sha256,bytes:r.bytes}));
const oldControl=json(path.join(root,'provenance/completion35_assembly/controller/published/control_manifest.json'));
const downloader=oldControl.files.find(r=>r.path.endsWith('/accepted222-artifact-inventory-preparation-20261224/inventory.py'));
check('Exact original downloader',downloader?.sha256==='904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb');
const exporterRow=controlRows.find(r=>r.path.endsWith('/optional_toolkit/export_existing_runtime.py'));
p.control_manifest={final:true,moduleCount:24,endpointCount:61,sourceCommit:binding.source_commit,sourceTree:binding.source_tree,
 sourceBindingSha:H(bindingText),sourceRows,intakeRows,controlRows,downloader,sourceCount:952,intakeCount:1004,validatorSha:H(validator),
 optionalToolkit:{path:exporterRow.path,sha256:exporterRow.sha256,bytes:exporterRow.bytes}};
const control=api.control(p.control_manifest),controlText=J(control);
check('Exact1966 partition',control.files.length===1966&&new Set(control.files.map(r=>r.path)).size===1966);
for(const r of sourceRows){const name=r.path.slice(binding.source_prefix.length+1),b=fs.readFileSync(path.join(frozen,name));check('Source pin '+name,H(b)===r.sha256&&b.length===r.bytes);}
for(const r of intakeRows){const name=r.path.slice(intakeBinding.prefix.length+1),b=fs.readFileSync(path.join(intakeRoot,'frozen',name));check('Intake pin '+name,H(b)===r.sha256&&b.length===r.bytes);}
p.workflow.controlManifestSha=H(controlText);
const baseWorkflow=api.workflow(p.workflow),suffix=p.validator.optionalToolkit.suffix;
const marker='      - name: Save original closure and all proof and failure records\n',id='        id: original_proof_artifact\n';
check('Unique original artifact upload',baseWorkflow.split(marker).length===2&&!baseWorkflow.includes(id));
const workflow=baseWorkflow.replace(marker,marker+id)+suffix;
check('Exact optional suffix inverse',workflow.slice(0,-suffix.length).replace(marker+id,marker)===baseWorkflow);
check('Reviewed optional exporter',exporterRow.sha256==='145d6c4577377b953ba733b0f64c4ec275156b47b439e08ae73d0bdc1be5feeb');
check('Original evidence compression6',baseWorkflow.includes('          compression-level: 6\n'));
check('Optional runtime compression0',suffix.includes('          compression-level: 0\n'));
check('No unbound final workflow',!/PENDING_(FINAL|ACTUAL|REVIEWED)/.test(workflow));
put(path.join(out,'control_manifest.json'),controlText);put(path.join(out,'workflow.yml.txt'),workflow);
put(path.join(out,'authoring/workflow.base.yml.txt'),baseWorkflow);
copy(path.join(dir,'generate_controller.js'),'authoring/generate_controller.js');
copy(__filename,'authoring/build_final.js');put(path.join(out,'authoring/parameters.json'),J(p));
const delta={schema:'p196-completion36-final-literal-binding-delta/v1',status:'FINAL_SOURCE_INTAKE_CONTEXT_AND_TREE_LITERALS_BOUND',generator_unchanged:true,source_commit:binding.commit,source_tree:binding.tree,
 draft_hashes:Object.fromEntries(['completion36_runner.py','validate_static.base.py','validate_static.py','workflow.base.yml.txt','workflow.optional_candidate.yml.txt','parameters.json'].map(n=>[n,H(fs.readFileSync(path.join(dir,n)))])),
 final_hashes:{runner:H(runner),base_validator:H(baseValidator),validator:H(validator),base_workflow:H(baseWorkflow),workflow:H(workflow),control_manifest:H(controlText),source_binding:H(bindingText),intake_review:H(reviewText)},
 source_files:952,intake_files:1004,root_controls:9,downloader:1,execution_pins:1966,selected_modules:24,endpoint_audits:61,accepted_count:501,
 source_Lean_changes:0,accepted_proof_replays:0,proof_calls:0,intake_calls:0,archive_reads:0,adapter_imports:0,static_validator_executions:0,ref_updates:0};
put(path.join(out,'final_binding_delta.json'),J(delta));
const report={schema:'p196-completion36-final-author-data-validation/v1',status:'PASS_FINAL_LITERAL_BINDINGS_AND_ALL_LOCAL_EXECUTION_INPUT_BYTES',execution_context:'LOCAL_NODE_TEXT_JSON_HASH_ONLY',checks_passed:checks.length,checks,
 source_binding_sha256:H(bindingText),intake_binding_sha256:H(intakeBindingText),generator_sha256:H(generator),hashes:delta.final_hashes,
 actual_static_validator_executions:0,python_adapter_imports:0,prepare_calls:0,read_intake_calls:0,compiler_calls:0,checker_calls:0,numeric_queries:0,archive_reads:0,accepted_proof_reruns:0,branch_or_ref_updated:false};
put(path.join(out,'author_validation.json'),J(report));
put(path.join(out,'author_context.json'),J({schema:'p196-completion36-author-context/v1',source_binding:binding.status,source_files:952,intake_files:1004,
 source_transport:{fresh_paths:258,fresh_unique_blobs:198,adopted_prior_paths:694},
 actual_metadata_recovery:'LOCAL_STDLIB_METADATA_ONLY_BY_ENV',current501_adapter_runtime:'FIRST_FULL_INTAKE_PENDING_COMPLETION36',
 controller_native_execution:'NOT_EXECUTED_BY_AUTHOR',reviewed_optional_runtime_export:'OUTPUT_ONLY_TWO_EXACT_APPENDED_STEPS_AFTER_ORIGINAL_EVIDENCE_UPLOAD',
 original_evidence_compression:6,already_gzipped_runtime_upload_compression:0,activation_owner:'/root',activation_performed:false}));
put(path.join(out,'README.md'),'# Completion36 frozen controller\n\nThis packet binds 24 reviewed pending modules and 61 endpoint audits to exact501 reuse. All 13 original35 passes are excluded from proof execution.\n\nThe 1966 execution inputs are 952 source files, 1004 intake metadata/control files, nine root control files including the optional runtime exporter, and the unchanged original artifact downloader.\n\nThe three protected gate functions remain byte-identical to the baseline. The exact optional suffix exports only already installed pinned runtime/checker files after the original evidence upload. Original evidence uses compression6; the already gzip-wrapped runtime upload uses compression0.\n\nThe author performed text, JSON, and hash checks only. Current controller runtime, full501 intake, and every selected proof gate remain pending. Root owns final independent approval and the sole branch activation.\n');
const walk=(d,p='')=>fs.readdirSync(d,{withFileTypes:true}).flatMap(e=>e.isDirectory()?walk(path.join(d,e.name),p+e.name+'/'):[p+e.name]);
const files=walk(out).filter(n=>n!=='publication_manifest.json').sort().map(n=>{const data=fs.readFileSync(path.join(out,n));return{path:n,sha256:H(data),bytes:data.length,git_blob_sha:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+data.length+'\0'),data])).digest('hex')};});
put(path.join(out,'publication_manifest.json'),J({schema:'p196-completion36-controller-publication-files/v1',status:'FINAL_FILES_READY_FOR_INDEPENDENT_REVIEW_AND_IMMUTABLE_PUBLICATION',prefix,workflow_path:'.github/workflows/ffba-completion36.yml',files,manifest_self_hash_excluded:true,workflow_copy_included_in_files:true,activation_performed:false}));
console.log(J({status:report.status,checks_passed:checks.length,controller_files:files.length+1,hashes:delta.final_hashes,root:out,proof_calls:0,static_validator_executions:0,ref_updates:0}));
