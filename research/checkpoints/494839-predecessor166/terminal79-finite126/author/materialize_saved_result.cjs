'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const ROOT='/workspace/scratch/494839441414/semantic_terminal79_finite_preparation';
const PREP='/workspace/scratch/494839441414/semantic_terminal79_preparation';
const ORIGINAL='/workspace/scratch/494839441414/semantic_terminal79_execution';
const OUT=path.join(ROOT,'generated_attempt01');
const EXPECTED={
 generator:{git_blob:'4db8db1f081c5a8faea1d86b64987fe382c15595',bytes:18405,sha256:'5bd0df5312fe9bd09cd1c032e7419d880365fe0f737edd2087ac2b7ba3d74e50'},
 result:{git_blob:'87fdda6fbeb1a099f25bee6136ca2c890f34ff43',bytes:7344206,sha256:'7f31bd720f86573144895b7e17979d79910b9e44a3e483fa8b08eaa2ce468d62'},
 execution:{git_blob:'5184c1dcd32b4451391f842cf4b15fb42aa74b64',bytes:1033950,sha256:'beef9c1af9885cc12e77bad42626024a3fdfefb0ba00d010baa12b75d51cb930'},
 host:{git_blob:'6d77fdf5c0cc079c09c5207ad1c396072dbe5751',bytes:4566,sha256:'bbf95d3dfe4d1782c19ba01778bbe8dcb8af3386c49970ce89497da724f33abe'}
};
function ck(p,m){if(!p)throw Error('MATERIALIZATION_BOUNDARY: '+m);}
function pin(b){return {git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex'),bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex')};}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function exact(p,expected){const b=fs.readFileSync(p);ck(same(pin(b),expected),'exact bytes '+p);return b;}
function save(name,value,pretty=true){
 const target=path.resolve(OUT,name);ck(target.startsWith(OUT+'/'),'owned output path');fs.mkdirSync(path.dirname(target),{recursive:true});
 const b=Buffer.isBuffer(value)?value:Buffer.from(typeof value==='string'?value:JSON.stringify(value,null,pretty?2:0)+'\n');
 fs.writeFileSync(target,b,{flag:'wx',mode:0o600});return {path:name,...pin(b)};
}
let entered=false,returned=false;
fs.mkdirSync(OUT,{recursive:false,mode:0o700});
try{
 const generator=exact(path.join(ROOT,'generate_terminal79_certificate.js'),EXPECTED.generator);
 const raw=exact(path.join(ORIGINAL,'RESULT_DATA.json'),EXPECTED.result);
 const execution=JSON.parse(exact(path.join(ORIGINAL,'EXECUTION_RECEIPT.json'),EXPECTED.execution));
 const host=JSON.parse(exact(path.join(ORIGINAL,'HOST_RECEIPT.json'),EXPECTED.host));
 ck(execution.new_mathematical_invocations===1&&execution.complete===true&&execution.stopped===null,'one complete original result');
 ck(same(Object.fromEntries(Object.entries(execution.original_result).filter(([k])=>k!=='path')),EXPECTED.result),'original receipt binds raw result');
 ck(host.outcome==='COMPLETE_COMPUTATIONAL_RESULT_RETAINED'&&host.mathematical_invocations===1&&host.original_result_raw_verified===true&&host.exit_code===0&&host.kill_reason===null&&host.host_error===null,'exact completed bounded host');
 const provenance={schema:'p196-terminal79-complete-original-input-v1',result:EXPECTED.result,program:execution.program,boundary:execution.boundary,
  execution_receipt:EXPECTED.execution,host_receipt:EXPECTED.host,full_original_bytes_verified:true,original_query_invocations:1,
  host_outcome:host.outcome,source_review:execution.started.source_review,control_review:host.driver_review,
  qualification:'The only query was the separately owned original parent run. This materializer reads its exact bytes and generates text only.'};
 save('INPUT_AUTHENTICATION.json',{provenance,generator:EXPECTED.generator,materializer:pin(fs.readFileSync(__filename)),
  original_paths:{result:path.join(ORIGINAL,'RESULT_DATA.json'),execution:path.join(ORIGINAL,'EXECUTION_RECEIPT.json'),host:path.join(ORIGINAL,'HOST_RECEIPT.json')},
  query_invocations_by_this_process:0,Lean_invocations:0});
 const generate=new Function(generator.toString('utf8')+'\nreturn generateTerminal79Certificate;')();
 ck(typeof generate==='function','exact text generator');
 entered=true;const began=performance.now();const output=generate(JSON.parse(raw),provenance);returned=true;const elapsed=performance.now()-began;
 const sourcePins=[];
 for(const f of output.files){
  ck(f.path==='source/'+f.module.replaceAll('.','/')+'.lean.txt','physical source path');
  const stored=save(f.path,f.text);sourcePins.push({...stored,module:f.module,namespace:output.namespace,kind:f.kind,phase:f.phase,imports:f.imports,
   prior_status:f.prior_status,print_commands:f.print_commands,printed_declarations:f.printed_declarations});
 }
 const dependencies=[];
 for(const suffix of ['Guards','CertificateConsumer']){
  const name='source/P196/W20ScalarT240/Terminal65FourPrefixThrough79'+suffix+'.lean.txt';
  const b=fs.readFileSync(path.join(PREP,name));dependencies.push({...save('dependencies/'+name,b),module:'P196.W20ScalarT240.Terminal65FourPrefixThrough79'+suffix});
 }
 const declarations=[];
 for(let fi=0;fi<output.files.length;fi++){
  const f=output.files[fi],source=sourcePins[fi],starts=[...f.text.matchAll(/^(?:private )?(def|abbrev|theorem|lemma)\s+(\S+)/gm)];
  for(const m of starts){
   const tail=f.text.slice(m.index),next=tail.slice(m[0].length).search(/^(?:private )?(?:def|abbrev|theorem|lemma)\s+|^#print axioms |^end /m);
   const end=next<0?f.text.length:m.index+m[0].length+next;
   const full=f.text.slice(m.index,end).trimEnd()+'\n';ck(f.text.slice(m.index,m.index+full.length)===full,'exact whole declaration interval');
   const marker=(m[1]==='theorem'||m[1]==='lemma')?' := by': ' :=';
   const split=full.indexOf(marker);ck(split>=0,'complete declaration boundary '+m[2]);
   const type=full.slice(0,split),body=full.slice(split+marker.length);
   declarations.push({name:m[2],qualified_name:output.namespace+'.'+m[2],kind:m[1],module:f.module,source:{git_blob:source.git_blob,bytes:source.bytes,sha256:source.sha256},
    source_file:source.path,start_byte:Buffer.byteLength(f.text.slice(0,m.index)),end_byte:Buffer.byteLength(f.text.slice(0,m.index+full.length)),
    type,body,delimiter:marker,full,type_pin:pin(Buffer.from(type)),body_pin:pin(Buffer.from(body)),full_pin:pin(Buffer.from(full)),source_kind:f.kind});
  }
 }
 const artifactPins=[];
 artifactPins.push(save('SOURCE_INDEX.json',{schema:'p196-terminal79-certificate-source-index-v1',status:'SOURCE_GENERATED_NOT_INVOKED',namespace:output.namespace,
  files:sourcePins,build_order:output.build_order,dependencies,source_count:sourcePins.length,prints:output.counts.prints,provenance,generator:EXPECTED.generator}));
 artifactPins.push(save('PHASE_ROWS.json',{schema:'p196-terminal79-dead-row-projection-v1',provenance,phases:output.phases,live65:output.live65,counts:output.counts}));
 artifactPins.push(save('PARTITIONS.json',{schema:'p196-terminal79-finite-partitions-v1',parts:output.partitions,groups:output.groups,coverage_cells:output.coverage_cells},false));
 artifactPins.push(save('DEAD_OBLIGATIONS.json',{schema:'p196-terminal79-complete-dead-successor-projection-v1',provenance,records:output.dead_obligations},false));
 artifactPins.push(save('SAVED_RECORD_COMPARISON.json',{schema:'p196-terminal79-author-saved-record-comparison-v1',status:'STATIC_INDEX_FIELD_EQUATIONS_ONLY',
  checks:output.saved_record_checks,check_count:output.saved_record_checks.length,query_calls:0,transition_arithmetic_calls:0,Lean_invocations:0},false));
 artifactPins.push(save('DECLARATIONS.json',{schema:'p196-terminal79-complete-generated-declarations-v1',count:declarations.length,records:declarations},false));
 const publicKinds=new Set(['dead_phase_tree','live_initial_tree','dead_step','complete_initial_cover','aggregate','actual_consumer']);
 const publicRecords=declarations.filter(d=>publicKinds.has(d.source_kind));
 artifactPins.push(save('PUBLIC_API.json',{schema:'p196-terminal79-complete-public-api-v1',namespace:output.namespace,count:publicRecords.length,records:publicRecords,
  complete_all_declarations:artifactPins.find(x=>x.path==='DECLARATIONS.json'),source_status:'NOT_INVOKED'}));
 artifactPins.push(save('IMPORTS_AND_PRINTS.json',{schema:'p196-terminal79-generated-source-import-print-map-v1',namespace:output.namespace,
  files:sourcePins,build_order:output.build_order,dependencies,inherited_graph:{git_blob:'138f777464b1e7aaf2bbb97c91e59647499d80a4',bytes:42198,sha256:'f187c3a7bc5d182867450899297feddc02777b16a7946c79ee242a1ab3079f0a'},
  qualification:'Physical module names are distinct from the shared declaration namespace. Existing original statuses and Native103 UNKNOWN/current Native65 outcome uncertainty remain inherited.'}));
 artifactPins.push(save('PAPER_CROSSCHECK.json',output.paper_crosscheck));
 const receipt={schema:'p196-terminal79-original-text-generation-receipt-v1',status:'COMPLETE_SOURCE_TEXT_ONLY_NOT_INVOKED',generator:EXPECTED.generator,
  materializer:pin(fs.readFileSync(__filename)),provenance,elapsed_generation_ms:elapsed,counts:output.counts,complete_declarations:declarations.length,
  complete_public_api:publicRecords.length,static_saved_checks:output.saved_record_checks.length,artifacts:artifactPins,
  text_generator_invocations:1,new_query_invocations:0,transition_arithmetic_calls:0,Lean_invocations:0,
  qualification:output.qualification};
 const rp=save('SOURCE_GENERATION_RECEIPT.json',receipt);
 process.stdout.write(JSON.stringify({status:receipt.status,counts:output.counts,declarations:declarations.length,public_api:publicRecords.length,
  static_saved_checks:output.saved_record_checks.length,source_index:artifactPins[0],public_api_pin:artifactPins.find(x=>x.path==='PUBLIC_API.json'),receipt:rp,
  paper_crosscheck_matches:output.paper_crosscheck.all_proposed_rows_match})+'\n');
}catch(error){
 const failure={schema:'p196-terminal79-text-generation-failure-v1',generator_entered:entered,generator_returned:returned,message:String(error.message),stack:String(error.stack),
  query_invocations:0,Lean_invocations:0,qualification:'Only saved-file validation and source text generation were attempted. Exact failure and partial files are retained.'};
 try{save('SOURCE_GENERATION_FAILURE.json',failure);}catch(second){process.stderr.write(String(second.stack)+'\n');}
 process.stderr.write(JSON.stringify(failure)+'\n');process.exitCode=1;
}
