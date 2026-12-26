return function validateBridgeFinalEnvelope(input,H) {
 const f=input.files,checks=[],read=p=>JSON.parse(f[p]);
 const need=(name,pass,actual=null,expected=null)=>checks.push({name,pass:!!pass,actual,expected});
 const documents={plan:read('plan.json'),manifest:read('source_manifest.json'),binding:read('dependency_binding.json'),contracts:read('acceptance_contracts.json'),requirements:read('requirements.json'),inventory:read('compile_source/harness/import_inventory.json'),inputs:read('compile_source/harness/execution_inputs.json'),import_receipt:read('accepted_imports.json'),source_review:read('compile_source/independent_source_API_review.json'),source_inventory:read('source_preparation/import_inventory.json'),root_source:read('reference/root_source_api_review.json'),upgrade:read('edge_dependency_upgrade.json'),edge_repair:read('reference/edge_source_repair/independent_source_API_review.json')};
 const literalReads=[];
 for(const [path,raw]of Object.entries(input.programs))for(const [name,doc]of Object.entries(documents)){
   const pattern=new RegExp("\\b"+name+"\\['([a-zA-Z_][a-zA-Z0-9_]*)'\\]\\s*==\\s*('[^'\\n]*'|[0-9]+|True\\b|False\\b|None\\b)",'g');
   for(const match of raw.matchAll(pattern)){const key=match[1],token=match[2],value=token.startsWith("'")?token.slice(1,-1):token==='True'?true:token==='False'?false:token==='None'?null:Number(token);need('consumed literal '+path+' '+name+'.'+key,doc[key]===value,doc[key],value);literalReads.push({path,document:name,key,expected:value});}
 }
 const meta=read('metadata/preparation_boundary.json');
 need('actual Bridge source64-digit SHA',documents.plan.source_sha256.length===64&&documents.plan.source_sha256===H.identity(f['compile_source/NativeEdgeAdmissionBridge.lean.txt']).sha256);
 need('whole actual repairedEdge protections unchanged',meta.current_counts.original_edge_prior===81&&meta.current_counts.original_edge_compile_protections===82&&meta.current_counts.restored_paths===93&&meta.current_counts.compile_protections===94);
 const current=documents.requirements.destinations.find(x=>x.path==='/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/EdgeAcceptanceContinuation.lean');
 need('only repaired source at canonical Edge import path',current.sha256==='e1aee1a846b632797a150ec52a7b2bfb8c79fbd5ad8e2c9cf1e89e14c3a2f362'&&current.bytes===14846);
 need('earlier failed Edge source retained only as history',documents.requirements.destinations.filter(x=>x.sha256==='9886a7186bdd4a244b9b13efc744ee78c71cdcb355635c0d0d752fbf286ca4a3').every(x=>x.path.includes('/original_failure/')));
 return {schema:'p196-bridge-final-literal-consumer-metadata-result-v1',checks_total:checks.length,checks_pass:checks.filter(x=>x.pass).length,all_checks_pass:checks.every(x=>x.pass),checks,literal_reads:literalReads,subject_calls:0};
};