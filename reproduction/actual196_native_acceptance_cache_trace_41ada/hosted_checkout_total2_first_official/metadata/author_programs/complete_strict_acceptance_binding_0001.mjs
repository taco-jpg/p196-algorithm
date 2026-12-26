import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
// Continue only after the initial newline-transfer failure; prior strict selectors are retained, not replayed.
const R='/workspace/scratch/41adaf5a294f/cache_checkout_total2_official_preparation',P=R+'/packet';
const raw=p=>fs.readFileSync(P+'/'+p,'utf8');const read=p=>JSON.parse(raw(p));
const pin=x=>{const b=Buffer.isBuffer(x)?x:Buffer.from(x);return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')}};
const write=(p,x)=>{const s=typeof x==='string'?x:JSON.stringify(x,null,2)+'\n';fs.mkdirSync(path.dirname(P+'/'+p),{recursive:true});fs.writeFileSync(P+'/'+p,s);return pin(s)};
const C=read('metadata/actual_configuration.json'),acceptance=read('actual_compile_acceptance.json');
const peer=read('history/actual_strict_compiled_only_peer.json');
const peerAssertions=acceptance.independent_acceptance.assertions,rootAssertions=acceptance.root_adoption.assertions;
const peerDescriptor=acceptance.independent_acceptance.descriptor,rootDescriptor=acceptance.root_adoption.descriptor;
const peerCommit=acceptance.independent_acceptance.commit,rootCommit=acceptance.root_adoption.commit;
const checks=[];
const equal=(id,a,b)=>{const ok=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass:ok,observed:a,expected:b});if(!ok)throw Error(id)};
process.on('uncaughtException',error=>{write('validation/strict_binding_completion_failure.json',{checks,error:String(error),subject_calls:0});console.error(error);process.exitCode=1});
const seed=read('plan_seed.prospective.json');const report=read('original_compile_evidence/compiled_only_report.json');
const publishedManifestRaw=raw('original_compile_evidence/published_raw_files_manifest.json');
equal('published_manifest_exact_blob',pin(publishedManifestRaw).git_blob,'b59c06ca614fe3fb71dd520da37d20a5f935ccca');
Object.assign(seed,{status:C.status,closures:{[C.group]:report.complete_closure},
 compiled_only_result_commit:C.custody_commit,compiled_only_source_commit:C.original_source,
 compiled_only_report_sha256:pin(raw('original_compile_evidence/compiled_only_report.json')).sha256,
 independent_compiled_only_review_commit:peerCommit,independent_compiled_only_review_sha256:peerDescriptor.sha256,
 root_compiled_only_adoption_commit:rootCommit,root_compiled_only_adoption_sha256:rootDescriptor.sha256,
 original_compile_run:C.original_run,original_compile_job:C.original_job,original_compile_attempt:1,
 original_compile_artifact:null,original_compile_archive_sha256:null,original_compile_archive_downloaded:false,
 original_evidence_custody:{commit:C.custody_commit,prefix:'reproduction/actual196_native_acceptance_cache_trace_41ada/original_checkout_total2_compile_52021953476/complete_custody',owned_tree:'a981c2c47e560f3fa69f6219145f2af387cd0182'},
 original_compile_custody_manifest_sha256:pin(publishedManifestRaw).sha256,
 original_stdout_sha256:'a6272589d6472ed2ae5c6656da272d8bf3ab79859c0cb1174f225a45414f9dd0',
 original_runtime_ready_sha256:C.ready_sha256,current_source_compiler_invocations:1,global_target_compiler_invocations:2,
 prior_original_compiler_calls:1,compiler_history:C.compiler_history,actual_strict_acceptance_bound:true,
 independent_support_package_complete:true,historical_unpublished_support_bodies_unavailable:null,
 original_catalogue_failure_preserved:true,original_catalogue_status_is_not_proof_acceptance:true});
Object.assign(seed.modules[0],{object_sha256:C.object_sha256,object_bytes:C.object_bytes,compile_receipt_sha256:C.receipt_sha256,compile_log_sha256:peer.compiler_log.sha256});
const old=read('original_hosted_compile_source/plan.json');
seed.compiler_sha256=old.runtime.compiler_sha256;seed.checker_sha256=old.runtime.checker_sha256;
write('plan_seed.json',seed);
const sourceAliasRows=read('metadata/observed_original_0001/raw_aliases.json').files;
const tree=read('metadata/observed_original_0001/published_complete_custody_tree.json');
const treeRows=Object.fromEntries(tree.tree.filter(x=>x.type==='blob').map(x=>[x.path,x]));
const aliases=sourceAliasRows.map(x=>{
 const t=treeRows[x.root_materialized_path];
 equal('published_original_path.'+x.root_materialized_path,!!t,true);
 equal('published_original_identity.'+x.root_materialized_path,{git_blob:t.sha,bytes:t.size},{git_blob:x.git_blob,bytes:x.bytes});
 return {...x,published_path:x.root_materialized_path,published_git_blob_existence:'Exact commit-bound complete-custody tree and retained raw bytes'};
});
write('metadata/final_original_raw_aliases.json',{schema:'p196-cache-official-final-original-aliases-v1',custody_commit:C.custody_commit,files:aliases,original_log_body_reacquired:false,old_raw_aliases_preserved:true});
for(const [name,src] of [['primary_result.json','primary_result.json'],['primary_report.json','primary_report.json'],['primary_invocation.json','primary_invocation.json']]){
 const p='/workspace/scratch/41adaf5a294f/cache_trace_checkout_total2_strict_result_52021953476/packet/input/'+src;
 write('history/actual_primary/'+name,fs.readFileSync(p,'utf8'));
}
write('validation/new_strict_selector_binding.json',{schema:'p196-cache-official-new-strict-consumer-comparisons-v1',checks,passed:checks.length,failed:0,independent_selector_count:peerAssertions.length,Root_selector_count:rootAssertions.length,prior_primary_500_replayed:false,prior_peer_53_replayed:false,subject_calls:0,original_calls:0,decoder_calls:0,primary_calls:0,proof_calls:0});
write('metadata/strict_binding_handoff.json',{schema:'p196-cache-official-new-strict-binding-handoff-v1',status:C.status,acceptance:pin(raw('actual_compile_acceptance.json')),configuration:pin(raw('metadata/actual_configuration.json')),plan_seed:pin(raw('plan_seed.json')),peer:C.strict_peer,Root:C.root_adoption,compiler_history:C.compiler_history,selector_counts:{independent:peerAssertions.length,Root:rootAssertions.length},new_comparisons:checks.length,final_official_review:null,source_only:true,execution_authorized:false});
console.log(JSON.stringify({status:C.status,checks:checks.length,peer_selectors:peerAssertions.length,Root_selectors:rootAssertions.length,source:pin(raw('actual_compile_acceptance.json')),compiler_history:[1,0,1],subject_calls:0}));
