import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

// New literal selector binding only; no old validator or subject is executed.
const R='/workspace/scratch/41adaf5a294f/cache_checkout_total2_official_preparation';
const P=R+'/packet';
const raw=p=>fs.readFileSync(P+'/'+p,'utf8');
const read=p=>JSON.parse(raw(p));
const pin=x=>{const b=Buffer.isBuffer(x)?x:Buffer.from(x);return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')}};
const write=(p,x)=>{const s=typeof x==='string'?x:JSON.stringify(x,null,2)+'\n';fs.mkdirSync(path.dirname(P+'/'+p),{recursive:true});fs.writeFileSync(P+'/'+p,s);return pin(s)};
const C=read('metadata/actual_configuration.observed.json');
const prospective=read('metadata/prospective_configuration.json');
const peerSource='/workspace/scratch/41adaf5a294f/cache_trace_checkout_total2_strict_result_52021953476/packet/strict_compiled_only_peer.json';
const peerRaw=fs.readFileSync(peerSource,'utf8');
const rootRaw=raw('history/actual_strict_root_adoption.json');
const peer=JSON.parse(peerRaw),root=JSON.parse(rootRaw);
const checks=[];
const equal=(id,a,b)=>{const ok=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass:ok,observed:a,expected:b});if(!ok)throw Error(id)};
equal('independent_strict_raw_pin',pin(peerRaw),{bytes:4983,sha256:'4518e687fff298eb043f8cd6ada6efcbaaf77796f37490713c024aa353503b6c',git_blob:'9bf89ad78fd17fa6510a48e4c5657dd035f474d8'});
equal('root_strict_raw_pin',pin(rootRaw),{bytes:4561,sha256:'5b63f6a342dddf5e96e32582d55befba999e45307c76f3e52c6f2d60363f9af0',git_blob:'599094b251d54ce5311d8b74db86164c6d689d71'});
write('history/actual_strict_compiled_only_peer.json',peerRaw);
const peerCommit='d60bda63487b2866c27c1b6c47d794eeac153216';
const rootCommit='45b84cff4c752498be5677efd46b444a6ba7d15f';
const namespace=prospective.namespace,endpoints=prospective.endpoints;
const axioms=[['propext','Quot.sound'],['propext','Quot.sound'],['propext','Quot.sound'],['propext','Classical.choice','Quot.sound']];
const common=[
 [['compile_status'],'COMPILED_ONLY_OFFICIAL_PENDING'],[['strict_original_metadata_accepted'],true],
 [['module'],C.module],[['source_commit'],C.original_source],[['source_tree'],'0de33b4e1bda545f87b4b3b0a5130012e4a81efb'],
 [['run_id'],C.original_run],[['job_id'],C.original_job],[['attempt'],1],
 [['source','bytes'],C.source_bytes],[['source','sha256'],C.source_sha256],[['source','git_blob'],'93dbe7c5239e0651fb818ee9e87e5d7e4648dc53'],
 [['object','bytes'],C.object_bytes],[['object','sha256'],C.object_sha256],[['object','git_blob'],'6d0cfc8c016c76452e08848d71c8477ce109e7dd'],
 [['compile_receipt','bytes'],40733],[['compile_receipt','sha256'],C.receipt_sha256],[['compile_receipt','git_blob'],'41f3f7d2a01a63ce71234cac298e9d0ad52269b1'],
 [['compiler_log','bytes'],545],[['compiler_log','sha256'],'73a66736fc185ce7c951e72f6c2419a3e4348fa65fe865041edcb4aeb1fad0fb'],
 [['compiler_log','git_blob'],'a8f7c815133616b1da62847bd3d61a8d76660df4'],
 [['accepted_imports'],34],[['all_protected_inputs_unchanged'],true],[['compile_returncode'],0],
 [['timeout_seconds'],60],[['address_space_limit_bytes'],8589934592],[['lean_threads'],1],[['stack_kib'],262144],
 [['ordered_axioms'],axioms],[['decoder_invocations'],1],[['primary_invocations'],1],
 [['official_replays'],0],[['fresh_imported_axiom_audits'],0],[['old_import_compiles'],0],[['old_proof_replays'],0],
 [['full_kernel_acceptance'],false],[['P196'],'UNRESOLVED']
];
const peerExpected=[...common,
 [['schema'],'p196-cache-checkout-total2-independent-strict-compiled-only-v1'],
 [['status'],'PASS_CACHE_CHECKOUT_TOTAL2_ORIGINAL_STRICT_COMPILE_INDEPENDENT_REVIEW'],
 [['reviewed_operations_source_commit'],C.source_commit],[['original_complete_custody_commit'],C.custody_commit],
 [['total_closure'],35],[['original_protections'],90],[['protected_inputs'],91],[['warnings_fatal'],true],
 [['endpoints'],endpoints],[['new_target_compilations'],1],[['original_log_requests'],1],[['original_artifact_reads'],0],
 [['original_decoder_primary_reinvocation_closed'],true],[['same_object_official_replay_required'],true],
 [['fresh_endpoint_audits_required'],4],[['future_execution_authorized'],false]
];
const rootExpected=[...common,
 [['schema'],'p196.root.cache.checkout_total2.strict_compiled_only_adoption.v1'],
 [['status'],'PASS_ROOT_CACHE_CHECKOUT_TOTAL2_STRICT_COMPILED_ONLY_ADOPTION'],
 [['complete_custody_commit'],C.custody_commit],[['strict_peer_commit'],peerCommit],
 [['actual_primary_publication'],'5023ed1cc93512d5b8a8e0a89bee303dc71e6e87'],
 [['target_closure'],35],[['original_protected_paths'],90],[['compile_protected_paths'],91],[['warning_as_error'],true],
 [['ordered_endpoints'],endpoints],[['current_source_target_compilations'],1],[['original_requests'],1],
 [['original_decoder_primary_permanently_closed'],true],
 [['requires_same_object_kernel_and_fresh_four_endpoint_audit'],true],[['old_runtime_remains_closed'],true]
];
const consume=(name,obj,rows)=>rows.map(([p,v])=>{let x=obj;for(const k of p){if(x===null||!Object.hasOwn(x,k))throw Error(name+' missing '+p.join('.'));x=x[k]}equal(name+'.'+p.join('.'),x,v);return {path:p,equals:v}});
const peerAssertions=consume('independent',peer,peerExpected),rootAssertions=consume('Root',root,rootExpected);
const peerDescriptor={path:C.d+'/actual_strict_compiled_only_peer.json',...pin(peerRaw)};
const rootDescriptor={path:C.d+'/actual_strict_root_adoption.json',...pin(rootRaw)};
const acceptance={
 schema:'p196-native-acceptance-cache-trace-checkout-total2-actual-compile-acceptance-binding-v1',
 status:'GENUINE_ORIGINAL_STRICT_COMPILE_ACCEPTED_OFFICIAL_PENDING',
 source_commit:C.original_source,source_tree:peer.source_tree,run_id:C.original_run,job_id:C.original_job,attempt:1,
 custody_commit:C.custody_commit,source_sha256:C.source_sha256,object_sha256:C.object_sha256,object_bytes:C.object_bytes,
 compile_receipt_sha256:C.receipt_sha256,accepted_dependencies:34,closure_modules:35,
 original_log_and_decoder_closed:true,original_artifact_acquisitions:0,primary_invocations:1,
 independent_acceptance:{commit:peerCommit,descriptor:peerDescriptor,assertions:peerAssertions},
 root_adoption:{commit:rootCommit,descriptor:rootDescriptor,assertions:rootAssertions},
 compiler_history:C.compiler_history,current_source_compiler_invocations:1,prior_original_compiler_calls:1,global_target_compiler_invocations:2,
 actual_selectors_bound:true,source_only:true,execution_authorized:false,full_kernel_acceptance:false,
 actual_official_source:null,actual_official_run:null,actual_official_job:null,actual_official_receipt:null,P196:'UNRESOLVED'
};
write('actual_compile_acceptance.json',acceptance);
C.actual_strict_acceptance_bound=true;C.status='GENUINE_STRICT_BOUND_FIRST_SAME_OBJECT_OFFICIAL_SOURCE_REVIEW_PENDING';
C.strict_peer={commit:peerCommit,packet_path:'history/actual_strict_compiled_only_peer.json',...pin(peerRaw)};
C.root_adoption={commit:rootCommit,packet_path:'history/actual_strict_root_adoption.json',...pin(rootRaw)};
C.source_tree=peer.source_tree;C.original_primary_invocations=1;
C.original_artifact_metadata_status='UNREAD_NOT_NEEDED_FOR_CURRENT_SAME_OBJECT_SOURCE_GATE';
write('metadata/actual_configuration.json',C);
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
