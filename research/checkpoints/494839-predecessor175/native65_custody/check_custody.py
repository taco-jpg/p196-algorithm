function auditNative65Custody(x) {
 const canonical=v=>v===null||typeof v!=='object'?JSON.stringify(v):Array.isArray(v)?'['+v.map(canonical).join(',')+']':'{'+Object.keys(v).sort().map(k=>JSON.stringify(k)+':'+canonical(v[k])).join(',')+'}';
 const same=(a,b)=>canonical(a)===canonical(b), checks=[];
 function ok(name,value,detail=null){checks.push({name,pass:!!value,detail});if(!value)throw Error(name);}
 const H=x.handoff.value,B=x.boundary.value,I=x.index.value,L=x.locators.value;
 const api=new Map(x.api_reads.map(a=>[a.name,a])), text=new Map(x.texts.map(a=>[a.path,a]));
 const get=p=>text.get(p).value;
 const C=api.get('commit').value,P=api.get('parent_commit').value,T=api.get('owned_recursive').value;
 ok('commit_identity',C.sha===H.commit&&C.tree.sha===H.tree&&C.parents.length===1&&C.parents[0].sha===H.sole_parent);
 ok('parent_identity',P.sha===H.sole_parent&&P.tree.sha===B.parent_tree);
 ok('immutable_context',B.commit===H.commit&&B.tree===H.tree&&B.sole_parent===H.sole_parent&&B.owned_prefix===H.owned_prefix&&B.owned_tree===H.owned_tree);
 const segments=H.owned_prefix.split('/');
 ok('three_owned_ancestors',segments.length===3&&B.ancestor_checks.length===3);
 for(let j=0;j<3;j++){
   const declared=B.ancestor_checks[j],before=api.get('ancestor_'+j+'_before').value,after=api.get('ancestor_'+j+'_after').value;
   ok('ancestor_pin_'+j,before.sha===declared.before&&after.sha===declared.after&&!before.truncated&&!after.truncated);
   ok('ancestor_segment_'+j,declared.changed_segment===segments[j]);
   const a=before.tree.filter(e=>e.path!==segments[j]),b=after.tree.filter(e=>e.path!==segments[j]);
   ok('outside_siblings_whole_'+j,same(a,b),{before:before.sha,after:after.sha,outside_entries:a.length});
   const old=before.tree.find(e=>e.path===segments[j]),cur=after.tree.find(e=>e.path===segments[j]);
   ok('changed_segment_tree_'+j,cur&&cur.type==='tree');
   if(j<2)ok('ancestor_chain_'+j,old&&old.type==='tree'&&old.sha===B.ancestor_checks[j+1].before&&cur.sha===B.ancestor_checks[j+1].after);
   else ok('fresh_prefix_addition',!old&&cur.sha===H.owned_tree);
 }
 ok('top_ancestor_roots',B.ancestor_checks[0].before===P.tree.sha&&B.ancestor_checks[0].after===C.tree.sha);
 ok('owned_tree_complete',T.sha===H.owned_tree&&T.truncated===false);
 const leaves=T.tree.filter(e=>e.type==='blob'),trees=T.tree.filter(e=>e.type==='tree');
 ok('owned_tree_types',leaves.length+trees.length===T.tree.length);
 ok('owned_459_leaves',leaves.length===459&&H.owned_leaves===459&&B.owned_leaves===459);
 const expected=new Map(I.files.map(e=>[e.path,e]));
 ok('index458_unique',expected.size===458&&I.files.length===458);
 expected.set('INDEX.json',{path:'INDEX.json',...x.index.pin});
 const observed=new Map(leaves.map(e=>[e.path,e]));
 ok('exact_owned_path_set',same([...expected.keys()].sort(),[...observed.keys()].sort()));
 const recorded=new Map(B.all_owned_leaves.map(e=>[e.path,e]));
 for(const [path,p] of expected){
   const a=observed.get(path),b=recorded.get(path);
   ok('actual_leaf:'+path,a&&a.mode==='100644'&&a.sha===p.git_blob&&a.size===p.bytes,{path,git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
   ok('retained_boundary_leaf:'+path,b&&b.mode==='100644'&&b.type==='blob'&&b.git_blob===p.git_blob&&b.bytes===p.bytes&&b.sha256===p.sha256);
 }
 ok('exact_additions_only',same(B.exact_changes,{added:459,modified:0,deleted:0,renamed:0,proof:B.exact_changes.proof}));
 ok('named_ref_absent_observation',x.ref_observation.isError===true&&x.ref_observation.structuredContent.error_code==='NOT_FOUND'&&x.ref_observation.structuredContent.error_data.status==='404');
 const manifest=get('MANIFEST.json'),mapping=get('MEMBER_CUSTODY.json'),headers=get('archive/MEMBERS.headers.json'),members=get('archive/MEMBERS.original.json');
 const A=get('verification/AUTHENTICATION.json'),R=get('members/p196-terminal53-65-source-evidence/RESULT.json'),S=get('members/p196-terminal53-65-source-evidence/RESTORATION.original.json');
 const sourceInputs=get('members/p196-terminal53-65-source-evidence/INPUTS.original.json'),tool=get('members/p196-terminal53-65-source-evidence/TOOLCHAIN.json');
 const fixture=get('members/p196-terminal53-65-source-fixtures/RESULT.json'),foundation=get('members/p196-terminal53-65-source-evidence/FOUNDATION_RESTORATION.json'),research=get('members/p196-terminal53-65-source-evidence/RESEARCH_RESTORATION.json');
 const transport=get('outer_stdout/TRANSPORT.json'),history=get('ACQUISITION_HISTORY.json');
 ok('manifest457',manifest.files.length===457);
 const manifestSet=new Map(manifest.files.map(e=>[e.path,e]));manifestSet.set('MANIFEST.json',{path:'MANIFEST.json',...text.get('MANIFEST.json').pin});
 ok('manifest_to_index_paths',same([...manifestSet.keys()].sort(),I.files.map(e=>e.path).sort()));
 for(const f of I.files){const m=manifestSet.get(f.path);ok('manifest_pin:'+f.path,m&&m.git_blob===f.git_blob&&m.bytes===f.bytes&&m.sha256===f.sha256);}
 for(const r of B.full_committed_readbacks){const leaf=expected.get(r.path);ok('retained_readback_record:'+r.path,r.commit===H.commit&&leaf&&r.pin.git_blob===leaf.git_blob&&r.pin.bytes===leaf.bytes&&r.pin.sha256===leaf.sha256&&r.status==='COMPLETE_COMMITTED_BYTES_VERIFIED');}
 const textRecords=B.full_committed_readbacks.filter(r=>r.encoding==='utf-8');
 ok('all25_principal_texts_fully_read',x.texts.length===25&&same(x.texts.map(r=>r.path).sort(),textRecords.map(r=>r.path).sort()));
 for(const r of x.texts)ok('independent_whole_text:'+r.path,r.independent_readback===true&&same(r.pin,textRecords.find(z=>z.path===r.path).pin));
 const originalMap=new Map(mapping.members.map(m=>[m.original.path,m])),headerMap=new Map(headers.members.map(m=>[m.path,m]));
 ok('original405_unique',mapping.members.length===405&&originalMap.size===405&&members.members.length===405&&headers.members.length===405&&headerMap.size===405);
 ok('complete_original_byte_inventory',same(mapping.members.map(m=>m.original),members.members));
 const objectMap=new Map(L.objects.map(o=>[o.module,o])),kindCounts={};
 for(const m of mapping.members){
   const p=m.original,r=m.retention,h=headerMap.get(p.path);
   ok('original_member_header:'+p.path,h&&h.bytes===p.bytes&&h.crc32===p.crc32&&h.header_offset===p.original_header_offset&&(h.mode&61440)===32768);
   ok('safe_relative_member:'+p.path,!p.path.startsWith('/')&&!p.path.split('/').includes('..'));
   kindCounts[r.kind]=(kindCounts[r.kind]||0)+1;
   if(r.kind==='exact_utf8_git_blob'){
     const e=expected.get(r.path);
     ok('text_member_tree_binding:'+p.path,e&&r.path==='members/'+p.path&&r.pin.git_blob===p.git_blob&&r.pin.bytes===p.bytes&&r.pin.sha256===p.sha256&&e.git_blob===p.git_blob&&e.bytes===p.bytes&&e.sha256===p.sha256);
   }else if(r.kind==='bounded_gzip_original_bytes'){
     const o=objectMap.get(r.module),e=expected.get(r.path),env=expected.get(r.envelope_path);
     ok('raw_member_metadata_binding:'+p.path,o&&r.raw.git_blob===p.git_blob&&r.raw.bytes===p.bytes&&r.raw.sha256===p.sha256&&same(r.raw,o.raw_object)&&same(r.compressed,o.compressed)&&same(r.envelope,o.envelope));
     ok('raw_transport_tree_binding:'+p.path,e&&e.git_blob===r.compressed.git_blob&&e.bytes===r.compressed.bytes&&e.sha256===r.compressed.sha256&&env&&env.git_blob===r.envelope.git_blob&&env.bytes===r.envelope.bytes&&env.sha256===r.envelope.sha256);
     ok('raw_member_pair:'+p.path,o.raw_original_member_paths.includes(p.path)&&same(r.authentication,H.authentication)&&r.verification_status==='ORIGINAL_RAW_IDENTITY_ALREADY_VERIFIED');
   }else if(r.kind==='ordered_base64_gzip_original_bytes'){
     ok('outer_log_original_identity',p.path===transport.original_member&&same(r.raw,transport.original)&&same(r.compressed,transport.compressed)&&same(r.manifest,text.get('outer_stdout/TRANSPORT.json').pin));
   }else ok('known_retention_kind',false,r.kind);
 }
 ok('retention_partition',same(kindCounts,{exact_utf8_git_blob:368,ordered_base64_gzip_original_bytes:1,bounded_gzip_original_bytes:36}));
 ok('mapping_count_declarations',same(kindCounts,mapping.counts)&&same(kindCounts,manifest.member_counts));
 ok('all_original_member_bytes',members.members.reduce((n,m)=>n+m.bytes,0)===members.total_bytes&&members.total_bytes===headers.total_uncompressed_bytes);
 let offset=0;for(const part of transport.parts){const e=expected.get('outer_stdout/'+part.path);ok('outer_transport_part:'+part.path,e&&part.base64_offset===offset&&e.git_blob===part.git_blob&&e.bytes===part.bytes&&e.sha256===part.sha256);offset+=part.bytes;}
 ok('outer_transport42',transport.parts.length===42&&B.outer_original_stdout.parts===42&&transport.original.bytes===19341220);
 ok('outer_base64_length_metadata',offset===4*Math.ceil(transport.compressed.bytes/3));
 ok('original_run_identity',A.run_id===52017555127&&A.job_id===160834030576&&A.attempt===1&&A.head_sha===H.head_sha&&R.activation.commit===H.head_sha&&R.activation.run_id===String(H.run_id)&&R.activation.run_attempt===1);
 ok('result_auth_pins',same(A.result,H.result)&&same(A.restoration,text.get('members/p196-terminal53-65-source-evidence/RESTORATION.original.json').pin)&&same(A.inputs,text.get('members/p196-terminal53-65-source-evidence/INPUTS.original.json').pin));
 ok('whole_original_toolchain',same(tool,R.toolchain)&&same(A.official_toolchain,text.get('members/p196-terminal53-65-source-evidence/TOOLCHAIN.json').pin));
 ok('whole_original_foundation',same(foundation,R.foundation)&&same(foundation.selected,S.foundation_bundle.selected)&&foundation.selected.length===50);
 ok('original_5_research_count',research.restored.length===5&&S.original_objects.length===5&&research.source_compiles===0&&research.proof_replays===0&&research.canonical_acceptance===false);
 for(const a of research.restored){const old=S.original_objects.find(z=>z.module===a.module);ok('whole_original_research_qualification:'+a.module,old&&same(a.source,old.source)&&same(a.object,old.object)&&a.qualification===old.qualification&&a.new_compile===false);}
 ok('old55_qualifications_preserved',R.restored_original_count===55&&A.original_55_import_qualifications_preserved===true&&H.old_55_original_qualifications_preserved===true);
 ok('prior_UNKNOWN_not_reclassified',same(A.prior_native103_unknown_preserved,R.prior_native103_unknown)&&same(R.prior_native103_unknown,S.prior_native103_unknown)&&R.prior_native103_unknown.original_outcome==='UNKNOWN'&&R.prior_native103_unknown.original_outcome_reclassified===false);
 ok('original_fixture35',fixture.status==='PASS'&&fixture.tests_run===35&&fixture.required_tests===35&&fixture.errors.length===0&&fixture.failures.length===0&&fixture.skipped.length===0&&same(fixture.controller,sourceInputs.controller)&&same(fixture.tests,sourceInputs.tests));
 const originalSubjects=new Map(S.subjects.map(r=>[r.module,r])),resultSubjects=new Map(R.subjects.map(r=>[r.module,r]));
 ok('original65_order',same(S.subjects.map(r=>r.module),R.subjects.map(r=>r.module)));
 const partition={passed:[],failed:[],blocked:[]};let invocations=0;
 const additional=new Map(x.additional_texts.map(r=>[r.pin.git_blob,r]));
 const readByPath=p=>{const spec=x.additional_wants.find(r=>r.path===p);return spec?additional.get(spec.pin.git_blob):undefined;};
 ok('additional71_paths57_blobs',x.additional_wants.length===71&&x.additional_texts.length===57);
 for(const want of x.additional_wants){const read=additional.get(want.pin.git_blob),e=expected.get(want.path);ok('additional_committed_readback:'+want.path,read&&same(read.pin,want.pin)&&e&&e.git_blob===want.pin.git_blob&&e.bytes===want.pin.bytes&&e.sha256===want.pin.sha256);}
 for(const r of R.subjects){
   const s=originalSubjects.get(r.module);
   ok('original_subject_source:'+r.module,s&&r.source_git_blob===s.source.git_blob&&r.prior_status===s.prior_status);
   if(r.status==='BLOCKED_BY_FAILED_SUBJECT'){partition.blocked.push(r.module);ok('blocked_never_invoked:'+r.module,!Object.hasOwn(r,'execution')&&!Object.hasOwn(r,'object'));}
   else{
     invocations++;const p=readByPath('members/p196-terminal53-65-source-evidence/subjects/'+r.module+'/PROCESS.json').value;
     ok('whole_original_process:'+r.module,same(p,r.execution));
     ok('original_process_cost_and_limits:'+r.module,Number.isFinite(p.elapsed_seconds)&&p.elapsed_seconds>=0&&Number.isFinite(p.user_seconds)&&p.user_seconds>=0&&Number.isFinite(p.system_seconds)&&p.system_seconds>=0&&p.peak_rss_kib>=0&&p.wall_limit_seconds===1200&&p.address_space_limit_bytes===6442450944&&p.command[1]==='-j1');
     if(r.status==='OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS'){partition.passed.push(r.module);ok('passed_process:'+r.module,p.returncode===0&&p.termination===null&&same(r.object,r.retained_original_object));}
     else{partition.failed.push(r.module);ok('failed_process_not_adopted:'+r.module,r.status==='OFFICIAL_COMPILE_FAILED'&&p.returncode!==0&&!Object.hasOwn(r,'object'));}
   }
 }
 ok('18_33_14_51_partition',partition.passed.length===18&&partition.failed.length===33&&partition.blocked.length===14&&invocations===51&&R.native_invocations===51);
 const authMap=new Map(A.successful_originals.map(r=>[r.module,r]));
 ok('success_sets_exact',same([...authMap.keys()].sort(),partition.passed.slice().sort())&&same([...objectMap.keys()].sort(),partition.passed.slice().sort())&&same(R.successful_subjects.slice().sort(),partition.passed.slice().sort()));
 let rawBytes=0,gzipBytes=0,prints=0;
 for(const [module,o] of objectMap){
   const a=authMap.get(module),r=resultSubjects.get(module),s=originalSubjects.get(module);
   const originalFields=Object.fromEntries(Object.keys(a).map(k=>[k,o[k]]));
   ok('whole_locator_auth_record:'+module,same(originalFields,a));
   ok('original_success_source_cost_axioms:'+module,same(a.source,r.source)&&same(a.execution,r.execution)&&same(a.raw_object,r.object)&&same(a.axioms,r.axioms)&&same(a.expected_commands,s.axiom_commands)&&a.prior_status===r.prior_status);
   ok('delegated_bounded_raw_pass:'+module,a.bounded_gzip_raw_identity==='PASS'&&o.future_installation_requirement.includes('bounded'));
   const stmt=readByPath(o.stdout_path).text,records=[];
   const pattern=/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g;
   for(const match of stmt.matchAll(pattern)){records.push({declaration:match[1],axioms:match[2]===undefined?[]:match[2].split(',').map(v=>v.trim()).filter(Boolean)});}
   ok('complete_original_axiom_text:'+module,same(records,a.axioms)&&records.length===s.axiom_commands.length&&records.every((z,j)=>z.declaration===s.axiom_commands[j]&&z.axioms.every(q=>['propext','Classical.choice','Quot.sound'].includes(q))));
   for(const [field,pinfield] of [['source_path','source'],['stdout_path','stdout'],['stderr_path','stderr'],['process_path','process_pin'],['envelope_path','envelope']]){const e=expected.get(o[field]);ok('object_locator_path:'+module+':'+field,e&&e.git_blob===o[pinfield].git_blob&&e.bytes===o[pinfield].bytes&&e.sha256===o[pinfield].sha256);}
   const compressed=expected.get(o.transport.path);
   ok('object_gzip_locator:'+module,compressed&&compressed.git_blob===o.compressed.git_blob&&compressed.bytes===o.compressed.bytes&&compressed.sha256===o.compressed.sha256&&o.transport.git_blob===o.compressed.git_blob);
   ok('two_original_raw_copies:'+module,o.raw_original_member_paths.length===2&&o.raw_original_member_paths.every(p=>originalMap.get(p).retention.module===module));
   rawBytes+=a.raw_object.bytes;gzipBytes+=a.compressed.bytes;prints+=a.axioms.length;
 }
 ok('original_object_totals',rawBytes===34431944&&gzipBytes===7737966&&prints===10);
 ok('binary_delegation18_exact',B.full_committed_readbacks.filter(r=>r.encoding==='base64').length===18&&B.original_binary_retention.new_gzip_decodes_by_boundary===0);
 const outer=readByPath('members/p196-terminal53-65-source-control/PROCESS.json');
 ok('original_outer_failure_preserved',outer.value.returncode===1&&outer.value.stdout_tee_returncode===0&&outer.value.run_id===String(H.run_id)&&same(outer.pin,A.original_outer_process)&&same(outer.value.stdout,{bytes:transport.original.bytes,sha256:transport.original.sha256}));
 const qprocess=get('verification/QUALIFICATION_PROCESS.json'),qstart=get('verification/QUALIFICATION_STARTED.json');
 ok('qualification_source_and_process',qprocess.returncode===0&&qprocess.termination===null&&same(qprocess.source,text.get('verification/qualify_originals.py').pin)&&same(qstart.source,qprocess.source)&&qprocess.Lean_invocations===0&&qprocess.network_requests===0);
 const firstLog=get('intake/FIRST_LOG_OUTCOME.json'),first=get('intake/FIRST_MATERIALIZATION_RESULT.json'),cont=get('intake/MATERIALIZATION_CONTINUATION_RESULT.json'),rel=get('intake/PARTIAL_RELOCATION.json');
 ok('first_log_unknown_unchanged',firstLog.status==='UNKNOWN_TRANSPORT_CLOSED_NO_CONTENT'&&firstLog.returned_content_bytes===0&&firstLog.automatic_retry===false&&H.first_log_status===firstLog.status);
 ok('original_ENOSPC_receipt_unchanged',first.status==='MATERIALIZATION_FAILED_PARTIAL_PRESERVED'&&first.bytes_received===87031808&&history.first_materialization.reported_bytes_received_counter===first.bytes_received&&history.first_materialization.actual_preserved_partial_bytes===85983232&&rel.pin.bytes===85983232&&rel.pin.sha256===first.partial_sha256);
 ok('same_reference_continuation',cont.file_id===first.file_id&&cont.range_start===rel.pin.bytes&&cont.preserved_partial_sha256===rel.pin.sha256&&cont.materialization_request_ordinal===2&&cont.new_original_GitHub_acquisitions===0);
 ok('whole_archive_metadata',cont.status==='EXACT_ORIGINAL_ZIP_PRESERVED'&&same(history.continuation.whole_original_archive,{git_blob:cont.git_blob,bytes:cont.bytes,sha256:cont.sha256})&&cont.bytes===101215083);
 ok('acquisition_counts_preserved',H.original_log_requests===1&&H.original_GitHub_artifact_acquisitions===1&&H.file_reference_materialization_requests===2&&history.original_job_log_requests===1&&history.original_GitHub_artifact_acquisitions===1);
 ok('no_canonical_or_replay_adoption',H.canonical_acceptance===false&&H.ledger_adoption===false&&H.new_native_invocations===0&&H.old_success_recompilations===0&&R.old_source_compiles===0&&R.old_proof_replays===0&&R.canonical_acceptance===false&&R.ledger_changed===false);
 return {schema:'p196-native65-immutable-custody-independent-comparison-v1',status:'PASS_METADATA_AND_RETAINED_TEXT_WITH_EXPLICIT_DELEGATED_BINARY_SCOPE',
   checks,check_count:checks.length,commit:H.commit,tree:H.tree,sole_parent:H.sole_parent,owned_prefix:H.owned_prefix,
   counts:{owned_leaves:leaves.length,owned_descendant_trees:trees.length,outside_ancestors:3,original_members:405,principal_text_readbacks:25,
     additional_text_paths:71,additional_unique_text_readbacks:57,original_process_records:51,original_successes:18,original_failures:33,original_blocked:14,printed_axioms:prints},
   partition,delegated_scope:{owner:'runtime_setup',authentication:H.authentication,boundary:x.boundary.pin,
     items:['18 original gzip streams and bounded raw-object identities','36 original raw member copies','405 original archive-member byte mapping','42-part outer-stdout lossless encoding and its retained part readbacks'],
     new_binary_or_transport_decodes:0,new_original_endpoint_calls:0},
   independent_scope:['Actual commit/sole parent/three ancestor trees/complete owned recursive tree','Every459 path, blob ID, byte count and file mode','25 complete principal retained texts plus71 process/axiom/control paths represented by57 unique full texts','All51 original process-cost records and18 exact original axiom outputs','Whole record joins, preserved qualifications, acquisition failures and absence observation for the proposed named ref'],
   ref_observation:x.ref_observation,actions:{source_compiles:0,query_calls:0,original_log_requests:0,original_artifact_acquisitions:0,object_binary_reads:0,binary_decodes:0,ref_mutations:0}};
}
