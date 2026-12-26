import hashlib,json,pathlib,shutil

W=pathlib.Path('/workspace/scratch/494839441414')
B=W/'semantic_terminal79_finite_preparation'
O=B/'generated_attempt01'
def pin(p):
    x=p.read_bytes()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest(),'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest()}
def read(p): return json.loads(p.read_text())
def write(n,v):
    p=O/n;p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
    return pin(p)
def copy(src,dst):
    p=O/dst;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p)
def desc(n): return {'path':n,**pin(O/n)}

for n in ['generate_terminal79_certificate.js','materialize_saved_result.cjs','SECTION_ASSEMBLY.json','prepare_source_metadata.py','seal_finite_packet.py']:
    copy(B/n,'author/'+n)
for p in sorted((B/'generator_sections').glob('*')): copy(p,'author/generator_sections/'+p.name)
for n in ['SOURCE_REVIEW.json','CONTROL_REVIEW.json','COMPARISON.json']:
    copy(W/'root_terminal79_review'/n,'prior/source_control/'+n)
for n in ['REVIEW.json','COMPARISON.json','INDEX.json','HANDOFF.json','MANIFEST.json']:
    copy(W/'frontier_terminal79_data_review'/n,'prior/data_review/'+n)
for n in ['REVIEW.json','COMPARISON.json','REVIEWER_SCHEMA_CORRECTION.json','review_sources.py','history/review_before_body_schema_fix.py.txt']:
    copy(W/'root_terminal79_finite_review'/n,'peer/finite/'+n)
for n in ['ORIGINAL_INDEX.json','SUMMARY.json']:
    copy(W/'root_terminal79_result_custody'/n,'prior/original/'+n)

source=read(O/'SOURCE_INDEX.json');generation=read(O/'SOURCE_GENERATION_RECEIPT.json')
transport=read(O/'TRANSPORT_INDEX.json');pub=read(O/'SOURCE_PUBLICATION.json')
assert len(source['files'])==len(pub['files'])==126
assert all(x['remote_full_readback'] for x in pub['files'])
assert pin(O/'peer/finite/REVIEW.json')['git_blob']=='eeadeab083b34964fa4bacd4f2d94e33aed34e30'
assert pin(O/'prior/data_review/REVIEW.json')['git_blob']=='0c345584e7e24d25673ca7ea0c68c071ef3ac0c2'
logical={x['logical_path'] for x in transport['records']}
excluded=logical|{'MANIFEST.json','INDEX.json','HANDOFF.json','PUBLICATION.json','LOCAL_PACKAGE_PINS.json'}
files=[]
for p in sorted(O.rglob('*')):
    if not p.is_file():continue
    rel=p.relative_to(O).as_posix()
    if rel in excluded or rel.startswith('PUBLICATION_BATCH_'):continue
    files.append({'path':rel,**pin(p),'local_exact':True})

prep=W/'semantic_terminal79_preparation'
prior=read(prep/'INDEX.json')
assert pin(prep/'INDEX.json')['git_blob']=='827c600770a794c354c8c6995ddbcc76e581f09e'
aliases=[]
for row in prior['files']:
    aliases.append({'path':'history/query_preparation/'+row['path'],**{k:row[k] for k in ['git_blob','bytes','sha256']},'custody':'PRIOR_COMPLETE_REMOTE_FULL_READBACK_ALIAS','prior_index':'827c600770a794c354c8c6995ddbcc76e581f09e'})
for n in ['INDEX.json','HANDOFF.json','PUBLICATION.json']:
    aliases.append({'path':'history/query_preparation/'+n,**pin(prep/n),'custody':'PRIOR_COMPLETE_REMOTE_FULL_READBACK_ALIAS'})
assert len(aliases)==67
all_files=files+aliases
assert len({x['path'] for x in all_files})==len(all_files)

manifest={
 'schema':'p196-terminal65-through79-finite-complete-source-packet-v1',
 'status':'FROZEN_SOURCE_PEER_CLOSED_NATIVE_NOT_INVOKED',
 'namespace':'W20ScalarT240.Terminal65FourPrefixThrough79',
 'actual_module':'P196.W20ScalarT240.Terminal65FourPrefixThrough79Actual',
 'source_index':desc('SOURCE_INDEX.json'),'complete_public_api':desc('PUBLIC_API.json'),
 'source_publication':desc('SOURCE_PUBLICATION.json'),'source_generation':desc('SOURCE_GENERATION_RECEIPT.json'),
 'complete_called_api':desc('CALLED_API.json'),'complete_import_graph':desc('COMPLETE_IMPORT_GRAPH.json'),
 'imports_and_prints':desc('IMPORTS_AND_PRINTS.json'),'large_metadata_transport_index':desc('TRANSPORT_INDEX.json'),
 'argument':desc('ARGUMENT.md'),'paper_crosscheck':desc('PAPER_CROSSCHECK.json'),
 'independent_source_peer':desc('peer/finite/REVIEW.json'),'independent_source_comparison':desc('peer/finite/COMPARISON.json'),
 'independent_data_peer':desc('prior/data_review/REVIEW.json'),'independent_data_comparison':desc('prior/data_review/COMPARISON.json'),
 'original_source_review':desc('prior/source_control/SOURCE_REVIEW.json'),'original_control_review':desc('prior/source_control/CONTROL_REVIEW.json'),
 'original_custody_index':desc('prior/original/ORIGINAL_INDEX.json'),'original_summary':desc('prior/original/SUMMARY.json'),
 'counts':{'new_generated_sources':126,'reviewed_conditional_suppliers':2,'new_generated_declarations':1659,'new_generated_full_public_api_records':67,'new_generated_prints':1020,'parts':532,'groups':74,'fixed_cover_cells':361,'complete_initial_cover':6859,'dead_initial':6814,'live_initial':45,'unknown_initial':0,'dead_states':16868,'dead_bit_obligations':33736,'original_states':17020,'original_bit_obligations':34038,'import_graph_nodes':184,'retained_originals':55,'author_source_checks':10842,'author_saved_record_checks':198462,'independent_source_checks':14110,'independent_original_data_checks':631699},
 'source_status':'NOT_INVOKED','all_generated_source_bytes_unchanged':True,
 'lateforward_qualification':{'source':'cd707281daeeaa9b1d585d782b04f3d210141376','prior_native103_status':'UNKNOWN','native65_current_status':'ACTIVATED_INDIVIDUAL_OUTCOME_UNOBSERVED','no_acceptance_inferred':True},
 'original_provenance':generation['provenance'],
 'history':{'whole_initial_preparation_index':pin(prep/'INDEX.json'),'aliased_files':67,'preserves_initial_syntax_failure_and_inert_controls':True,'current_execution_controls_not_relabelled_as_initial':True},
 'logical_large_records':transport['records'],
 'qualification':'Six author JSON originals and the original census raw result/execution are logical byte identities resolved through their complete lossless transports, not asserted materialized raw Git blobs. Full source and data reviews do not assert native acceptance or cap existence.',
 'actions':{'text_generations':1,'new_queries':0,'transition_arithmetic_calls':0,'Lean_invocations':0,'native_cohort_changes':0,'original_acquisitions':0,'ref_actions':0}}
mp=write('MANIFEST.json',manifest)
all_files.append({'path':'MANIFEST.json',**mp,'local_exact':True})
index={'schema':'p196-terminal79-complete-physical-index-v1','status':'FROZEN_SOURCE_PEER_CLOSED_NATIVE_NOT_INVOKED','files':sorted(all_files,key=lambda x:x['path']),'count':len(all_files),'logical_files':transport['records'],'physical_vs_logical_rule':'Only files entries name physical Git blobs. Logical originals require their transport descriptors.','source_count':126,'history_aliases':67}
ip=write('INDEX.json',index)
hp=write('HANDOFF.json',{'schema':'p196-terminal79-complete-source-handoff-v1','status':manifest['status'],'manifest':{'path':'MANIFEST.json',**mp},'index':{'path':'INDEX.json',**ip},'source_index':desc('SOURCE_INDEX.json'),'public_api':desc('PUBLIC_API.json'),'actual_source':next(x for x in source['files'] if x['module'].endswith('Through79Actual')),'independent_source_peer':manifest['independent_source_peer'],'independent_source_comparison':manifest['independent_source_comparison'],'independent_data_peer':manifest['independent_data_peer'],'transport_index':manifest['large_metadata_transport_index'],'source_publication':manifest['source_publication'],'source_generation':manifest['source_generation'],'namespace':manifest['namespace'],'scope':manifest['counts'],'local_root':str(O),'qualification':manifest['qualification'],'lateforward_qualification':manifest['lateforward_qualification'],'next_consequence_source':'f818e9392254360a5918846cd008dd84e3c6b2f7','consequence_review_status':'SEPARATE_REVIEW_PENDING_NOT_INCLUDED_IN126','actions':manifest['actions']})
locals_only=[x for x in all_files if x.get('local_exact')]
locals_only += [{'path':'INDEX.json',**ip,'local_exact':True},{'path':'HANDOFF.json',**hp,'local_exact':True}]
write('LOCAL_PACKAGE_PINS.json',{'root':str(O),'files':locals_only,'aliases':aliases,'manifest':mp,'index':ip,'handoff':hp})
print(json.dumps({'manifest':mp,'index':ip,'handoff':hp,'physical_files':len(all_files),'local_publish_files':len(locals_only),'historical_aliases':len(aliases),'logical_large_files':len(logical)}))
