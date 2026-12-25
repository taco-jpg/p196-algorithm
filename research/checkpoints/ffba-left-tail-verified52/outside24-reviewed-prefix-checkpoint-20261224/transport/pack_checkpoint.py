from pathlib import Path
import hashlib, json, re, zipfile

P = Path('/workspace/scratch/ffba608bf883/provenance')
OUT = Path('/tmp/p196_outside24_reviewed_prefix_checkpoint')
PACK = OUT / 'packet'
GIT_PREFIX = 'research/checkpoints/ffba-left-tail-verified52/outside24-reviewed-prefix-checkpoint-20261224'
OUT.mkdir(exist_ok=True)
PACK.mkdir(exist_ok=True)
def sha(b): return hashlib.sha256(b).hexdigest()
def js(x): return (json.dumps(x, indent=2, sort_keys=True, ensure_ascii=False)+'\n').encode()
files = {}
origins = {}
def add(name, data, origin):
    data.decode('utf-8')
    assert len(data) < 2000000, name
    assert name not in files or files[name] == data, name
    files[name] = data
    origins[name] = str(origin)
def add_file(name, path):
    path = Path(path)
    assert path.is_file(), str(path)
    add(name, path.read_bytes(), path)
def add_tree(label, path):
    path = Path(path)
    assert path.is_dir(), str(path)
    for f in sorted(path.rglob('*')):
        if f.is_file() and f.suffix in ('.lean','.json','.txt','.diff','.log','.py','.md'):
            add_file(label+'/'+f.relative_to(path).as_posix(), f)

source_specs = [
 ('0953893f4f62c8b2782c157c3c37cb0b0c36338bfeba6d71790209aff38c7265',P/'phase8_reverse_head_candidate/RootEightPhaseEightReverseHead.lean'),
 ('c001d0f5bdbeafcdf2011823260bb0cb1355400b75b187f07aa9a72909a0bba4',P/'phase10_eleven_prefix_candidate/RootEightPhaseTenFourteenPrefix.lean'),
 ('8850ce49cfc44db688b189aa017b7c057c84cd3fed381f2f1ee512792709c22d',P/'phase10_eleven_prefix_candidate/RootEightPhaseTenFourteenPhysical.lean'),
 ('01035bffdabe354d2dff941f8967e02eb8a5833dfbe48d3d6fde29f979ecef7d',P/'j18_twelve_prefix_candidate/RootEightClosingSixEighteenTwelvePrefix.lean'),
 ('4cf0297a465653a34eed698c6f0387eb86fadd4b33e2051790acd4c10ebfe313',P/'j17_twelve_ports_candidate/RootEightPhaseTenTwelvePorts.lean'),
 ('09f35fa2641d810a9859e8619db875774f99c9471b9a39c562c50c2a36d6c3e6',P/'j17_twelve_ports_candidate/RootEightClosingSeventeenEighteenTwelvePrefix.lean'),
 ('07d9c2d0c7fdb28e59ff6a4b9cbfd1c86e432e974c44179d3daee0ff0678b87a',Path('/tmp/p196_ffba_phase12_preventive_repair/RootEightPhaseTwelvePrefix.lean')),
 ('e287c10800a2315ee62343a1ea27f8fbf59322c25b89cc90149d52ad263477bb',P/'phase12_thirteen_prefix_candidate/RootEightPhaseTwelvePhysical.lean'),
 ('8499f20eca37ee94494cf6a82b8d6d7cad33aa658ec4b2fea449babb296128d8',Path('/tmp/p196_shared_late_prefix_head_candidate/RootEightLatePrefixHeadExclusion.lean')),
 ('5b2c31a88c1f8ca444006a98c75cb2b46e86479e1304d79f91ccd6f518900f69',Path('/tmp/p196_ffba_phase12_head_pullback/RootEightPhaseTwelveHeadPullback.lean')),
]
sources = []
for expected,path in source_specs:
    b = path.read_bytes()
    assert sha(b) == expected, str(path)
    text = b.decode('utf-8')
    module = 'P196.UniformCapLeftTailDynamics.'+path.stem
    name = 'current_sources/'+module.replace('.','/')+'.lean'
    add(name,b,path)
    endpoints = re.findall(r'^#print\s+axioms\s+(\S+)\s*$',text,re.M)
    assert endpoints, module
    sources.append({'module':module,'path':name,'source_sha256':expected,'source_utf8_bytes':len(b),'imports':re.findall(r'^import\s+(\S+)\s*$',text,re.M),'endpoints':endpoints,'status':'SOURCE_ONLY_UNCOMPILED'})
assert len(sources)==10
assert sum(len(x['endpoints']) for x in sources)==15
add('current_source_registry.json',js({'schema':'p196-outside24-reviewed-prefix-current-sources/v1','status':'SOURCE_ONLY_UNCOMPILED','module_count':10,'endpoint_count':15,'sources':sources}),'generated exact selected-source index; no proof run')

author_dirs = {
 'head0953':P/'phase8_reverse_head_candidate',
 'phase10_c001_8850':P/'phase10_eleven_prefix_candidate',
 'j18_0103':P/'j18_twelve_prefix_candidate',
 'j17_4cf0_09f3':P/'j17_twelve_ports_candidate',
 'phase12_original_cbb1_e287':P/'phase12_thirteen_prefix_candidate',
 'phase12_preventive_07d9':Path('/tmp/p196_ffba_phase12_preventive_repair'),
 'head_exclusions_8499':Path('/tmp/p196_shared_late_prefix_head_candidate'),
 'phase12_head_5b2':Path('/tmp/p196_ffba_phase12_head_pullback'),
}
review_dirs = {
 'head0953_c882':P/'phase8_reverse_head_static_review_0953893f',
 'phase10_j18_47c9':P/'phase10_j18_twelve_static_review_c001_8850_0103',
 'j17_4cf0_09f3':P/'j17_twelve_ports_static_review_4cf0_09f3',
 'phase12_original29c_erratum_a327':Path('/tmp/p196_phase12_thirteen_static_review_cbb1d59d_e287c108'),
 'phase12_head9b1b_delta_cb6d':Path('/tmp/p196_phase12_head_pullback_static_review_5b2c31a8'),
 'head8499_31be':Path('/tmp/p196_shared_late_prefix_head_static_review_8499f20e'),
}
for label,path in author_dirs.items(): add_tree('original_author_packets/'+label,path)
for label,path in review_dirs.items(): add_tree('independent_reviews/'+label,path)
add_file('locators/accepted15_library_preservation_receipt.json',P/'completion23_terminal_51701830893/library_preservation_receipt.json')
add_file('locators/accepted352_publication_binding.json',P/'accepted352_intake_preparation/publication_binding.json')
add_file('locators/frozen_completion24_publication_binding.json',P/'completion24_source_preparation/publication_binding.json')
state=Path('/tmp/p196_ffba_continuation_state.json').read_bytes()
assert sha(state)=='e7a8cfa64a7bc269be2d79c0ae4c1009643317d98e825f3a3a2f1234e5201a9c'
add('preactivation_snapshot/p196_ffba_continuation_state.json',state,'/tmp/p196_ffba_continuation_state.json; preactivation snapshot only')
add('preactivation_snapshot/STATUS.json',js({'status':'PREACTIVATION_SNAPSHOT_NOT_A_CURRENT_RUN_OR_ACCEPTANCE_RECORD','sha256':sha(state),'source_packet_outside_completion24':True,'source24_scope':{'modules':26,'endpoints':62},'actual_run':None,'actual_job':None,'actual_artifact':None}),'generated scope annotation')
locators={
 'schema':'p196-outside24-reviewed-prefix-locators/v1','status':'SOURCE_ONLY_UNCOMPILED',
 'accepted15_library':{'library_file_id':'libfile_f115097dd06c81918c6ced7acf90241f','file_id':'file_00000000af9891f59861c3ab188f5fcb','filename':'P196_Completion23_Accepted15_51701830893.zip','bytes':15269663,'sha256':'7ea660a7d3f9988c65eb31e081b5724433e6926c29839b16f6933f58b9daaa4e'},
 'accepted352_git':{'repository':'taco-jpg/p196-algorithm','commit':'a60a30e26f50216d2190395a869e7c9fc82a8f82','tree':'1e7fbe29b918012c237e514b9677054064e9fc39','prefix':'research/checkpoints/ffba-left-tail-verified52/accepted352-intake-controls-20261224','core_sha256':'bf74f3f68e72b78098d356a1d29288ca2ca94ff83902f8f65c540a2f4ebfa405','publication_binding_sha256':'397365ecfdae8d0e679909f6aff3e71ca2f7a2e893d88b2159918a1d766283e5'},
 'frozen_completion24_source':{'commit':'0199296cb3cab764de58462bca6678873c319412','tree':'5a6c1a3f25450301c3ed171f548f0efe589a7883','prefix':'research/checkpoints/ffba-left-tail-verified52/completion24-source-20261224','modules':26,'endpoints':62,'publication_binding_sha256':'acb4832fb1d57ac60f7c9a8169b189a7b4420b01b38913ddc0e4ec634602cd78'},
 'proof_calls':0,'accepted_object_copies':0,'new_acceptance_credit':0,
 'current_phase12_source':'07d9c2d0c7fdb28e59ff6a4b9cbfd1c86e432e974c44179d3daee0ff0678b87a',
 'phase12_history':'Original cbb1 source and original 29c review are preserved verbatim. Erratum a327 identifies the known sibling by_contra tactic risk. Corrected 07d9 and independent cb6d delta review are separate. No cbb1 native failure is claimed.',
 'dependency_boundary':'Exact original manifests and reviews retain their historical statuses. Current source index is authoritative for these ten uncompiled sources. Accepted352 and selected26/62 Completion24 dependencies are referenced separately; no objects are copied.',
}
add('LOCATORS.json',js(locators),'generated exact known immutable locators')
add('SCOPE.md',b'# Outside24 reviewed prefix checkpoint\n\nStatus: SOURCE_ONLY_UNCOMPILED.\n\nThis checkpoint preserves ten current source modules and fifteen proposed endpoint audits, exact original author metadata, independent static reviews, and the phase12 preventive tactic-repair history. No compiler, official checker, full intake, numeric/cap query, accepted proof rerun, or object duplication was performed to create it.\n\nOriginal historical status fields remain unchanged. Static review is not theorem acceptance. The continuation-state file is explicitly a preactivation snapshot; it does not establish any subsequent run or result. The frozen Completion24 source packet remains distinct.\n\nFuture additions should replace this same Library item with an explicit version reason and expected current version, preserving this version and its exact inventory. No Git reference is changed by this packet.\n','generated checkpoint scope')
add_file('transport/pack_checkpoint.py',Path(__file__))

rows=[]
for name,b in sorted(files.items()):
    rows.append({'path':name,'bytes':len(b),'sha256':sha(b),'git_blob_sha':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'source_origin':origins[name]})
manifest={'schema':'p196-outside24-reviewed-prefix-checkpoint/v1','status':'SOURCE_ONLY_UNCOMPILED','current_modules':10,'current_endpoint_audits':15,'payload_file_count':len(rows),'payload_utf8_bytes':sum(x['bytes'] for x in rows),'manifest_self_excluded':True,'files':rows,'original_artifact_downloads':0,'compiler_calls':0,'checker_calls':0,'intake_calls':0,'numeric_or_cap_queries':0,'object_files_copied':0,'new_acceptance_credit':0}
add('CHECKPOINT_MANIFEST.json',js(manifest),'generated lossless file inventory')
for name,b in sorted(files.items()):
    p=PACK/name;p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists(): assert p.read_bytes()==b,name
    else:p.write_bytes(b)
assert not any(p.suffix in ('.olean','.ilean','.so','.a') for p in PACK.rglob('*'))

zip_path=OUT/'P196_Outside24_Reviewed_Prefix_Source_Checkpoint.zip'
assert not zip_path.exists(),'Do not duplicate a previously created archive without inspecting its result.'
with zipfile.ZipFile(zip_path,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for name,b in sorted(files.items()):
        info=zipfile.ZipInfo(name,date_time=(1980,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
        z.writestr(info,b,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
with zipfile.ZipFile(zip_path) as z:
    assert z.testzip() is None
    assert z.namelist()==sorted(files)
    for name,b in files.items():assert z.read(name)==b,name
entries=[{'path':GIT_PREFIX+'/'+name,'mode':'100644','type':'blob','content':b.decode('utf-8')} for name,b in sorted(files.items())]
inventory=[{'path':x['path'],'sha256':sha(x['content'].encode()),'bytes':len(x['content'].encode()),'git_blob_sha':hashlib.sha1(b'blob '+str(len(x['content'].encode())).encode()+b'\0'+x['content'].encode()).hexdigest()} for x in entries]
(OUT/'flat_git_entries.json').write_bytes(js(entries))
(OUT/'flat_git_file_inventory.json').write_bytes(js(inventory))
zb=zip_path.read_bytes()
result={'schema':'p196-outside24-reviewed-prefix-checkpoint-local-validation/v1','status':'SOURCE_ONLY_UNCOMPILED_ARCHIVE_READY_FOR_ONE_LIBRARY_CREATE','zip':str(zip_path),'zip_sha256':sha(zb),'zip_bytes':len(zb),'zip_members':len(files),'current_modules':10,'current_endpoint_audits':15,'manifest_sha256':sha(files['CHECKPOINT_MANIFEST.json']),'git_prefix':GIT_PREFIX,'flat_git_entries_path':str(OUT/'flat_git_entries.json'),'flat_git_entries_sha256':sha((OUT/'flat_git_entries.json').read_bytes()),'flat_git_file_inventory_path':str(OUT/'flat_git_file_inventory.json'),'flat_git_file_inventory_sha256':sha((OUT/'flat_git_file_inventory.json').read_bytes()),'source_bytes_frozen':True,'zip_crc_passed':True,'all_members_byte_exact':True,'proof_calls':0,'intake_calls':0,'object_files_copied':0,'git_publications':0}
(OUT/'local_validation.json').write_bytes(js(result))
print(json.dumps(result,indent=2))
