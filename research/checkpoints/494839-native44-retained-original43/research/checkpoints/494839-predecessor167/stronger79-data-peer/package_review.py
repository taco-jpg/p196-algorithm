from pathlib import Path
import json,hashlib,gzip,base64,tarfile,io,shutil

ROOT=Path('/workspace/scratch/494839441414')
OUT=ROOT/'semantic_stronger79_data_review'
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(path,obj):
    raw=(json.dumps(obj,ensure_ascii=False,indent=2)+'\n').encode();p=OUT/path
    p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw);return pin(raw)

logical=sorted((OUT/'comparison_records').glob('*.jsonl'))+[OUT/'DECISION_AND_ROOT_COMPARISON.json']
members=[]
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w',format=tarfile.USTAR_FORMAT) as tar:
    for p in logical:
        raw=p.read_bytes();name=str(p.relative_to(OUT));members.append({'path':name,**pin(raw)})
        info=tarfile.TarInfo(name);info.size=len(raw);info.mode=0o644;info.mtime=0;info.uid=info.gid=0
        tar.addfile(info,io.BytesIO(raw))
tar_bytes=buf.getvalue();compressed=gzip.compress(tar_bytes,compresslevel=9,mtime=0)
encoded=base64.b64encode(compressed);parts=[]
for n,start in enumerate(range(0,len(encoded),196608),1):
    name='comparison_transport/full_comparisons.tar.gz.b64.part%03d.txt'%n
    p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True);raw=encoded[start:start+196608]+b'\n';p.write_bytes(raw)
    parts.append({'path':name,**pin(raw)})
decoded=gzip.decompress(base64.b64decode(b''.join((OUT/p['path']).read_bytes().strip() for p in parts),validate=True))
assert decoded==tar_bytes
with tarfile.open(fileobj=io.BytesIO(decoded),mode='r:') as tar:
    assert tar.getnames()==[m['path'] for m in members]
    for m in members:assert pin(tar.extractfile(m['path']).read())=={k:m[k] for k in ['git_blob','bytes','sha256']}
transport=save('FULL_COMPARISON_TRANSPORT.json',{
    'schema':'p196-complete-comparison-lossless-transport-v1',
    'encoding':'Ordered base64 parts (strip LF), gzip-decompress, deterministic USTAR archive.',
    'logical_files':members,'raw_tar':pin(tar_bytes),
    'compressed':{'bytes':len(compressed),'sha256':hashlib.sha256(compressed).hexdigest()},
    'parts':parts,'lossless_full_member_readback_verified':True,
    'raw_logical_blobs_materialized':False})

refs=[('subject/reopen_third_column_through79.js',ROOT/'frontier_third79_reopening_preparation/reopen_third_column_through79.js'),
      ('subject/BOUNDARY.json',ROOT/'frontier_third79_reopening_preparation/BOUNDARY.json'),
      ('subject/DRIVER_BINDINGS_INERT_HISTORY.json',ROOT/'semantic_third79_controls/DRIVER_BINDINGS.json')]
custody=ROOT/'root_stronger79_result_custody'
for p in custody.rglob('*'):
    if p.is_file():refs.append(('original_custody/'+str(p.relative_to(custody)),p))
for target,src in refs:
    p=OUT/target;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p)
report_pin=pin((OUT/'REVIEW.json').read_bytes());comparison_pin=pin((OUT/'COMPARISON.json').read_bytes())
manifest=save('MANIFEST.json',{
    'schema':'p196-stronger79-independent-data-review-manifest-v1',
    'status':'CLOSED_DATA_REVIEW_NO_NATIVE_OR_CAP_EXISTENCE_CLAIM',
    'review':report_pin,'comparison':comparison_pin,'full_comparison_transport':transport,
    'subject':{'git_blob':'24ce79393904532b9acbe6b5f62235ce04f7e9a9','bytes':4769751,
               'sha256':'b8dd3cb8f620e52cb9273fbe0f057b97f9970f08b5294d44a6d3f4c448af68e2'},
    'source':'6721c3a5b54b5625da6b2fcb1b53e114ae7cacc1',
    'utility':pin((OUT/'review_saved.py').read_bytes()),
    'checks':7010776,'fixed_nonrecursive_scalar_equations':794898,
    'fresh_future_states':116098,'fresh_forced_states':278720,
    'all_decisions':549,'negative_decisions':360,'positive_decisions':189,'unknown_decisions':0,
    'root_projection':[84,73],'new_exclusions':11,'cumulative_exclusions':63,
    'prior_reviews_are_reused_without_repeating_prior_obligation_loops':True,
    'complete_original_custody_preserved':True,
    'reviewer_corrections':['REVIEWER_SCHEMA_CORRECTION.json','REVIEWER_AUTH_PROJECTION_CORRECTION.json','REPORT_METADATA_CORRECTION.json'],
    'query_invocations':0,'native_invocations':0,'incoming_enumerations':0,
    'no_raw_original_result_git_materialization_claim':True})
logical_names={m['path'] for m in members}
files=[]
for p in sorted(OUT.rglob('*')):
    if not p.is_file():continue
    name=str(p.relative_to(OUT))
    if name in logical_names or name in ['INDEX.json','HANDOFF.json','PUBLICATION.json','PUBLISH_PLAN.json']:continue
    files.append({'path':name,**pin(p.read_bytes())})
index=save('INDEX.json',{'schema':'p196-exact-physical-file-index-v1','files':files,
                      'logical_files_via_transport':members,'full_comparison_transport':transport,
                      'tree_creation_rule':'Only files contains physical blob candidates. logical_files_via_transport are not Git tree leaves.'})
handoff=save('HANDOFF.json',{
    'schema':'p196-stronger79-independent-data-review-handoff-v1','review':report_pin,
    'comparison':comparison_pin,'manifest':manifest,'index':index,'transport':transport,
    'complete_checks':7010776,'qualified_outcome':'PASS saved data, exact original custody, unchanged width>=15 computational scope.',
    'root_projection':'84 to73;11 new exclusions;549 complete decisions,360 negative/189 positive/zero unknown.',
    'query_or_native_actions':0,'next':'Use closed late bridge11cf and actual finite successor obligations; do not infer a cap construction.'})
plan=files+[{'path':'INDEX.json',**index},{'path':'HANDOFF.json',**handoff}]
save('PUBLISH_PLAN.json',{'root':str(OUT),'files':plan})
print(json.dumps({'review':report_pin,'comparison':comparison_pin,'manifest':manifest,'index':index,'handoff':handoff,
                  'transport':transport,'physical_files':len(files),'logical_files':len(members),
                  'logical_bytes':sum(m['bytes'] for m in members),'compressed_bytes':len(compressed),'parts':len(parts)},indent=2))
