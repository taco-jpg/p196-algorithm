"""Create exact UTF-8 publication bodies; never sends them or changes a remote ref."""
from pathlib import Path
import hashlib,json

ROOT=Path(__file__).resolve().parent
PACKET=ROOT/'packet'
DEST='research/checkpoints/serotine75-k1-pairsum-20261224/length4-recovery-gate'
PARENT='b7a57fd8ffb58cf1934c60f3f17b266e6a46d6dc'
def meta(p):b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(p,x):p.write_bytes((json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode())

def main():
    c=json.loads((PACKET/'manifest.json').read_text())
    pre=json.loads((ROOT/'PREFLIGHT.json').read_text())
    assert c['publication_parent']==PARENT and pre['status']=='PASS'
    for label,name in [('controller','gate.py'),('dependency_adapter','length_dependencies.py'),('manifest','manifest.json')]:
        assert pre[label]==meta(PACKET/name)
    assert pre['workflow']==meta(ROOT/'workflow.yml.txt')
    plan={'schema':'p196-length4-exclusive-native-plan-v1','status':'INACTIVE_ROOT_ACTIVATION_REQUIRED',
      'publication_parent':PARENT,'publication_parent_tree':c['publication_parent_tree'],
      'repository':c['repository'],'branch':c['branch'],'workflow':'.github/workflows/serotine75-k1-pairsum.yml',
      'target':c['target']['module'],'source_sha256':c['target']['sha256'],
      'original_audit_sha256':c['audit']['original_sha256'],'executed_audit_sha256':c['audit']['executed_sha256'],
      'verification_owner':88,'verification_fence':2,'owner_assignment_event':5045,
      'source_author':88,'historical_held_control_author':77,'held_checkpoint':c['held77_provenance']['commit'],
      'trigger':'one immutable candidate pushed by root to the existing75 finite branch; attempt1 only',
      'native_stage_count':3,'stages':c['planned_native_stages'],'full_expected_type_examples':4,
      'full_printed_types':4,'axiom_queries':4,'explicit_outer_arguments':23,
      'accepted_import_pairs':7,'dependency_compilations':0,'dependency_replays':0,
      'checker_builds':0,'runtime_builds':0,'cpu_count':1,'threads':1,'policy':c['policy'],
      'whole_native_wall_seconds':120,'cleanup_grace_seconds':10,'workflow_minutes':25,
      'native_flags':c['native_flags'],'runtime_provider':c['archives']['runtime'],
      'compiler_sha256':c['runtime']['lean_sha256'],'checker_sha256':c['runtime']['checker_sha256'],
      'loaded11_provider':c['archives']['loaded11'],
      'retention':'always upload actual evidence for success/failure, 90 days, missing files are an error',
      'acceptance_requires':'Exactly three successful strict native stages, official replay of the newly compiled same object, the original four complete expected-type examples, four normalized complete type displays and four permitted-axiom reports; unchanged seven imported pairs and pinned runtime. Root and independent actual-result review remain required.',
      'historical_qualification':c['historical_qualification'],
      'preparation_native_processes':0,'preparation_runtime_hydrations':0,'preparation_remote_mutations':0,
      'canonical_integration':False,'original_decimal_196_status':'UNDECIDED'}
    save(ROOT/'NATIVE_PLAN.json',plan)
    rows=[]
    for p in sorted(PACKET.rglob('*')):
        if p.is_file() and '__pycache__' not in p.parts:
            rows.append({'local':p.relative_to(ROOT).as_posix(),
              'destination':DEST+'/'+p.relative_to(PACKET).as_posix(),**meta(p)})
    rows.append({'local':'workflow.yml.txt','destination':'.github/workflows/serotine75-k1-pairsum.yml',**meta(ROOT/'workflow.yml.txt')})
    sidecars=['build_packet.py','build_publication.py','metadata_preflight.py','INPUT_RECOVERY_RECEIPT.json',
      'SOURCE_CONTROL_DELTA.json','gate.py.diff','length_dependencies.py.diff','PREFLIGHT.json',
      'METADATA_DEPENDENCY_PREFLIGHT.json','NATIVE_PLAN.json']
    for name in sidecars:
        p=ROOT/name;rows.append({'local':name,'destination':DEST+'/preparation/'+name,**meta(p)})
    mapping={'schema':'p196-length4-recovery-publication-map-v1','status':'FROZEN_INACTIVE_METADATA_PREFLIGHT_PASS',
      'repository':c['repository'],'expected_parent':PARENT,'expected_parent_tree':c['publication_parent_tree'],
      'destination_prefix':DEST,'file_count_excluding_self':len(rows),
      'total_utf8_bytes_excluding_self':sum(x['bytes'] for x in rows),'files':rows,
      'self_destination':DEST+'/preparation/PUBLICATION_MAP.json',
      'self_hash_is_in_publication_texts_and_preparation_receipt':True,
      'complete_upload_list':'PUBLICATION_TEXTS.json','verification_owner':88,'verification_fence':2,
      'owner_assignment_event':5045,'native_invocations':0,'remote_mutations':0,
      'source_or_original_audit_changed':False,'mathematical_acceptance':False,
      'large_runtime_or_dependency_archive_payloads_in_map':False}
    save(ROOT/'PUBLICATION_MAP.json',mapping)
    rows_with_self=rows+[{'local':'PUBLICATION_MAP.json','destination':mapping['self_destination'],**meta(ROOT/'PUBLICATION_MAP.json')}]
    texts=[];destinations=set()
    for row in rows_with_self:
        p=ROOT/row['local'];raw=p.read_bytes();text=raw.decode('utf-8')
        assert text.encode('utf-8')==raw and meta(p)=={k:row[k] for k in ['bytes','sha256']}
        assert row['destination'] not in destinations;destinations.add(row['destination'])
        texts.append({'path':row['destination'],'content':text,'bytes':row['bytes'],'sha256':row['sha256']})
    save(ROOT/'PUBLICATION_TEXTS.json',texts)
    reread=json.loads((ROOT/'PUBLICATION_TEXTS.json').read_text())
    assert len(reread)==len(rows_with_self)
    for entry,row in zip(reread,rows_with_self):
        raw=entry['content'].encode('utf-8')
        assert entry['path']==row['destination'] and len(raw)==entry['bytes']==row['bytes']
        assert hashlib.sha256(raw).hexdigest()==entry['sha256']==row['sha256']
        assert raw==(ROOT/row['local']).read_bytes()
    receipt={'schema':'p196-length4-recovery-publication-preparation-receipt-v1',
      'status':'ALL_UTF8_BODIES_AND_DESTINATIONS_HASH_BOUND','expected_parent':PARENT,
      'file_count':len(texts),'total_utf8_bytes':sum(e['bytes'] for e in texts),
      'publication_texts':meta(ROOT/'PUBLICATION_TEXTS.json'),'publication_map':meta(ROOT/'PUBLICATION_MAP.json'),
      'controller':meta(PACKET/'gate.py'),'dependency_adapter':meta(PACKET/'length_dependencies.py'),
      'manifest':meta(PACKET/'manifest.json'),'workflow':meta(ROOT/'workflow.yml.txt'),
      'preflight':meta(ROOT/'PREFLIGHT.json'),'source_control_delta':meta(ROOT/'SOURCE_CONTROL_DELTA.json'),
      'native_invocations':0,'runtime_hydrations':0,'remote_mutations':0,'review_status':'PENDING_INDEPENDENT_FROZEN_CONTROL_REVIEW'}
    save(ROOT/'PREPARATION_RECEIPT.json',receipt)
    print(json.dumps(receipt,indent=2))

if __name__=='__main__':main()
