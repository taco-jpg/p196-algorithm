import hashlib, json, pathlib

B = pathlib.Path(__file__).resolve().parent
P = pathlib.Path('/workspace/scratch/root64-middle-predecessor-repair106/packet')
C = pathlib.Path('/workspace/scratch/cap-middle-private36-independent-0001')

def fp(path):
    data = pathlib.Path(path).read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(), 'mode': '100644'}

def read(path):
    return json.loads(pathlib.Path(path).read_text())

peerpath = C/'publication/INDEPENDENT_SOURCE_REVIEW.json'
receiptpath = C/'readback/SOURCE_READBACK.json'
peer = read(peerpath)
receipt = read(receiptpath)
types = read(P/'PUBLIC_TYPES.json')
saved = read(P/'component/LEAN_VERIFICATION.json')
checks = []

def check(name, passed):
    checks.append({'name': name, 'passed': bool(passed)})
    assert passed, name

check('whole Git report received and authenticated', fp(peerpath) == {
    'bytes': 58861, 'sha256': '5be546abccf8324a40a6a3811fcdef47452091600083c983b0f04ce0464f512f',
    'git_blob_sha1': 'f707c1459bf4774e0811e6216dbed2d0609c6d99', 'mode': '100644'})
check('whole Git receipt received and authenticated', fp(receiptpath) == {
    'bytes': 34437, 'sha256': '3cc65fece5d5929b48a9730e21865aa7afdab4f891e94bcee11fb4652c4a3906',
    'git_blob_sha1': '1101c93b585b5e967262d2617a84bdfefd2e95cb', 'mode': '100644'})
check('exact candidate', peer['candidate'] == {
    'commit': 'a1b4520def8d5fda1e018c59f448c9f374bfa22a',
    'root': 'research/checkpoints/f86-middle-support-predecessor-scalar-repair-20261223',
    'packet_tree': '6f455bcc7c877472b852f93b3b38f156097f646f',
    'whole_tree': 'b9a394a1a0da98639064c2255fa3f28d86aa5130'})
check('review identifies full consumer as uncompiled', peer['status'] == 'PASS_UNCOMPILED' and peer['compiled'] is False and peer['new_object'] is None and peer['native_acceptance'] is False)
check('independent saved-DATA check result', peer['static_verification']['check_count'] == 326 and peer['static_verification']['failed'] == 0)
for kind in ['source', 'audit']:
    check('exact '+kind+' bytes', {k:v for k,v in peer[kind].items() if k != 'file'} == fp(P/peer[kind]['file']))
for field in ['original_binders', 'original_premises', 'original_conclusion_implications',
              'conclusion_implications', 'additional_public_premises', 'new_public_premises',
              'complete_source_type', 'full_type', 'complete_literal_audit_type',
              'full_literal_type', 'public_telescope']:
    check('complete public interface '+field, peer[field] == types[field])
check('all original 17 binders,14 premises,5 implications retained', peer['original_binders']==17 and peer['original_premises']==14 and peer['conclusion_implications']==5 and peer['additional_public_premises']==0 and peer['new_public_premises']==[])
check('only private36 proof changed', peer['private_changed']=={'index':36,'name':'middle_predecessor_scalar'} and peer['existing_headers_unchanged']==49 and peer['other_complete_declarations_unchanged']==48)
check('private46 and public suffix retained', peer['private46_unchanged'] and peer['entire_public_suffix_unchanged'] and not peer['public_proof_changed'] and peer['literal_audit_unchanged'])
check('isolated scalar exact report', peer['saved_component']['report']==fp(P/'component/LEAN_VERIFICATION.json'))
check('isolated scalar exact object', peer['saved_component']['object']==saved['object'])
check('three actual saved stages', peer['saved_component']['stages']==[{k:s[k] for k in ['stage','returncode','seconds','timed_out']} for s in saved['stages']])
check('all saved stages passed', len(saved['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in saved['stages']))
check('only accepted scalar axioms', set(saved['axioms'])=={'propext','Quot.sound'} and peer['saved_component']['axioms']==saved['axioms'])
check('failure and postprocessor correction retained', peer['failure_history']['failed_scalar_preserved'] and peer['failure_history']['postprocessor_line_wrap_correction_preserved'] and peer['failure_history']['no_stage_repetition'])
check('readback joins exact reviewer commit', receipt['review']['commit']=='87d8b8ca0c547bee1dfc6b7bb5a0d84463e5fae9' and receipt['review']['tree']=='027b80b0d046a26607f131c5d58dad4e311950a1')
check('readback binds complete actual report', any(r['path']=='INDEPENDENT_SOURCE_REVIEW.json' and all(r[k]==v for k,v in fp(peerpath).items()) and r['whole'] for r in receipt['own_whole_reads']))
check('all44 actual publication identities retained', receipt['actual_count']==44 and receipt['own_count']==9 and receipt['no_outside_root_changes'])
check('peer did not repeat any native stage', receipt['independent_data']=={'checks':326,'failed':0,'executions':1,'native_or_provider_executions':0})

report = {'schema': 1, 'status': 'PASS_ROOT_WHOLE_PEER_ADMISSION', 'candidate': peer['candidate']['commit'],
          'independent_peer_verified': True, 'check_count': len(checks), 'failed': 0, 'checks': checks,
          'source': fp(P/peer['source']['file']), 'audit': fp(P/peer['audit']['file']),
          'peer': {'commit':'87d8b8ca0c547bee1dfc6b7bb5a0d84463e5fae9','report':fp(peerpath),
                   'readback_commit':'72ab13ed31eecf4f9d11c0935aae184221168990','readback':fp(receiptpath)},
          'limits': {'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864},
          'full_consumer_checked': False, 'native_route_acceptance': False, 'P196':'UNDECIDED'}
(B/'ROOT_SOURCE_ADMISSION.json').write_text(json.dumps(report,indent=2)+'\n')
authority = {'schema':1,'candidate':peer['candidate']['commit'],
             'task_id':'p196-r64-middle-private36-46-local-full-verification','agent':64,'fence':1,
             'root_review_commit':'87d8b8ca0c547bee1dfc6b7bb5a0d84463e5fae9',
             'wrapper':fp(B/'RUN_FULL_LOCAL.py'),'independent_review':fp(B/'ROOT_SOURCE_ADMISSION.json'),
             'import_review':fp('/workspace/scratch/root64-middle-local-diagnostic102/ROOT_PREPARATION_REVIEW.json'),
             'allowed_stages':['compile','official_replay','full_literal_audit'],'limits':report['limits'],
             'accepted_pool_change':0,'old_full_attempts_rerun':False,'old_original_requests':0,
             'scope':'Distinct new local full source with reviewed private36 and private46 repairs; 63 accepted objects copied unchanged; only 1471 standard objects and five runtime binaries pinned; full historical 5145 runtime equivalence remains unestablished.'}
(B/'LOCAL_FULL_AUTHORITY.json').write_text(json.dumps(authority,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'failed':0,'source':report['source'],'audit':report['audit'],'wrapper':authority['wrapper']}))
