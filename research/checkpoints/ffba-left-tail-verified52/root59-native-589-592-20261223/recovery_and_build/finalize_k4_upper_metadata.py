"""Finish metadata after a successful native pass; no compiler or checker calls."""
from pathlib import Path
import hashlib, json, re
B=Path('/workspace/library-files/.p196-ffba-runtime39-private')
D=B/'root59'; W=B/'k4_upper_993e_59'
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cfg_path=D/'k4_upper_993e_config.json';cfg=json.loads(cfg_path.read_text())
M=cfg['module']; S=W/(M.replace('.','/')+'.lean');O=S.with_suffix('.olean')
assert H(S)==cfg['source_sha256']=='993e2aa13b4c7c3c8635be171580458e964a7f5c2f8deb87df9a5f8d1c369385'
expected=re.findall(r'^#print axioms (\S+)',S.read_text(),re.M)
assert len(expected)==2 and all(n.startswith('UniformCapLeftTailDynamics.PhaseFortyThreeFourTailUpper.') for n in expected)
latest=json.loads((W/'verification'/M.replace('.','_')/'latest.json').read_text())
rp=Path(latest['receipt']);rec=json.loads(rp.read_text());context=json.loads((W/'accepted_context.json').read_text())
assert rec['passed'] and rec['axiom_audit_passed'] and rec['source_unchanged']
assert rec['source_sha256']==H(S) and rec['olean_sha256']==H(O)
assert [(s['name'],s['exit_code']) for s in rec['steps']]==[('compile',0),('official_kernel_replay',0)]
assert set(rec['axioms'])==set(expected) and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in rec['axioms'].values())
assert context['configuration_sha256']==H(cfg_path) and context['source_sha256']==H(S)
A=B/'accepted589_original_annex';assert H(A/'core589.json')==cfg['core_sha256']
rows={r['module']:r for r in json.loads((A/'core589.json').read_text())['pairs']}
for m in context['closure']:
 for ext,key in [('.lean','source_sha256'),('.olean','object_sha256')]:assert H(W/(m.replace('.','/')+ext))==rows[m][key]
for peer in cfg['peer_files']:assert H(Path(peer['path']))==peer['sha256']
correction={'status':'POST_NATIVE_METADATA_CORRECTION_ONLY','cause':'The configuration prepended the namespace to audit names that were already fully qualified.','original_configuration_sha256':H(cfg_path),'original_expected_endpoints':cfg['endpoints'],'correct_expected_endpoints':expected,'native_receipt_sha256':H(rp),'source_changed':False,'object_changed':False,'compiler_calls':0,'checker_calls':0,'accepted_replays':0,'original_configuration_preserved':True}
(D/'k4_upper_metadata_correction.json').write_text(json.dumps(correction,indent=2)+'\n')
assert not (W/'original_result.json').exists();O.chmod(0o444)
(W/'original_result.json').write_text(json.dumps({'status':'PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_2_IN_MODULE_AXIOM_AUDITS','module':M,'source_sha256':H(S),'object_sha256':H(O),'receipt':str(rp),'receipt_sha256':H(rp),'axioms':rec['axioms'],'accepted_context':context,'separate_imported_audit_claimed':False,'p196_decided':False,'metadata_correction':str(D/'k4_upper_metadata_correction.json')},indent=2)+'\n')
print(json.dumps({'status':'FINALIZED_EXISTING_NATIVE_PASS_WITHOUT_REPLAY','source_sha256':H(S),'object_sha256':H(O),'receipt_sha256':H(rp),'endpoints':expected}))
