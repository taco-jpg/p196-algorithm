import pathlib,json,hashlib,base64,gzip,re
P=pathlib.Path('/tmp/p196-cp159-custody-root95')
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def matches(b,p):
 r=pin(b);return all(r[k]==p.get(k,p.get('blob') if k=='git_blob' else None) for k in ['bytes','sha256','git_blob'])
T=json.loads((P/'TRANSPORT_MANIFEST.json').read_text());S=json.loads((P/'TRANSPORT_SEAL.json').read_text());R=json.loads((P/'ACCEPTED_PEER.json').read_text())
source=(P/'source.lean').read_bytes();encoded=(P/'object.olean.gz.b64').read_bytes()
assert matches(source,T['source']) and matches(encoded,T['encoded_complete'])
compressed=base64.b64decode(encoded);assert matches(compressed,T['compressed'])
raw=gzip.decompress(compressed);assert matches(raw,T['raw_object'])
assert R['status']=='COMPLETE_INDEPENDENT_PASS2312' and R['counts']['failed']==0
assert matches(source,R['current_source']) and matches(raw,R['current_raw_object'])
gate=pathlib.Path('/tmp/p196-root95-169-review/CP159_GATE.json').read_bytes();assert matches(gate,T['native_gate']) and matches(gate,R['complete_current_native_gate'])
G=json.loads(gate);assert G['status']=='PASSED_STRICT_REPLAY_IMPORTED16' and G['same_object_replay_and_audit']
assert all(x['exit_code']==0 and x['status']=='passed' for x in G['stages'])
allowed={'propext','Classical.choice','Quot.sound'}
assert len(G['strict_axioms'])==16 and len(G['imported_axioms'])==16
assert all(set(xs)<=allowed for kinds in ['strict_axioms','imported_axioms'] for xs in G[kinds].values())
M=json.loads(pathlib.Path('/tmp/p196-root95-selected-m220-inputs/MANIFEST.json').read_text());known={x['module']:x for x in M['providers']}
imports=re.findall(r'^import (\S+)',source.decode(),re.M);assert all(x in known for x in imports)
obj=P/'object.olean';assert not obj.exists();obj.write_bytes(raw);obj.chmod(0o444)
provider=dict(module=T['module'],imports=imports,source=pin(source)|{'path':str(P/'source.lean')},object=pin(raw)|{'path':str(obj)},acceptance=dict(status=G['status'],original_gate=T['native_gate'],original_peer=pin((P/'ACCEPTED_PEER.json').read_bytes()),original_peer_status=R['status'],historical_gate_peer_status=G['independent_source_peer_status'],immutable_commit='7f5b07e918a796f320152df49987aa22bf8cdeca',carrier_path='research/checkpoints/2fda-native-symbolic/checkpoint159_continuation/artifacts/0ae6e5376199f48797fcf618536b50ff5c5fcf3d.b64',carrier=pin(encoded),canonical_adoption=R['canonical_adoption'],accepted_proof_repeated=False))
(P/'PROVIDER.json').write_text(json.dumps(provider,indent=2)+'\n')
receipt=dict(status='EXACT_EXISTING_ACCEPTED_PAIR_RECOVERED',module=T['module'],source=pin(source),object=pin(raw),encoded=pin(encoded),compressed=pin(compressed),original_gate=pin(gate),original_peer=pin((P/'ACCEPTED_PEER.json').read_bytes()),missing_pairs_beyond_previous167=1,all_other_imports_already_accepted=True,operations=dict(new_native_invocations=0,accepted_source_rebuilds=0,accepted_object_replays=0,new_object_encodings=0,exact_carrier_decodes=1,failed_raw_blob_lookup=1,artifact_requests=0,old_current9_archive_requests=0))
(P/'RECOVERY_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
