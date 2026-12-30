import base64,gzip,hashlib,json,pathlib,platform,zlib
root=pathlib.Path('/dev/shm/p196-orbit-ninezero-recovery161')
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
cfg=json.loads((root/'controls/configuration.json').read_bytes())
gate=json.loads((root/'cache-recovery001/result.json').read_bytes())
assert gate['status']=='PASS_EXACT_ORIGINAL_OBJECT_CACHE_RECOVERY_ZERO_NEW_MATH'
assert gate['matches_original_object'] and gate['actual_used_inputs_unchanged']
raw=(root/'cache-recovery001/candidate.olean').read_bytes()
assert pin(raw)==cfg['candidate']['expected_original_object']==gate['object']
old={'blob':'4b898ba55dfaca1e325b9ec6bde0e149f6efefcd','sha256':'be7f3500341e56b61daff753ba35b53e1d1b215fc2e3853742c268dcd20b47e0','bytes':566225}
reservation={'schema':'p196.orbit.ninezero-recovery-encoding-reservation.v1','owner':'/root/orbit_route',
 'authorization':'Root explicitly authorized ONE recovery encoding after the exact original raw-object cache recovery passed.',
 'source':cfg['candidate']['source'],'raw_object':pin(raw),'recovery_gate':pin((root/'cache-recovery001/result.json').read_bytes()),
 'historical_opaque_identity':old,'codec':'gzip level9 mtime0 then base64 ASCII plus final LF',
 'recovery_encoding_count_reserved':1,'historical_encoding_operation_not_repeated_or_relabelled':True,
 'decode_invocations':0,'new_mathematical_credit':0}
res=root/'recovery-encoding-reservation.json'
with res.open('x') as f:f.write(json.dumps(reservation,indent=2)+'\n')
res.chmod(0o444)
dest=root/'NineZero5.recovery-object.gzip.b64'
assert not dest.exists()
compressed=gzip.compress(raw,compresslevel=9,mtime=0)
encoded=base64.b64encode(compressed)+b'\n'
with dest.open('xb') as f:f.write(encoded)
dest.chmod(0o444)
got=pin(encoded)
manifest={'schema':'p196.orbit.ninezero-explicit-recovery-object-transport.v1','owner':'/root/orbit_route',
 'source':cfg['candidate']['source'],'raw_object':pin(raw),'recovery_native_gate':pin((root/'cache-recovery001/result.json').read_bytes()),
 'original_native_gate':pin((root/'controls/original-native003.json').read_bytes()),
 'recovery_reservation':pin(res.read_bytes()),'opaque_transport':got,'historical_opaque_identity':old,
 'matches_historical_opaque_identity':got==old,'codec':'gzip level9 mtime0 then base64 ASCII plus final LF',
 'compressed_bytes':len(compressed),'python_version':platform.python_version(),'zlib_version':zlib.ZLIB_VERSION,
 'recovery_encoding_invocations':1,'historical_encoding_invocations':1,'decode_invocations_during_encoding':0,
 'provider_encoding_invocations':0,'new_mathematical_credit':0,
 'qualification':'This is an explicitly counted new recovery encoding from the identical recovered raw object. It does not relabel the historical encoding operation or create new mathematical acceptance.'}
p=root/'recovery-object-transport-manifest.json'
with p.open('x') as f:f.write(json.dumps(manifest,indent=2)+'\n')
p.chmod(0o444)
print(json.dumps({'reservation':pin(res.read_bytes()),'manifest':pin(p.read_bytes()),'opaque':got,'matches_historical':got==old,'recovery_encoding_invocations':1,'new_mathematical_credit':0}))
