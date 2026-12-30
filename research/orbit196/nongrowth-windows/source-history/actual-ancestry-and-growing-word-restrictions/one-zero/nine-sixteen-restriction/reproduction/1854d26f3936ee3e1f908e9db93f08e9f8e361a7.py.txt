from pathlib import Path
import base64,hashlib,json,stat
BASE=Path('/dev/shm/p196_2fda_native149/recovered153-construction')
GATE=BASE/'gates/gate019'
OUT=BASE/'object-transports/NineSixteenRestriction-gate019'
def pin(r):
 return {'blob':hashlib.sha1(b'blob '+str(len(r)).encode()+b'\0'+r).hexdigest(),'sha256':hashlib.sha256(r).hexdigest(),'bytes':len(r)}
graw=(GATE/'result.json').read_bytes();g=json.loads(graw)
assert g['status']=='PASSED' and g['audited_public_theorems']==18 and g['same_object_unchanged'] and g['input_objects_unchanged']
assert [s['status'] for s in g['stages']]==['passed']*3
src=(GATE/'source.lean').read_bytes();assert pin(src)==g['source']
p=GATE/'Actual196TwoFourteenOuterOneZeroNineSixteenRestriction.olean'
assert p.stat().st_mode & 0o222 == 0 and not p.is_symlink()
raw=p.read_bytes();assert pin(raw)==g['object']
lib=BASE/'lib/P196/Actual196TwoFourteenOuterOneZeroNineSixteenRestriction.olean'
assert lib.read_bytes()==raw
assert not OUT.exists();OUT.mkdir(parents=True)
intent={'schema':'p196.native-object-once-only-encoding-intent.v1','owner':'/root/construction','object':g['object'],'source':g['source'],'gate':pin(graw),'encoding':'raw-base64','new_encoding_number':1,'old_gate014':'UNKNOWN_UNRECOVERED'}
ip=OUT/'encoding-intent.json';ip.write_text(json.dumps(intent,indent=2)+'\n');ip.chmod(0o444)
encoded=base64.b64encode(raw);parts=[];size=1500000
for i,start in enumerate(range(0,len(encoded),size)):
 body=encoded[start:start+size];q=OUT/f'part{i+1:02d}.txt'
 with q.open('xb') as f:f.write(body)
 q.chmod(0o444);assert pin(q.read_bytes())==pin(body)
 parts.append({'index':i+1,'file':q.name,'offset_start':start,'offset_end':start+len(body),'pin':pin(body)})
assert b''.join((OUT/r['file']).read_bytes() for r in parts)==encoded
assert pin(p.read_bytes())==g['object'] and lib.read_bytes()==raw
m={'schema':'p196.native-object-bounded-raw-base64-transport.v1','owner':'/root/construction','module':g['module'],'source':g['source'],'object':g['object'],'gate':pin(graw),'encoding':'raw-base64','encoded_logical_whole':pin(encoded),'physical_part_byte_limit':size,'parts':parts,'intent':pin(ip.read_bytes()),'encoding_count':1,'new_proof_invocations':0,'closed_object_changed':False,'read_rule':'Use the exact ordered bounded parts only; the logical encoded whole is not a standalone blob.','old_gate014':'UNKNOWN_UNRECOVERED'}
mp=OUT/'manifest.json';mp.write_text(json.dumps(m,indent=2)+'\n');mp.chmod(0o444)
receipt={'schema':'p196.native-object-encoding-complete.v1','status':'PASSED','manifest':pin(mp.read_bytes()),'parts':len(parts),'raw_object':g['object'],'encoded_whole':pin(encoded),'encoding_count':1,'new_proof_invocations':0}
rp=OUT/'receipt.json';rp.write_text(json.dumps(receipt,indent=2)+'\n');rp.chmod(0o444)
print(json.dumps({'manifest':pin(mp.read_bytes()),'receipt':pin(rp.read_bytes()),'parts':parts,'raw_object':g['object']}))
