from pathlib import Path
import base64,gzip,hashlib,json
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'transport001'
def pin(d):
    return {'blob':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest(),'sha256':hashlib.sha256(d).hexdigest(),'bytes':len(d)}
gate_path=ROOT/'attempt001/result.json'
gate=json.loads(gate_path.read_text())
assert gate['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT'
assert len(gate['stages'])==3 and all(x['status']=='PASS' for x in gate['stages'])
source=ROOT/'sources/P196/Actual196OneGrowthFirstHitNineProfiles.lean'
obj=ROOT/'lib/P196/Actual196OneGrowthFirstHitNineProfiles.olean'
assert pin(source.read_bytes())==gate['source']
raw=obj.read_bytes();assert pin(raw)==gate['object']
assert pin((ROOT/'attempt001/candidate.olean').read_bytes())==gate['object']
OUT.mkdir()
intent={'schema':'p196.root.nine-profiles.object-encoding-intent.v1','source':gate['source'],'object':gate['object'],'native_gate':pin(gate_path.read_bytes()),'encoding':'gzip-mtime0-level9+base64+LF','new_encodings':1,'decodes':0}
(OUT/'intent.json').write_text(json.dumps(intent,indent=2)+'\n')
compressed=gzip.compress(raw,compresslevel=9,mtime=0)
encoded=base64.b64encode(compressed)+b'\n'
(OUT/'object.olean.gz.b64').write_bytes(encoded)
result={**intent,'status':'ENCODED_ONCE','compressed_identity':pin(compressed),'physical_transport':pin(encoded),'physical_filename':'object.olean.gz.b64','raw_standalone_publication':False,'source_unchanged':pin(source.read_bytes())==gate['source'],'object_unchanged':pin(obj.read_bytes())==gate['object'],'encoder':pin(Path(__file__).read_bytes()),'actual196_resolved':False}
assert result['source_unchanged'] and result['object_unchanged']
(OUT/'manifest.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
