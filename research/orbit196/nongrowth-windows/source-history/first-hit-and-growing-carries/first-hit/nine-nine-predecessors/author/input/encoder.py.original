from pathlib import Path
import base64, gzip, hashlib, json

BASE=Path(__file__).resolve().parent
OUT=BASE/'native-packet003'

def pin(data):
    if isinstance(data,str):data=data.encode()
    return {'blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}

def save(path,value):
    with path.open('x') as f:f.write(json.dumps(value,ensure_ascii=False,indent=2)+'\n')
    path.chmod(0o444)

def main():
    assert not OUT.exists();OUT.mkdir()
    result_path=BASE/'attempt003/result.json'
    native=json.loads(result_path.read_text())
    assert native['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT'
    assert native['same_object_unchanged'] and native['inputs_unchanged']
    raw=(BASE/'attempt003/candidate.olean').read_bytes()
    assert pin(raw)==native['object']
    source=BASE/'sources/P196/Actual196OneGrowthFirstHitNineNinePredecessors.lean'
    assert pin(source.read_bytes())==native['source']
    reservation={'schema':'p196.NineNinePredecessors.first-object-encoding-reservation.v1',
                 'owner':'/root/orbit_route','source':native['source'],'raw_object':native['object'],
                 'native_result':pin(result_path.read_bytes()),'purpose':'First and only encoding of the new current candidate object; existing parent objects are not read or encoded.',
                 'encoding_count_authorized':1,'decoding_count_authorized':0}
    save(OUT/'encoding-reservation.json',reservation)
    encoded=base64.b64encode(gzip.compress(raw,compresslevel=9,mtime=0)).decode('ascii')+'\n'
    opaque=OUT/'candidate.olean.gz.b64'
    with opaque.open('x') as f:f.write(encoded)
    opaque.chmod(0o444)
    manifest={'schema':'p196.NineNinePredecessors.once-only-object-transport.v1','owner':'/root/orbit_route',
              'source':native['source'],'raw_object':native['object'],'native_result':pin(result_path.read_bytes()),
              'opaque_transport':pin(encoded),'codec':'gzip-level9-mtime0-then-base64-plus-LF',
              'encoding_count':1,'decoding_count':0,'parent_codec_count':0,
              'reservation':pin((OUT/'encoding-reservation.json').read_bytes()),
              'independent_current_peer':'PENDING','canonical_adoption':'SEPARATE_ROOT_PENDING'}
    save(OUT/'object-transport.json',manifest)
    files={'source003':source,'driver':BASE/'run_gate.py','driver-history':BASE/'reports/driver-derivative.json',
           'endpoints':BASE/'reports/current-endpoints.json','closure001':BASE/'reports/import-closure001.json',
           'closure002':BASE/'reports/import-closure002.json','closure003':BASE/'reports/import-closure.json',
           'repair002':BASE/'reports/repair002.json','repair003':BASE/'reports/repair003.json',
           'encoding-reservation':OUT/'encoding-reservation.json','object-transport':OUT/'object-transport.json','opaque':opaque,
           'encoder':Path(__file__)}
    for n in (1,2,3):
        d=BASE/('attempt'+str(n).zfill(3))
        for path in sorted(d.iterdir()):
            if path.is_file() and path.suffix!='.olean':files[d.name+'/'+path.name]=path
    mapping={key:{'path':str(path),'pin':pin(path.read_bytes())} for key,path in files.items()}
    save(OUT/'physical-text-map.json',{'schema':'p196.NineNinePredecessors.native-physical-text-map.v1','files':mapping,
            'source':native['source'],'raw_object':native['object'],'native_result':pin(result_path.read_bytes()),
            'native_endpoints':5,'native_parents':10,'source_attempts':3,'failed_attempts':[1,2],
            'encoding_count':1,'decoding_count':0,'publication':'PENDING_EXACT_BLOB_PUBLICATION_AND_READBACK'})
    print(json.dumps({'status':'ENCODED_ONCE_NO_DECODE','files':len(mapping),'native':pin(result_path.read_bytes()),'object_transport':pin((OUT/'object-transport.json').read_bytes()),'opaque':pin(encoded)}))

if __name__=='__main__':main()
