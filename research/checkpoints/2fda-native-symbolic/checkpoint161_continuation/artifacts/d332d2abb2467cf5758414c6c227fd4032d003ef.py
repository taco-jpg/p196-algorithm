from pathlib import Path
import hashlib,json

BASE=Path(__file__).resolve().parent
NATIVE=Path('/dev/shm/p196_2fda_native149/recovered160-orbit-nine-nine-predecessors')
PARENT=Path('/dev/shm/p196_2fda_native149/orbit-eighteen-nongrowing-author160')

def pin(data):
    return {'blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}

def main():
    assert not (BASE/'input-map.json').exists()
    assert not (BASE/'configuration.json').exists()
    module='P196.Actual196OneGrowthFirstHitNineNinePredecessors'
    closure=json.loads((NATIVE/'reports/import-closure.json').read_text())
    files={'source':NATIVE/'sources/P196/Actual196OneGrowthFirstHitNineNinePredecessors.lean',
           'endpoints':NATIVE/'reports/current-endpoints.json','driver':NATIVE/'run_gate.py',
           'driver_history':NATIVE/'reports/driver-derivative.json',
           'preparer':Path('/dev/shm/p196_2fda_native149/orbit-nine-nine-next160/prepare.py'),
           'preparation':Path('/dev/shm/p196_2fda_native149/orbit-nine-nine-next160/preparation.json'),
           'closure001':NATIVE/'reports/import-closure001.json','closure002':NATIVE/'reports/import-closure002.json',
           'closure003':NATIVE/'reports/import-closure.json',
           'repair002':NATIVE/'reports/repair002.json','repair003':NATIVE/'reports/repair003.json',
           'encoder':NATIVE/'encode_and_capture.py',
           'encoding_reservation':NATIVE/'native-packet003/encoding-reservation.json',
           'object_transport':NATIVE/'native-packet003/object-transport.json',
           'opaque':NATIVE/'native-packet003/candidate.olean.gz.b64',
           'utility_reuse':BASE/'utility-reuse.json',
           'parent_author_api':PARENT/'metadata-attempt002/api.json',
           'parent_author_contract':PARENT/'metadata-attempt002/contract.json',
           'parent_author_closure':PARENT/'metadata-attempt002/closure.json',
           'parent_author_intake':PARENT/'final-intake.json','parent_author_index':PARENT/'final-index.json',
           'parent_author_reproduction':PARENT/'reproduction.json'}
    for n in [1,2,3]:
        path=NATIVE/('attempt'+str(n).zfill(3))
        for p in sorted(path.iterdir()):
            if p.is_file() and p.suffix!='.olean':files[path.name+'/'+p.name]=p
    for i,row in enumerate(closure['rows']):
        p=Path(row['source_path']);assert pin(p.read_bytes())==row['source']
        files['parent_source_'+str(i)]=p
    supplement=BASE/'parent-peer-locators.json'
    if supplement.exists():
        for role,row in json.loads(supplement.read_text()).items():
            p=Path(row['path']);assert pin(p.read_bytes())==row['pin'];files[role]=p
    mapping={role:{'path':str(p),'pin':pin(p.read_bytes())} for role,p in files.items()}
    config={'schema':'p196.orbit.nine-nine-predecessors.author-configuration.v1','author':'/root/orbit_route',
            'module':module,'current_attempt':3,'attempts':[1,2,3],'repair_roles':['repair002','repair003'],
            'requested_independent_reviewer':'ROOT_ASSIGNMENT_PENDING','inputs':{k:v['pin'] for k,v in mapping.items()},
            'checkpoint_scope':'ADDITIVE_NEW_RESULT_OUTSIDE_FROZEN_CP159_40; ROOT_CHECKPOINT_ALLOCATION_PENDING',
            'native_operations_this_package':0,'codec_operations_this_package':0,'parent_reproductions':0}
    (BASE/'input-map.json').write_text(json.dumps({'schema':'p196.NineNinePredecessors.full-input-map.v1','inputs':mapping},indent=2)+'\n')
    (BASE/'configuration.json').write_text(json.dumps(config,indent=2)+'\n')
    print(json.dumps({'inputs':len(mapping),'input_text_bytes':sum(v['pin']['bytes'] for v in mapping.values()),'current_parent_peer_included':supplement.exists()}))

if __name__=='__main__':main()
