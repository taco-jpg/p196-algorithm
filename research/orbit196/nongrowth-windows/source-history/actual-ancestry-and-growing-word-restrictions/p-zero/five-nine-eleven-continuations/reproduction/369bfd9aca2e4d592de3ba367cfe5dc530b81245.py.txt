from pathlib import Path
import hashlib,json

ROOT=Path('/workspace/scratch/p196-manager365-native-recovery/recovered157-cap-five-nine-eleven')
BASE=Path('/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-eleven-nine-two')

def pin(raw):
    return {'blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}

def save(path,obj):
    raw=(json.dumps(obj,indent=2)+'\n').encode()
    assert not path.exists(),str(path)
    path.write_bytes(raw)
    return pin(raw)

old_forward_raw=(ROOT/'preparation/forward-packets001.json').read_bytes()
old_forward=json.loads(old_forward_raw)
current=json.loads(old_forward_raw)
current['schema']='AOneFiveNineEleven.SuppliedForward.v2'
current['complete_function_body']=current.pop('complete_function')
current['complete_function']='def forward(q):'+current['complete_function_body']
current['historical_packet']=pin(old_forward_raw)
current['correction']='The old complete_function field held the function body. The exact original body is preserved and its original def header is restored in the current full-function field.'
assert current['complete_function'] in (ROOT/'preparation/prepare001.py').read_text()
scope={}
exec(current['complete_function'],scope)
checked=0
for case in current['cases']:
    for step in case['steps']:
        assert scope['forward'](step['source'])==step
        checked+=1
assert checked==16
fp=save(ROOT/'preparation/forward-packets002.json',current)

old_closure_raw=(ROOT/'recovery/minimal-closure001.json').read_bytes()
old_closure=json.loads(old_closure_raw)
base=json.loads((BASE/'current-author/completed_closure.json').read_text())
header={k:v for k,v in old_closure.items() if k not in ('rows','topological_order','project_edges','standard_edges','missing_import_sources','counts')}
closure={
    'schema':'AOneFiveNineEleven.CurrentMetadataClosure.v1',
    'root':old_closure['root'],'topological_order':old_closure['topological_order'],
    'rows':old_closure['rows'],'project_edges':old_closure['project_edges'],
    'standard_edges':old_closure['standard_edges'],'missing_import_sources':old_closure['missing_import_sources'],
    'counts':old_closure['counts'],
    'parent_completed_closure':pin((BASE/'current-author/completed_closure.json').read_bytes()),
    'parent_current_author_index':None,
    'parent_native_gate':pin((BASE/'native/gate002/result.json').read_bytes()),
    'parent_current_peer':{'blob':'92fdb7698dd71ddef8b8e125beabc5bee37a715c',
        'sha256':'6fd69ca21f1c370f84771e81883af31ef596a3ac9416c725863b664d11e8d199','bytes':10556},
    'current_source_history':{'source':old_closure['rows'][-1]['source'],
        'source_intake':pin((ROOT/'preparation/source-intake001.json').read_bytes()),
        'status':'CURRENT_CANDIDATE_NATIVE_AND_PEER_PENDING'},
    'historical_native_plan_closure':pin(old_closure_raw),
    'historical_native_plan_closure_header':header,
    'qualification':'All 129 prior source/object rows are reused without any parent proof invocation. Historical parent semantic and canonical qualifications remain exactly as in the complete parent closure. Current candidate is not accepted merely because its source exists.',
    'canonical_admission':'SEPARATE_PENDING'
}
# Resolve the current parent-author index from its actual saved bytes, never a prose copy.
index_path=BASE/'current-author/index.json'
if not index_path.exists():
    index_path=BASE/'current-author/final-index.json'
assert index_path.exists()
closure['parent_current_author_index']=pin(index_path.read_bytes())
assert closure['parent_current_author_index']['blob']=='32e217506f7830f1f3c2eb45885359a9954566fd'
assert closure['rows'][:-1]==base['rows']
assert closure['project_edges'][:-1]==base['project_edges']
assert closure['standard_edges']==base['standard_edges']
cp=save(ROOT/'preparation/current-closure-metadata001.json',closure)
dp=save(ROOT/'preparation/metadata-correction001.json',{
    'schema':'AOneFiveNineEleven.PreexecutionMetadataCorrection.v1',
    'historical_forward_packet':pin(old_forward_raw),'current_forward_packet':fp,
    'historical_gate_closure':pin(old_closure_raw),'current_metadata_closure':cp,
    'forward_cases_unchanged':True,'forward_steps_checked':16,
    'all_source_and_object_rows_unchanged':True,'all_graph_edges_unchanged':True,
    'corrections':['Bind the exact complete forward function, retaining the original body-only field as explicit history.',
        'Move inherited parent-root header values into an explicit historical header and bind current parent author/native/peer and current source fields.'],
    'source_changes':[],'native_invocations':0,'object_encodings':0,
    'native_gate_original_inputs_unchanged':True,
    'helper':pin(Path(__file__).read_bytes())})
print(json.dumps({'current_forward':fp,'current_metadata_closure':cp,'correction':dp}))
