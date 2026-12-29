from pathlib import Path
import hashlib,json,traceback

BASE=Path(__file__).resolve().parent
CURRENT=BASE/'metadata-attempt002'

def pin(data):
    if isinstance(data,str):data=data.encode()
    return {'blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}

def emit(value):return json.dumps(value,ensure_ascii=False,indent=2)+'\n'

REPRODUCE='''def reproduce(raw, helper):
    namespace = {}
    exec(compile(helper['source'], '<standalone-author-builder>', 'exec'), namespace)
    H = namespace['pin']
    checks = []
    for role, expected in helper['configuration']['inputs'].items():
        checks.append({'name':'whole-input:'+role,'pass':H(raw[role])==expected})
    outputs = namespace['build'](raw, helper['configuration'])
    for name, expected in helper['expected_whole_outputs'].items():
        checks.append({'name':'whole-output:'+name,'pass':H(outputs[name])==expected})
    objects = {name:namespace['json'].loads(text) for name,text in outputs.items()}
    checks.append({'name':'complete-current-author-audit-pass','pass':objects['audit']['failed']==0})
    report = {'schema':'p196.NineNinePredecessors.standalone-reproduction.v1',
              'status':'PASS' if all(c['pass'] for c in checks) else 'FAIL',
              'checks':checks,'passed':sum(c['pass'] for c in checks),
              'failed':sum(not c['pass'] for c in checks),
              'input_count':len(raw),'whole_output_count':len(outputs),
              'complete_returned_objects':list(objects),'directions':objects['audit']['directions'],
              'native_invocations':0,'codec_invocations':0,'closed_parent_reproductions':0}
    return {'report':report,'outputs':outputs,'objects':objects}
'''

def main():
    assert not (BASE/'helpers.json').exists()
    assert not (BASE/'reproduction.json').exists()
    config=json.loads((BASE/'configuration.json').read_text())
    mapping=json.loads((BASE/'input-map.json').read_text())['inputs']
    build_report=json.loads((CURRENT/'build-report.json').read_text())
    assert build_report['status']=='PASS'
    helper={'schema':'p196.NineNinePredecessors.complete-author-standalone-helpers.v1',
            'author':'/root/orbit_route','language':'Python3 pure text/data builder',
            'source':(BASE/'build.py').read_text(),'configuration':config,
            'entrypoint':'Execute helper.source and call build(raw, helper.configuration); or execute helper.reproduce_source and call reproduce(raw, helper).',
            'reproduce_source':REPRODUCE,'expected_whole_outputs':build_report['outputs'],
            'returns':list(build_report['outputs']),'full_reversible_directions':build_report['directions'],
            'native_replay_boundary':'This helper verifies immutable text evidence only. It invokes no native proof, object codec, parent reproduction, network or filesystem action.',
            'complete_utility_reuse':json.loads((BASE/'utility-reuse.json').read_text())}
    (BASE/'helpers.json').write_text(emit(helper))
    raw={}
    for role,row in mapping.items():
        text=Path(row['path']).read_text();assert pin(text)==row['pin'];raw[role]=text
    ns={};exec(compile(REPRODUCE,'<standalone-author-reproduction>','exec'),ns)
    result=ns['reproduce'](raw,json.loads((BASE/'helpers.json').read_text()))
    comparisons=[]
    for role,text in result['outputs'].items():
        original=(CURRENT/(role+'.json')).read_text()
        comparisons.append({'role':role,'identity':pin(text),'whole_byte_equal':text.encode()==original.encode()})
    report=result['report'];report['whole_generated_output_comparisons']=comparisons
    report['whole_comparison_count']=len(comparisons)
    report['helper']=pin((BASE/'helpers.json').read_bytes())
    report['author_data']=build_report['data'];report['author_mathematical_dispositions']=build_report['mathematical_dispositions'];report['author_scope_dispositions']=build_report['scope_dispositions']
    assert report['failed']==0 and all(c['whole_byte_equal'] for c in comparisons)
    (BASE/'reproduction.json').write_text(emit(report))
    support=['helpers.json','reproduction.json','build.py','run_author.py','seal_author.py','configure.py','configuration.json','input-map.json','utility-reuse.json','metadata-preparation-history.json','parent-peer-locators.json']
    files={name:{'path':str(BASE/name),'pin':pin((BASE/name).read_bytes())} for name in support}
    for role in build_report['outputs']:
        path=CURRENT/(role+'.json');files[role+'.json']={'path':str(path),'pin':pin(path.read_bytes())}
    path=CURRENT/'build-report.json';files['build-report.json']={'path':str(path),'pin':pin(path.read_bytes())}
    for path in sorted((BASE/'metadata-attempt001').iterdir()):
        if path.is_file():files['initial/'+path.name]={'path':str(path),'pin':pin(path.read_bytes())}
    total=build_report['data']+build_report['mathematical_dispositions']+build_report['scope_dispositions']
    (BASE/'publication-plan.json').write_text(emit({'schema':'p196.NineNinePredecessors.author-publication-plan.v1','files':files,'status':'COMPLETE_AUTHOR'+str(total)+'_NATIVE5_PEER_PENDING','data':build_report['data'],'mathematical_dispositions':build_report['mathematical_dispositions'],'scope_dispositions':build_report['scope_dispositions'],'reproduction_checks':report['passed'],'directions':report['directions']}))
    print(json.dumps({'status':report['status'],'data':build_report['data'],'math':build_report['mathematical_dispositions'],'scope':build_report['scope_dispositions'],'inputs':len(raw),'outputs':len(result['outputs']),'reproduction_checks':report['passed'],'directions':report['directions'],'whole_comparisons':len(comparisons),'helpers':pin((BASE/'helpers.json').read_bytes()),'reproduction':pin((BASE/'reproduction.json').read_bytes()),'publication_files':len(files)}))

if __name__=='__main__':
    try:main()
    except BaseException:
        traceback.print_exc();raise
