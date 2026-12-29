from pathlib import Path
import argparse, hashlib, importlib.util, json, traceback

BASE=Path(__file__).resolve().parent

def pin(data):
    if isinstance(data,str):data=data.encode()
    return {'blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}

def emit(value):
    return json.dumps(value,ensure_ascii=False,indent=2)+'\n'

def main():
    parser=argparse.ArgumentParser();parser.add_argument('attempt',type=int);args=parser.parse_args()
    destination=BASE/('metadata-attempt'+str(args.attempt).zfill(3))
    assert not destination.exists();destination.mkdir()
    config=json.loads((BASE/'configuration.json').read_text())
    paths=json.loads((BASE/'input-map.json').read_text())['inputs']
    raw={}
    for role,row in paths.items():
        text=Path(row['path']).read_text()
        assert pin(text)==row['pin']==config['inputs'][role],role
        raw[role]=text
    source=(BASE/'build.py').read_text()
    (destination/'builder.py').write_text(source)
    (destination/'configuration.json').write_text(emit(config))
    namespace={};exec(compile(source,str(BASE/'build.py'),'exec'),namespace)
    outputs=namespace['build'](raw,config)
    pins={}
    for name,text in outputs.items():
        (destination/(name+'.json')).write_text(text);pins[name]=pin(text)
    audit=json.loads(outputs['audit'])
    report={'schema':'p196.NineNinePredecessors.author-build.v1','author':'/root/orbit_route',
            'status':'PASS' if audit['failed']==0 else 'FAIL','data':audit['passed'],
            'failures':[r for r in audit['checks'] if not r['pass']],
            'inputs':len(raw),'outputs':pins,'mathematical_dispositions':audit['mathematical_dispositions'],
            'scope_dispositions':audit['scope_dispositions'],'directions':audit['directions'],
            'native_invocations':0,'codec_invocations':0,'parent_reproductions':0}
    (destination/'build-report.json').write_text(emit(report))
    print(json.dumps(report,ensure_ascii=False))
    assert not report['failures']

if __name__=='__main__':
    try:main()
    except BaseException:
        traceback.print_exc();raise
