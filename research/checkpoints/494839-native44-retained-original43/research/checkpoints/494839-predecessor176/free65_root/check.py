import ast
import hashlib
import json
from pathlib import Path

P = Path('/workspace/scratch/494839441414/frontier_free65_edge_preparation')
O = Path('/dev/shm/root_free65_preparation_review')
checks = []
def ck(name, value):
    checks.append({'name':name, 'pass':bool(value)})
    if not value:
        raise AssertionError(name)
def pin(raw):
    if isinstance(raw,str): raw=raw.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(), 'bytes':len(raw), 'sha256':hashlib.sha256(raw).hexdigest()}
def rd(n): return (P/n).read_text()
def js(n): return json.loads(rd(n))
def pinfile(path):
    size=path.stat().st_size
    g=hashlib.sha1(b'blob '+str(size).encode()+b'\0'); s=hashlib.sha256(); total=0
    with path.open('rb') as f:
        while True:
            b=f.read(1048576)
            if not b: break
            g.update(b);s.update(b);total+=len(b)
    return {'git_blob':g.hexdigest(),'bytes':total,'sha256':s.hexdigest()}

def main():
    bindings,boundary=js('BINDINGS.json'),js('BOUNDARY.json')
    texts={'worker':rd('extract_free65_edges.py'),'runner':rd('run_once.py')}
    old={'worker':rd('history/extract_selected16.py'),'runner':rd('history/run_once.py')}
    for name in texts:
        ck(name+' exact pin',pin(texts[name])==bindings[name]==boundary[name])
        ast.parse(texts[name]); ck(name+' AST parse only',True)
        iv=js('WORKER_WHOLE_INVERSE.json' if name=='worker' else 'RUNNER_WHOLE_INVERSE.json')
        ck(name+' predecessor pin',pin(old[name])==iv['baseline'])
        ck(name+' current inverse pin',pin(texts[name])==iv['current'])
        ol=old[name].splitlines(keepends=True); nl=texts[name].splitlines(keepends=True)
        f=list(ol)
        for e in reversed(iv['edits']):
            ck(name+' old span '+str(e['old_start_line']),''.join(ol[e['old_start_line']:e['old_end_line']])==e['old'])
            f[e['old_start_line']:e['old_end_line']]=e['new'].splitlines(keepends=True)
        ck(name+' whole forward',''.join(f)==texts[name])
        b=list(nl)
        for e in reversed(iv['edits']):
            ck(name+' new span '+str(e['new_start_line']),''.join(nl[e['new_start_line']:e['new_end_line']])==e['new'])
            b[e['new_start_line']:e['new_end_line']]=e['old'].splitlines(keepends=True)
        ck(name+' whole reverse',''.join(b)==old[name])
    api=js('COMPLETE_PYTHON_API.json')['records']
    ck('35 complete Python blocks',len(api)==35)
    for row in api:
        key=row['source']; full=row['full']; label=key+'.'+row['name']
        ck(label+' full current body',full in texts[key])
        ck(label+' full body pin',pin(full)==row['pin'])
        if row.get('predecessor_full') is not None:
            ck(label+' predecessor body',row['predecessor_full'] in old[key])
            ck(label+' predecessor body pin',pin(row['predecessor_full'])==row['predecessor_pin'])
        if row.get('unchanged_from_predecessor'):
            ck(label+' exact unchanged body',full==row['predecessor_full'])
    refs=js('COMPLETE_REFERENCE_API.json')['records']
    for row in refs:
        raw=(P/row['path']).read_bytes()
        ck(row['path']+' full reference pin',pin(raw)==row['pin'])
        ck(row['path']+' complete reference body',raw.decode()==row['full'])
    ck('full boundary input contract',bindings['inputs']==boundary['inputs'])
    ck('full limits contract',bindings['limits']==boundary['limits'])
    ck('14 exact inputs',len(bindings['inputs'])==14)
    total=0
    for key,desc in bindings['inputs'].items():
        path=Path(desc['path'])
        ck(key+' canonical regular input',path.is_file() and not path.is_symlink() and path.resolve()==path)
        observed=pinfile(path);ck(key+' complete input identity',observed==desc['pin']);total+=observed['bytes']
    ck('bounded inputs',total<=bindings['limits']['input_total_bytes'])
    ck('inert bindings',bindings['ready'] is False and bindings['source_review'] is None and bindings['control_review'] is None)
    for label,path in [('activation',P/'ACTIVATION.json'),('worker output',Path(bindings['output'])),('host output',Path(bindings['host_output']))]:
        ck(label+' absent latch',not path.exists() and not path.is_symlink())
    worker=ast.parse(texts['worker']); imports=[]
    for n in ast.walk(worker):
        if isinstance(n,ast.Import): imports.extend(x.name for x in n.names)
        elif isinstance(n,ast.ImportFrom): imports.append(n.module)
    ck('worker standard-library imports only',set(imports)=={'pathlib','collections','argparse','hashlib','json','os','re','stat','sys','time'})
    forbidden={'eval','exec','__import__','compile','future','forced','query','classify'}
    calls={n.func.id for n in ast.walk(worker) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name)}
    ck('no dynamic import or old recurrence call',not(calls&forbidden))
    ck('one runner child launch',texts['runner'].count('subprocess.Popen(')==1)
    ck('both carry values explicit','for eta in (0, 1):' in texts['worker'])
    ck('terminal negatives forbidden',"require(not levels[-1]['rows'], 'No new terminal65 negative source row')" in texts['worker'])
    report={'schema':'p196-free65-root-independent-preparation-comparison-v1','checks_passed':len(checks),'checks':checks,'source_blocks':35,'input_files':14,'input_bytes':total,'reference_files':len(refs),'worker':bindings['worker'],'runner':bindings['runner'],'bindings':pin(rd('BINDINGS.json')),'worker_imports':0,'worker_invocations':0,'runner_invocations':0,'scalar_substitutions':0,'query_calls':0,'Lean_invocations':0}
    (O/'COMPARISON.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ['checks_passed','source_blocks','input_files','input_bytes','reference_files']}))
if __name__=='__main__':
    try: main()
    except Exception as e:
        (O/'CHECKER_FAILURE.json').write_text(json.dumps({'error':str(e),'checks':checks},indent=2)+'\n')
        raise
