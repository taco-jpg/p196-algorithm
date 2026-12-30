#!/usr/bin/env python3
"""Replay the one new exact a1 first-bit object and audit its eight new public theorems."""
from pathlib import Path
import importlib.util, json, os, re, traceback

ROOT = Path('/workspace/scratch/2fda1e9ac317').resolve()
BASE = ROOT / 'cap-pzero-aone001'
EIGHTEEN = ROOT / 'native-eighteen'
spec = importlib.util.spec_from_file_location('ordered_gate_helpers', EIGHTEEN/'resume_gate_006.py')
h = importlib.util.module_from_spec(spec)
spec.loader.exec_module(h)
g = h.g
PLAN = json.loads((EIGHTEEN/'gate-plan-012.json').read_text())
g.PLAN = PLAN
g.LIMIT = PLAN['strict_limits']
g.SOURCES = BASE/'sources'
g.LIB = BASE/'replay-lib001'
g.RUN = BASE/'same-object003'
g.ENV['LEAN_PATH'] = str(g.LIB)
g.ENV['PATH'] = str(Path(PLAN['compiler']['path']).parent) + os.pathsep + os.environ['PATH']

def main():
    assert __debug__ and not g.RUN.exists()
    manifests = [BASE/'same-object-next-bit-input.json']
    manifest = json.loads(manifests[0].read_text())
    rows = manifest['modules']
    assert len(rows) == 1
    for key in ['compiler','checker']:
        assert g.hashlib.sha256(Path(PLAN[key]['path']).read_bytes()).hexdigest() == PLAN[key]['sha256']
    parent_rows = manifest['parent_objects']['complete_readonly_dependency_objects']
    assert len(parent_rows) == 128
    snapshot = {}
    available = set()
    for item in parent_rows:
        path = g.LIB/(item['module'].replace('.','/')+'.olean')
        g.checked_file(path,item['identity'])
        snapshot[str(path)] = item['identity']
        available.add(item['module'])
    prepared = []
    public_names_so_far = set()
    for r in rows:
        strict_path = Path(r['strict_result_path'])
        assert g.pin(strict_path.read_bytes()) == r['strict_result']
        strict = json.loads(strict_path.read_text())
        assert strict['status'] == 'STRICT_PASS_ONLY' and strict['exit_code'] == 0 and not strict['wall_timeout']
        assert strict['source'] == r['source'] and strict['object'] == r['object']
        assert strict['compiler']['sha256'] == PLAN['compiler']['sha256']
        assert strict['limits'] == PLAN['strict_limits'] and '-DwarningAsError=true' in strict['command']
        source = Path(r['source_path'])
        obj = g.LIB/(r['module'].replace('.','/')+'.olean')
        g.checked_file(source,r['source']);g.checked_file(obj,r['object'])
        snapshot[str(obj)] = r['object']
        log = strict_path.parent/'strict-build.log'
        assert g.pin(log.read_bytes()) == strict['log']
        text = source.read_text()
        imports = re.findall(r'^import\s+(\S+)\s*$',text,re.M)
        assert all(x in available for x in imports), (r['module'],imports)
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',text,re.M)
        namespaces = re.findall(r'^namespace\s+(\S+)\s*$',text,re.M)
        assert len(namespaces) == 1
        public = re.findall(r'^theorem\s+([A-Za-z0-9_]+)\b',text,re.M)
        endpoints = [namespaces[0]+'.'+name for name in public]
        selected = re.findall(r'^#print axioms\s+(\S+)\s*$',text,re.M)
        assert selected == r['printed_public_endpoints']
        selected = [n if '.' in n else namespaces[0]+'.'+n for n in selected]
        assert set(selected) <= public_names_so_far | set(endpoints)
        public_names_so_far.update(endpoints)
        strict_axioms = h.ordered_axiom_map(log,selected)
        assert selected == endpoints
        prepared.append({'module':r['module'],'source':str(source),'source_pin':r['source'],
                         'object':str(obj),'object_pin':r['object'],'strict_result':r['strict_result'],
                         'strict_log':strict['log'],'strict_axioms':strict_axioms,'imports':imports,'selected_endpoints':selected,
                         'audited_public_theorems':endpoints,'status':'PENDING','stages':[]})
        available.add(r['module'])
    assert len(snapshot) == 129
    g.RUN.mkdir()
    state = {'schema':'p196.native.pzero-aone-next-bit.same-object-gate.v1','status':'RUNNING',
             'driver':g.pin(Path(__file__).read_bytes()),
             'manifest_pins':[g.pin(p.read_bytes()) for p in manifests],
             'compiler':PLAN['compiler'],'checker':PLAN['checker'],
             'limits':PLAN['strict_limits'],'allowed_axioms':PLAN['allowed_axioms'],
             'base_input_objects':128,'all_input_objects':129,
             'strict_compilation_repeated':0,'proof_invocations':0,
             'completed':0,'targets':prepared,'actual196_resolved':False}
    g.save('result.json',state)
    try:
        for i,r in enumerate(prepared):
            r['status'] = 'RUNNING'
            g.save('result.json',state)
            replay = g.stage(f'official-replay-{i:02}',[PLAN['checker']['path'],r['module']])
            state['proof_invocations'] += 1
            r['stages'].append(replay)
            g.save('result.json',state)
            if replay['status'] != 'passed':
                r['status']='FAILED_REPLAY';state['status']='FAILED';g.save('result.json',state);return
            audit = g.RUN/f'Audit{i:02}.lean'
            audit.write_text('import '+r['module']+'\n'+''.join('#print axioms '+n+'\n' for n in r['audited_public_theorems']))
            audit.chmod(0o444)
            run = g.stage(f'imported-audit-{i:02}',[PLAN['compiler']['path'],'-j1','-DwarningAsError=true',str(audit)])
            state['proof_invocations'] += 1
            r['stages'].append(run)
            g.save('result.json',state)
            if run['status'] != 'passed':
                r['status']='FAILED_IMPORTED_AUDIT';state['status']='FAILED';g.save('result.json',state);return
            r['imported_axioms'] = h.ordered_axiom_map(Path(run['log']),r['audited_public_theorems'])
            assert r['imported_axioms'] == r['strict_axioms']
            g.checked_file(Path(r['source']),r['source_pin'])
            g.checked_file(Path(r['object']),r['object_pin'])
            r['status']='PASSED';r['same_object_after_replay_and_audit']=True
            state['completed'] += 1
            g.save('result.json',state)
            print(json.dumps({'module':r['module'],'status':'PASSED','public_theorems':len(r['audited_public_theorems'])}),flush=True)
        for path,value in snapshot.items():g.checked_file(Path(path),value)
        state['input_objects_unchanged']=True
        state['status']='PASSED'
        state['audited_public_theorems']=sum(len(r['audited_public_theorems']) for r in prepared)
        state['selected_endpoint_count']=sum(len(r['selected_endpoints']) for r in prepared)
        g.save('result.json',state)
        print(json.dumps({'status':'PASSED','completed':state['completed'],'public_theorems':state['audited_public_theorems']}),flush=True)
    except BaseException:
        state['status']='FAILED_DRIVER';state['exception']=traceback.format_exc();g.save('result.json',state);raise

if __name__ == '__main__':
    main()
