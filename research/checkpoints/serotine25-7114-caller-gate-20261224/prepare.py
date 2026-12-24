#!/usr/bin/env python3
"""Restore the frozen 27-import context from original carriers. No Lean launch."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, importlib.util, io, json, os, subprocess, sys, tarfile, zipfile
sys.dont_write_bytecode = True

def sha(data): return hashlib.sha256(data).hexdigest()
def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True)+'\n')
def exact(path, pin):
    assert path.is_file() and not path.is_symlink(), str(path)
    b=path.read_bytes(); assert len(b)==pin['bytes'] and sha(b)==pin['sha256'], str(path)
    return b
def load_module(name, path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def normalize(name):
    while name.startswith('./'): name=name[2:]
    p=PurePosixPath(name)
    assert name and not p.is_absolute() and '..' not in p.parts, name
    return str(p)
def members(data):
    rows={}
    if zipfile.is_zipfile(io.BytesIO(data)):
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            assert z.testzip() is None
            for i in z.infolist():
                if i.is_dir(): continue
                n=normalize(i.filename); assert n not in rows,n; rows[n]=z.read(i)
    else:
        with tarfile.open(fileobj=io.BytesIO(data),mode='r:*') as t:
            for i in t.getmembers():
                if i.isdir(): continue
                assert i.isfile(), 'Archive links or devices rejected'
                n=normalize(i.name); assert n not in rows,n; rows[n]=t.extractfile(i).read()
    return rows
def read_control(packet, expected):
    raw=(packet/'control.json').read_bytes();assert sha(raw)==expected
    c=json.loads(raw)
    assert c['schema']=='p196-r25-raw7114-one-module-two-endpoints-v1'
    assert c['new_modules']==1 and c['new_endpoints']==2 and c['accepted_import_count']==27
    assert c['dependency_compilations']==c['dependency_replays']==0
    for path,pin in c['files'].items():
        assert '..' not in PurePosixPath(path).parts and not Path(path).is_absolute()
        exact(packet/path,pin)
    return c

def prepare(args):
    packet=args.packet.resolve();repo=args.repo.resolve();out=args.output.resolve()
    c=read_control(packet,args.expected_control)
    assert not out.exists(), 'Use a fresh staging directory'
    out.mkdir(parents=True)
    save(out/'control.json',c)
    # Preserve the original byte representation, not a rewritten control.
    (out/'control.json').write_bytes((packet/'control.json').read_bytes())
    policy=load_module('fixed_lean_source',packet/'lean_source.py')
    archives={};fetched=set();archive_records={};local={}
    if args.local_originals:
        assert os.environ.get('GITHUB_ACTIONS')!='true', 'Local transport is data-only'
        local=json.loads(args.local_originals.read_bytes())
    for key,pin in c['archives'].items():
        if key in local:
            data=Path(local[key]).read_bytes()
            permitted=[pin]+pin.get('local_original_alternatives',[])
            assert any(sha(data)==p['sha256'] and len(data)==p['bytes'] for p in permitted), key
        else:
            commit=pin['commit']
            if commit not in fetched:
                exists=subprocess.run(['git','cat-file','-e',commit+'^{commit}'],cwd=repo,
                                      stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
                if not exists: subprocess.run(['git','fetch','--no-tags','--depth=1','origin',commit],cwd=repo,check=True)
                fetched.add(commit)
            chunks=[]
            for part in pin['parts']:
                b=subprocess.check_output(['git','show',commit+':'+part['path']],cwd=repo)
                assert len(b)==part['bytes'] and sha(b)==part['sha256'], (key,part['path'])
                chunks.append(b)
            data=b''.join(chunks)
            assert len(data)==pin['bytes'] and sha(data)==pin['sha256'],key
        archives[(key,)]=members(data)
        archive_records[key]={'bytes':len(data),'sha256':sha(data),'commit':pin['commit'],
                              'transport':'local-original-data-only' if key in local else 'immutable-git-carrier'}
    def read(loc):
        chain=(loc['archive'],)
        for nested in loc.get('nested',[]):
            nextchain=chain+(nested,)
            if nextchain not in archives: archives[nextchain]=members(archives[chain][normalize(nested)])
            chain=nextchain
        b=archives[chain][normalize(loc['member'])]
        assert sha(b)==loc['sha256'] and len(b)==loc['bytes'],loc['member']
        return b
    contexts={}
    for key,loc in c['contexts'].items():
        b=read(loc);contexts[key]=json.loads(b)
        target=out/'original-contexts'/key
        target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(b)
    rootctx=contexts['root44-after.json']
    assert rootctx['status']=='passed'
    rootrows={**rootctx['inherited_product_sets'],**rootctx['new_modules']}
    r94=contexts['r94-selected-imports.json'];assert r94['status']=='EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE'
    assert r94['accepted_dependency_rebuilds']==r94['accepted_dependency_replays']==0
    assert not r94['replay_ledger_written']
    assert contexts['root38-report.json']['status']=='passed'
    assert contexts['root-forward-report.json']['status']=='passed'
    bindings={};work=out/'work'
    for module,row in c['imports'].items():
        source=read(row['source']);obj=read(row['object'])
        assert policy.imports(source.decode())==row['imports'],module
        if row['context_kind']=='ORIGINAL_ROOT_ACCEPTED_CONTEXT':
            old=rootrows[module]
            assert old['source_sha256']==sha(source) and old['object_sha256']==sha(obj),module
            assert old==row['original_context_record'],module
        elif row['context_kind']=='R94_ORIGINAL_SELECTED_IMPORT':
            old=r94['module_bindings'][module]
            assert old['source']['sha256']==sha(source) and old['object']['sha256']==sha(obj),module
            assert old==row['original_context_record'],module
        elif row['context_kind']=='R94_ORIGINAL_TARGET_ONLY':
            old=contexts[row['context_file']]
            assert old['status']=='passed' and old['module']==module and old['same_object_preserved']
            assert old['source']['sha256']==sha(source) and old['object']['sha256']==sha(obj)
            assert old['target_lake_trace'] is None and old['canonical_accepted_module_key'] is None
            for name,pin in old['actual_stage_receipts'].items():
                b=read(row['original_stage_files'][name]);assert sha(b)==pin['sha256'] and len(b)==pin['bytes']
                if name.endswith('.json'): assert json.loads(b).get('returncode',json.loads(b).get('exit_code'))==0
        elif row['context_kind']=='R89_ORIGINAL_TARGET_ONLY':
            original=contexts[row['context_file']]
            target=next(x for x in original['targets'] if x['module']==module)
            assert target['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS'
            assert target['source_sha256']==sha(source) and target['object_sha256']==sha(obj)
            assert len(target['stages'])==3
            for stage in target['stages']:
                assert stage['returncode']==0 and stage['object_sha256']==sha(obj)
                if stage['stage']!='compile': assert stage['input_object_sha256']==sha(obj)
        elif row['context_kind']=='R89_ORIGINAL_TRANSPORT':
            original=contexts[row['context_file']]
            target=next(x for x in original['targets'] if x['module']==module)
            assert target['status']=='PASSED'
            assert target['source_sha256']==sha(source) and target['object_sha256']==sha(obj)
        else: raise ValueError('Unknown original context kind')
        for suffix,b in [('.lean',source),('.olean',obj)]:
            p=work/(module.replace('.','/')+suffix);p.parent.mkdir(parents=True,exist_ok=True)
            assert not p.exists();p.write_bytes(b)
        if row.get('trace'):
            b=read(row['trace']);p=out/'original-traces'/(module.replace('.','/')+'.trace')
            p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
        bindings[module]={'source_sha256':sha(source),'object_sha256':sha(obj),
                          'context_kind':row['context_kind'],'original_context_record':row.get('original_context_record'),
                          'original_replay_key':row['original_replay_key'],
                          'original_trace_sha256':row['trace']['sha256'] if row.get('trace') else None}
    assert len(bindings)==27
    target=c['target'];source=exact(repo/target['source_path'],{'sha256':target['source_sha256'],'bytes':target['source_bytes']})
    audit=exact(repo/target['audit_path'],{'sha256':target['audit_sha256'],'bytes':target['audit_bytes']})
    for data,imports in [(source,target['imports']),(audit,[target['module']])]:
        clean=policy.strip(data.decode())
        assert not list(policy.banned_matches(clean))+list(policy.meta_matches(clean))
        assert policy.imports(data.decode())==imports
    pending=list(target['imports']);seen=set()
    while pending:
        module=pending.pop()
        if not module.startswith('P196.') or module in seen: continue
        assert module in c['imports'];seen.add(module);pending.extend(c['imports'][module]['imports'])
    assert seen==set(bindings), 'No missing or unused accepted project modules'
    p=work/(target['module'].replace('.','/')+'.lean');p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(source)
    (work/'ImportedAudit.lean').write_bytes(audit)
    before={'status':'EXACT_ORIGINAL_27_IMPORTS_STAGED','source_commit':os.environ.get('GITHUB_SHA'),
            'dependencies':bindings,'original_archives':archive_records,'new_module':target['module'],
            'native_invocations':0,'old_proof_compilations':0,'old_proof_replays':0,'fabricated_traces':0,
            'local_data_only':bool(local)}
    save(out/'before.json',before)
    print(json.dumps({'status':before['status'],'imports':27,'native_invocations':0,'local_data_only':bool(local)}))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);ap.add_argument('--packet',type=Path,required=True)
    ap.add_argument('--output',type=Path,required=True);ap.add_argument('--expected-control',required=True)
    ap.add_argument('--local-originals',type=Path);a=ap.parse_args()
    try: prepare(a)
    except Exception as e:
        if a.output.exists():save(a.output/'preparation-failure.json',{'status':'FAILED','error':repr(e),'native_invocations':0})
        raise
