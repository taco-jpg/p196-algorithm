from pathlib import Path
import ast, copy, hashlib, json, os, re, shutil

R = Path('/workspace/scratch/494839441414')
P = R / 'runtime_pending/actual_continuation/phase5_three_one'
B = R / 'runtime_pending/actual_continuation/low_nine_profiles_repair'
A = R / 'semantic_pending/return_five_six_trap/low_nine_repair/packet'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(p, b):
    with p.open('xb') as f: f.write(b); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes() == b
def dump(p, v): write(p, (json.dumps(v, indent=2)+'\n').encode())

assert not B.exists(), 'preparation already exists; reconcile'
h = read(A/'HANDOFF.json')
assert pin((A/'HANDOFF.json').read_bytes())['git_blob'] == '9baf8e6230a12fb507aec8a21e54b429f4c287da'
for f, k in [('INDEX.json','index'), ('COMPLETE_API.json','api'), ('COMPARISON.json','comparison'), ('NATIVE_PROJECTION.json','native_projection'), ('WHOLE_INVERSE.json','inverse')]:
    assert pin((A/f).read_bytes()) == h[k]
for path, expected in read(A/'INDEX.json')['files'].items():
    assert pin((A/path).read_bytes()) == expected
comparison = read(A/'COMPARISON.json')
assert comparison['passed'] == 1024 and comparison['failed'] == 0
api = read(A/'COMPLETE_API.json')
assert api['counts'] == {'own':6, 'called':158, 'whole_sources':18, 'prints':3}
texts = {x['module']:x for x in api['whole_sources']}
for x in texts.values(): assert pin(x['source_text'].encode()) == x['pin'] == pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s = x['span']
    assert texts[x['module']]['source_text'][s['char_start']:s['char_end']] == x['full'] == x['type']+x['separator']+x['body']
    for k in ['full','type','body']: assert pin(x[k].encode()) == x[k+'_pin']
projection = read(A/'NATIVE_PROJECTION.json')
assert projection['scope'] == {'subjects':1,'accepted_originals':60,'modules':61,'audits':3}
subject = projection['subjects'][0]; module = subject['module']
assert subject['source'] == h['source'] and subject['path'] == h['path']
assert subject['source']['git_blob'] == '828f43176b6a01abc4c2eb0a0686f624a69127d1'
source = Path(subject['path']).read_bytes()
assert pin(source) == subject['source'] == texts[module]['pin']
prior=R/'runtime_pending/actual_continuation/low_nine_profiles';failed=prior/'local_low_nine_profiles_attempt01/source_1'
inv=read(A/'WHOLE_INVERSE.json');prior_result=read(failed/'RESULT.json')
assert prior_result['status']=='FAILURE' and prior_result['object'] is None and not prior_result['adoptable_object']
assert pin((failed/'RESULT.json').read_bytes())==projection['original_failed_result']
assert inv['before_text'].encode()==(failed/'SOURCE.lean.txt').read_bytes() and pin(inv['before_text'].encode())==inv['before']
assert inv['after_text'].encode()==source and inv['after']==subject['source'] and len(inv['regions'])==4
forward=inv['before_text']
for r in reversed(inv['regions']):
    assert forward[r['before_start']:r['before_end']]==r['before']=='' and r['after'].strip().startswith('change ')
    forward=forward[:r['before_start']]+r['after']+forward[r['before_end']:]
assert forward==inv['after_text']
backward=forward
for r in reversed(inv['regions']):backward=backward[:r['after_start']]+r['before']+backward[r['after_end']:]
assert backward==inv['before_text']
previous_api=read(prior/'AUTHOR_COMPLETE_API.json')
old_types={x['qualified_name']:x['type'] for x in previous_api['own'] if x['module']==module}
assert old_types=={x['qualified_name']:x['type'] for x in api['own']} and len(old_types)==6
prior_history={'failed_result':pin((failed/'RESULT.json').read_bytes()),'failed_stdout':pin((failed/'STDOUT.txt').read_bytes()),'authentication':pin((prior/'AUTHENTICATION.json').read_bytes()),'accepted_algebra_rows':pin((prior/'ACCEPTED_ORIGINALS.json').read_bytes()),'whole_source_inverse':h['inverse']}

g = projection['complete_import_map']; order = projection['dependency_order']; rows = copy.deepcopy(projection['accepted_rows'])
path_bindings = []
hydration_pool = {}
for q in ['runtime_pending/checkpoint253/RETURN_SIX_FOURTEEN_ROOT_ORIGINAL_HYDRATION.json']:
    hp = R/q; hj = read(hp)
    assert hj['compiler_invocations'] == hj['accepted_replays'] == 0
    for original in hj['installed']: hydration_pool[original['module']] = (original,pin(hp.read_bytes()))
for i,row in enumerate(rows):
    original_path = Path(row['path'])
    assert pin(original_path.read_bytes()) == row['object']
    if original_path.stat().st_mode & 0o222:
        accepted, hydration_pin = hydration_pool[row['module']]
        assert accepted['object'] == row['object'] and accepted['source'] == row['source']
        cp = Path(accepted['path'])
        assert pin(cp.read_bytes()) == row['object'] and cp.stat().st_mode & 0o222 == 0
        path_bindings.append({'module':row['module'],'author_original_row':copy.deepcopy(row),'accepted_read_only_row':accepted,'hydration':hydration_pin,'original_mode_preserved':original_path.stat().st_mode&0o777})
        rows[i]['path'] = str(cp)
        rows[i]['runtime_path_binding'] = path_bindings[-1]
assert len(path_bindings) == 0

assert len(order) == len(set(order)) == 61 and order[-1] == module
assert [x['module'] for x in rows] == order[:-1] and len(rows) == 60
assert re.findall(r'^import (\S+)', source.decode(), re.M) == g[module]
for i,m in enumerate(order): assert all(d == 'Std' or d in order[:i] for d in g[m])
for row in rows:
    p = Path(row['path'])
    assert pin(p.read_bytes()) == row['object'] and p.stat().st_mode & 0o222 == 0
    expected = row.get('source')
    if row['module'] in texts:
        assert texts[row['module']]['pin'] == expected if expected else texts[row['module']]['pin']['sha256'] == row['source_sha256']
prints = [x['name'] for x in api['prints'] if x['module'] == module]
assert prints == [x['name'] for x in projection['prints']] and len(prints) == 3
for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
    assert not (R/parent/Path(*module.split('.')).with_suffix('.olean')).exists()
assert shutil.disk_usage(R).free >= 120*1024*1024

scope = {'subjects':1,'original_imports':60,'total_modules':61,'prints':3,'old_source_compiles':0,'original_endpoint_requests':0}
cfg0 = read(P/'CONFIG.json'); cfg = copy.deepcopy(cfg0)
cfg['schema'] = 'p196-local-low-nine-profiles-repair-v1'; cfg['scope'] = scope
cfg['authorization'] = {'text':'Standing Root authorization selects this exact statement-preserving Actual repair after the observed three inlet rewrite diagnostics. Four explicit definitional annotations preserve every public type. All60 accepted originals, including Algebra136d, are reused only. Isolated imports use byte-verified read-only hardlinks to preserve disk capacity; source limits1200s/6GiB/one thread and every raw gate remain unchanged. Complete failed original history is retained.', 'source_handoff':pin((A/'HANDOFF.json').read_bytes()), 'source_api':h['api'], 'source_scope':h['native_projection'], 'source_comparison':h['comparison'], 'scope':scope}
cfg['authorization']['retained_prior_failure']=prior_history
cfg['sources'] = [{'module':module,'source_file':subject['path'],'pin':subject['source'],'prints':prints,'prior_status':'CHANGED_SOURCE_NOT_INVOKED_PRIOR_FAILURE_RETAINED','depends_on_subjects':[]}]
assert cfg['limits'] == {'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr = {'schema':'p196-low-nine-profiles-repair-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':g,'accepted_rows':rows,'source_scope':h['native_projection']}
imp = {'schema':'p196-low-nine-profiles-repair-originals-v1','status':'EXACT_60_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_projection':h['native_projection'],'accepted_rows_preserved_whole':True}}
old = (P/'run_local_phase5_three_one_once.py').read_text(); new = old
ed = [('actual_continuation/phase5_three_one"', 'actual_continuation/low_nine_profiles_repair"'), ('local_phase5_three_one_attempt01', 'local_low_nine_profiles_repair_attempt01'), ('p196-local-phase5-three-one-', 'p196-local-low-nine-profiles-repair-'), ('EXACT_28_ORIGINALS', 'EXACT_60_ORIGINALS'), ('==28', '==60'), ('sum(len(s["prints"]) for s in config["sources"])==13', 'sum(len(s["prints"]) for s in config["sources"])==3'), ('len(config["sources"])==2', 'len(config["sources"])==1'), ('len(passed)==2', 'len(passed)==1'), ('dependency_order"][:-2]', 'dependency_order"][:-1]'), ('    with copied.open("xb") as out:out.write(data);out.flush();os.fsync(out.fileno())\n    os.chmod(copied,0o444)', '    assert pin(data)==original["object"] and Path(original["path"]).stat().st_mode&0o777==0o444\n    os.link(original["path"],copied)\n    assert os.path.samefile(original["path"],copied)'), ('SINGLE_OBJECT_ROOT_EXACT_ORIGINAL_COPY', 'SINGLE_OBJECT_ROOT_EXACT_READ_ONLY_ORIGINAL_LINKS'), ('UNCHANGED_SOURCE_FIRST_INVOCATION_PENDING', 'CHANGED_SOURCE_FIRST_INVOCATION_PRIOR_FAILURE_RETAINED')]
for a,b in ed: assert a in new; new = new.replace(a,b)
back = new
for a,b in reversed(ed): back = back.replace(b,a)
assert back == old; ast.parse(new)
B.mkdir(); dump(B/'CURRENT_PATH_BINDINGS.json',path_bindings); dump(B/'CONFIG.json',cfg); dump(B/'PROJECTION.json',pr); dump(B/'IMPORTS.json',imp)
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json','WHOLE_INVERSE.json']:
    write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_low_nine_profiles_repair_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
