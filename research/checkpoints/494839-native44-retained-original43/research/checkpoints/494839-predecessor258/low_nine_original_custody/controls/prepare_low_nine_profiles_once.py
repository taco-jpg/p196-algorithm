from pathlib import Path
import ast, copy, hashlib, json, os, re, shutil

R = Path('/workspace/scratch/494839441414')
P = R / 'runtime_pending/actual_continuation/phase5_three_one'
B = R / 'runtime_pending/actual_continuation/low_nine_profiles'
A = R / 'semantic_pending/return_five_six_trap/low_nine_profiles_packet'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(p, b):
    with p.open('xb') as f: f.write(b); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes() == b
def dump(p, v): write(p, (json.dumps(v, indent=2)+'\n').encode())

assert not B.exists(), 'preparation already exists; reconcile'
h = read(A/'HANDOFF.json')
assert pin((A/'HANDOFF.json').read_bytes())['git_blob'] == '56775c359755dd5eb4994afd21dc63962aa033a6'
for f,k in [('INDEX.json','index'),('COMPLETE_API.json','api'),('COMPARISON.json','comparison'),('NATIVE_PROJECTION.json','native_projection')]:
    assert pin((A/f).read_bytes()) == h[k]
for path,expected in read(A/'INDEX.json')['files'].items():
    assert pin((A/path).read_bytes()) == expected
comparison = read(A/'COMPARISON.json')
assert comparison['passed'] == 1044 and comparison['failed'] == 0
api = read(A/'COMPLETE_API.json')
assert api['counts'] == {'own':19,'called':145,'whole_sources':18,'prints':14}
texts = {x['module']:x for x in api['whole_sources']}
for x in texts.values(): assert pin(x['source_text'].encode()) == x['pin'] == pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s = x['span']
    assert texts[x['module']]['source_text'][s['char_start']:s['char_end']] == x['full'] == x['type']+x['separator']+x['body']
    for k in ['full','type','body']: assert pin(x[k].encode()) == x[k+'_pin']
projection = read(A/'NATIVE_PROJECTION.json')
assert projection['scope'] == {'subjects':2,'pending_dependencies':1,'accepted_originals':58,'modules':61,'audits':14}
subjects = projection['subjects']
assert subjects == h['sources'] and len(subjects) == 2
assert [s['source']['git_blob'] for s in subjects] == ['136d4fb25d12eb54935a1bcb09af9eb8c7f1f531','06425a8cc31e14df72f39b3374b1b6540845f776']
new_modules = [s['module'] for s in subjects]
g = projection['complete_import_map']
for s in subjects:
    source = Path(s['path']).read_bytes()
    assert pin(source) == s['source'] == texts[s['module']]['pin']
    assert re.findall(r'^import (\S+)',source.decode(),re.M) == g[s['module']]
    for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
        assert not (R/parent/Path(*s['module'].split('.')).with_suffix('.olean')).exists()

trap_base = R/'runtime_pending/actual_continuation/low_nine_trap'
trap_rows = read(trap_base/'ACCEPTED_ORIGINALS.json')
assert len(trap_rows) == len(projection['pending_dependencies']) == 1
trap = trap_rows[0]; pending = projection['pending_dependencies'][0]
assert trap['module'] == pending['module'] and trap['source'] == pending['source']
assert trap['authentication'] == pin((trap_base/'AUTHENTICATION.json').read_bytes())
assert read(trap_base/'AUTHENTICATION.json')['accepted_count'] == 1
assert trap['process'] == pin((trap_base/'local_low_nine_trap_attempt01/source_0/RESULT.json').read_bytes())
assert read(trap_base/'local_low_nine_trap_attempt01/source_0/RESULT.json')['status'] == 'PASS'
rows_map = {x['module']:copy.deepcopy(x) for x in projection['accepted_rows']}
assert len(rows_map) == 58 and trap['module'] not in rows_map
rows_map[trap['module']] = copy.deepcopy(trap)
order = [m for m in projection['dependency_order'] if m not in new_modules] + new_modules
assert len(order) == len(set(order)) == 61 and set(order) == set(g)
rows = [rows_map[m] for m in order[:-2]]
assert len(rows) == 59
for i,m in enumerate(order): assert all(d == 'Std' or d in order[:i] for d in g[m])

path_bindings = []
hydration_pool = {}
hydration_files = ['runtime_pending/checkpoint249/ROOT_CP248_ORIGINAL_HYDRATION.json','runtime_pending/checkpoint248/ROOT_LOW_THIRD_HYDRATION.json','runtime_pending/checkpoint253/RETURN_SIX_FOURTEEN_ROOT_ORIGINAL_HYDRATION.json']
for q in hydration_files:
    hp = R/q; hj = read(hp)
    assert hj['compiler_invocations'] == hj['accepted_replays'] == 0
    for original in hj['installed']: hydration_pool[original['module']] = (original,pin(hp.read_bytes()))
for i,row in enumerate(rows):
    original_path = Path(row['path'])
    assert pin(original_path.read_bytes()) == row['object']
    if original_path.stat().st_mode & 0o222:
        accepted,hp = hydration_pool[row['module']]
        assert accepted['object'] == row['object'] and accepted['source'] == row['source']
        cp = Path(accepted['path'])
        assert pin(cp.read_bytes()) == row['object'] and cp.stat().st_mode & 0o222 == 0
        binding = {'module':row['module'],'author_original_row':copy.deepcopy(row),'accepted_read_only_row':accepted,'hydration':hp,'original_mode_preserved':original_path.stat().st_mode&0o777}
        path_bindings.append(binding); rows[i]['path'] = str(cp); rows[i]['runtime_path_binding'] = binding
    p = Path(rows[i]['path'])
    assert pin(p.read_bytes()) == row['object'] and p.stat().st_mode & 0o777 == 0o444
    if row['module'] in texts:
        expected = row.get('source')
        assert texts[row['module']]['pin'] == expected if expected else texts[row['module']]['pin']['sha256'] == row['source_sha256']
assert len(path_bindings) == 9
assert api['prints'] == projection['prints']
assert [len([p for p in api['prints'] if p['module']==s['module']]) for s in subjects] == [11,3]
assert shutil.disk_usage(R).free >= 120*1024*1024

scope = {'subjects':2,'original_imports':59,'total_modules':61,'prints':14,'old_source_compiles':0,'original_endpoint_requests':0}
cfg0 = read(P/'CONFIG.json'); cfg = copy.deepcopy(cfg0)
cfg['schema'] = 'p196-local-low-nine-profiles-v1'; cfg['scope'] = scope
cfg['authorization'] = {'text':'Standing Root authorization selects the exact sealed Semantic LowNineProfiles pair. The author pending LowNineTrap is now independently accepted; its complete original is reused with the other58 accepted imports. All59 raw identities are verified, source limits1200s/6GiB/one thread remain fixed, and isolated imports use exact read-only hardlinks. Only the two new subjects are invoked.', 'source_handoff':pin((A/'HANDOFF.json').read_bytes()), 'source_api':h['api'], 'source_scope':h['native_projection'], 'source_comparison':h['comparison'], 'scope':scope, 'completed_pending_supplier':{'author_snapshot':pending,'accepted_original':trap,'accepted_rows':pin((trap_base/'ACCEPTED_ORIGINALS.json').read_bytes())}}
cfg['sources'] = [{'module':s['module'],'source_file':s['path'],'pin':s['source'],'prints':[p['name'] for p in api['prints'] if p['module']==s['module']],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[m for m in g[s['module']] if m in new_modules]} for s in subjects]
assert cfg['limits'] == {'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr = {'schema':'p196-low-nine-profiles-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':g,'accepted_rows':rows,'source_scope':h['native_projection'],'author_pending_snapshot':projection['pending_dependencies']}
imp = {'schema':'p196-low-nine-profiles-originals-v1','status':'EXACT_59_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_projection':h['native_projection'],'accepted_rows_preserved_whole':True,'author_pending_supplier_now_accepted':trap}}
old = (P/'run_local_phase5_three_one_once.py').read_text(); new = old
ed = [('actual_continuation/phase5_three_one"','actual_continuation/low_nine_profiles"'),('local_phase5_three_one_attempt01','local_low_nine_profiles_attempt01'),('p196-local-phase5-three-one-','p196-local-low-nine-profiles-'),('EXACT_28_ORIGINALS','EXACT_59_ORIGINALS'),('==28','==59'),('sum(len(s["prints"]) for s in config["sources"])==13','sum(len(s["prints"]) for s in config["sources"])==14'),('    with copied.open("xb") as out:out.write(data);out.flush();os.fsync(out.fileno())\n    os.chmod(copied,0o444)','    assert pin(data)==original["object"] and Path(original["path"]).stat().st_mode&0o777==0o444\n    os.link(original["path"],copied)\n    assert os.path.samefile(original["path"],copied)'),('SINGLE_OBJECT_ROOT_EXACT_ORIGINAL_COPY','SINGLE_OBJECT_ROOT_EXACT_READ_ONLY_ORIGINAL_LINKS')]
for a,b in ed: assert a in new; new = new.replace(a,b)
back = new
for a,b in reversed(ed): back = back.replace(b,a)
assert back == old; ast.parse(new)
B.mkdir(); dump(B/'CURRENT_PATH_BINDINGS.json',path_bindings); dump(B/'CONFIG.json',cfg); dump(B/'PROJECTION.json',pr); dump(B/'IMPORTS.json',imp)
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json']:
    write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'COMPLETED_PENDING_SUPPLIER.json',{'author_pending_snapshot':pending,'accepted_original':trap,'authentication':pin((trap_base/'AUTHENTICATION.json').read_bytes()),'accepted_rows':pin((trap_base/'ACCEPTED_ORIGINALS.json').read_bytes())})
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_low_nine_profiles_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
