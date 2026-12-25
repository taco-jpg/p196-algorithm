from pathlib import Path, PurePosixPath
import ast, base64, hashlib, json, zlib
B=Path('/workspace/scratch/2fda1e9ac317');D=B/'recovered_after_checkpoint16/orbit_hosted19';C=D/'controls';R=B/'restored_after_native05/root_checkpoint25'
H=lambda b:hashlib.sha256(b).hexdigest()
raw=(D/'controls_packet.json').read_bytes()
assert len(raw)==3563074 and H(raw)=='0f6a9634fccfc57c00b8f2daeb261b4cc2034ea5f2e59b0a5c5d87f65602f5cb'
packet=json.loads(raw);assert len(packet['files'])==299
rr=(B/'cap_analysis/reviews/HOSTED19_CONTROLS_REVIEW.json').read_bytes()
assert H(rr)=='dcef48c0e3922eaa6e746b7afd74fe19b5a463749c04cd7244b7e2afc5a5ed8c'
review=json.loads(rr);assert review['status']=='SOURCE_CONTROL_REVIEW_PASS'
rows=[]
for name,item in packet['files'].items():
    p=PurePosixPath(name);assert not p.is_absolute() and '..' not in p.parts
    assert item['encoding']=='zlib-base64'
    data=zlib.decompress(base64.b64decode(item['body'],validate=True))
    assert H(data)==item['sha256'] and len(data)==item['bytes']
    f=C/name;assert f.is_file() and not f.is_symlink() and not f.stat().st_mode&0o222 and f.read_bytes()==data
    if name.endswith('.py'):ast.parse(data)
    rows.append({'path':name,'sha256':H(data),'bytes':len(data)})
plan=json.loads((C/'native_plan.json').read_bytes())
assert H((C/'native_plan.json').read_bytes())==review['plan_sha256']=='bb33963b2039f0fa45e3446c7a66de61788373f265991554feea0f709fb511df'
assert H((C/'native_gate.py').read_bytes())==review['controller_sha256']=='d3a1ede96708a3b3f108ce995eceb8375aa04a7bff86e25df3f6531effe0f50d'
delta=json.loads((C/'CONTROL_DELTA_HOSTED19.json').read_bytes());oldroot=B/'recovered_after_checkpoint16/orbit_hosted18/controls'
old=json.loads((oldroot/'native_plan.json').read_bytes());text=(oldroot/'native_gate.py').read_text()
for c in delta['changes']:
    assert text.count(c['old'])==c['count'];text=text.replace(c['old'],c['new'])
assert text==(C/'native_gate.py').read_text() and len(delta['foundation_fields'])==55
for key in delta['foundation_fields']:assert plan[key]==old[key]
assert len(plan['modules'])==270 and len(old['modules'])==264
assert all(plan['modules'][n]==v for n,v in old['modules'].items())
assert len(plan['targets'])==15 and sum(len(v['endpoints']) for v in plan['targets'].values())==43
assert plan['target_order']==old['target_order'][6:]
reg=json.loads((R/'ACCEPTED_PAIR_REGISTRY.json').read_bytes());prior={(x['module'],x['source_sha256'],x['object_sha256']) for x in reg['pairs']}
assert len(prior)==284 and all((n,v['source_sha256'],v['object_sha256']) in prior for n,v in plan['modules'].items())
inventory=json.loads((D/'STATIC_MATERIALIZATION_AUDIT.json').read_bytes())['readonly_pair_inventory'];assert len(inventory)==270
for row in inventory:
    for kind in ('source','object'):
        d=row[kind];f=Path(d['path']);assert f.is_file() and not f.is_symlink() and not f.stat().st_mode&0o222
        assert f.stat().st_size==d['bytes'] and H(f.read_bytes())==d['sha256']==plan['modules'][row['module']][kind+'_sha256']
seen=set(plan['modules'])
for n in plan['target_order']:
    b=plan['targets'][n];data=(C/b['control_source']).read_bytes();assert H(data)==b['source_sha256']
    imports=[v for line in data.decode().splitlines() if line.startswith('import ') for v in line[7:].split()]
    assert imports==b['imports'] and all(x in seen for x in imports if x.startswith('P196.'))
    assert len([l for l in data.decode().splitlines() if l.strip().startswith('#print axioms ')])==len(b['endpoints'])
    if n!=plan['target_order'][0]:assert b==old['targets'][n]
    seen.add(n)
n=plan['target_order'][0];oldtext=(oldroot/old['targets'][n]['control_source']).read_text()
assert oldtext.count('(hs : s≤18)')==2 and oldtext.replace('(hs : s≤18)','(_hs : s≤18)')==(C/plan['targets'][n]['control_source']).read_text()
for n in ('compiler','checker'):assert H(Path(plan[n+'_path']).read_bytes())==plan[n+'_sha256']
assert not Path(plan['declared_output_path']).exists()
record={'schema':'p196.hosted19.root-inner-data-check.v1','status':'PASS_FROZEN_INNER_CONTROLS_ONLY','packet_blob':'5a034ab4e1abd76323c0125ae3ea9b3f2932becf','packet_sha256':H(raw),'review_blob':'94ce5bf5e76bc734b1404ebbf5008376f7e659f5','review_sha256':H(rr),'plan_sha256':review['plan_sha256'],'controller_sha256':review['controller_sha256'],'all299_decoded_control_bytes_match':True,'all540_current_readonly_input_files_match':True,'all270_inputs_match_root284_registry':True,'all55_foundation_fields_unchanged':True,'only_two_unused_binders_changed':True,'target_count':15,'printed_endpoints':43,'runtime_binary_hashes_match':True,'native_output_absent':True,'proof_or_project_helper_invocations':0,'wrapper_activation_status':'SEPARATE_REVIEW_REQUIRED','member_hashes':rows,'p196_status':'UNRESOLVED'}
out=R/'HOSTED19_INNER_ROOT_DATA_CHECKS.json'
with out.open('x') as f:json.dump(record,f,indent=2);f.write('\n')
print(json.dumps({'status':record['status'],'sha256':H(out.read_bytes()),'bytes':out.stat().st_size,'path':str(out)}))
