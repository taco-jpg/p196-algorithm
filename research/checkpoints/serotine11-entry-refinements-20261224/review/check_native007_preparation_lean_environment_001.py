from pathlib import Path
import ast, datetime, hashlib, json, re

CP=Path('/workspace/scratch/5c34843965bc/p196-r11/research/checkpoints/serotine11-first-hit')
V=CP/'verification'
checks=[]
def ck(ok,name):
    checks.append({'check':name,'passed':bool(ok)})
    if not ok: raise AssertionError(name)
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def rd(p): return json.loads(Path(p).read_text())
pins={'run_short_bundle_007.py':'2c997bc9e8b3be1b2a3efeedebe4e83c7bfc58a91f5340a38d24321ee2baac4d','short-bundle-007-manifest.json':'2aa6313a0673a1237125ad17b1c2ee43d41d8afdc247b4191d2dc0f43cac92c6','short-bundle-007-seal.json':'3c69b8982e9061f5ad37626cb1bd0dcbf1f768e97378e3892401ea2e6dc060fb','short-bundle-007-imported-audit.lean.txt':'f22a22a422c92004951947d2d37d4bace87ff9c4b28db91a38d595018e650c7c','short-bundle-007-handoff.json':'ce49192f81d890d1783d79cf1d5ab20ad29d491a2f790a3dba9a97043dc62ff4','native007-selfcontained-text-payload.json.txt':'7f84947184b0479c55f49f12e89aa675ec5968e0b50608c5299c3128563338bd'}
for n,h in pins.items():ck(sha(V/n)==h,'Frozen '+n)
old=rd(V/'short-bundle-006-manifest.json');m=rd(V/'short-bundle-007-manifest.json');seal=rd(V/'short-bundle-007-seal.json');handoff=rd(V/'short-bundle-007-handoff.json')
od={d['module']:d for d in old['dependencies']};deps={d['module']:d for d in m['dependencies']}
ck(len(od)==154 and len(deps)==len(m['dependencies'])==157,'154 old plus three unique added inputs')
for n,d in od.items():ck(deps.get(n)==d,'Unchanged accepted row '+n)
added=set(deps)-set(od)
ck(added=={'P196.Direct196Nongrowth.FourZero13IndexFourTen','P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker','P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput'},'Exact three added accepted modules')
for k in ['toolchain','toolchain_version','native_environment','standard_imports','project_namespaces','unbound_imports_permitted','policy']:
    ck(m[k]==old[k],'Unchanged '+k)
expected=['P196.Direct196Nongrowth.FourZero13IndexFourSmall','P196.Direct196Nongrowth.FourZero13IndexFourTenMarker']
ck([t['module'] for t in m['targets']]==expected,'Exact ordered targets')
ck(m['endpoint_inventory']==m['type_inventory']==[e for t in m['targets'] for e in t['endpoints']] and len(m['endpoint_inventory'])==2,'Exact two types and endpoints')
ck(m['expected_maximum_native_process_count']==seal['expected_maximum_native_process_count']==handoff['expected_maximum_native_process_count']==5,'Exactly five native processes')
ck(m['native_stage_labels']==handoff['stage_labels']==['01-compile','01-replay','02-compile','02-replay','04-full-imported-audit'],'Original serial stage order, audit label04')
for t in m['targets']:
    p=Path(t['source_path']);ck(sha(p)==t['source_sha256'] and p.stat().st_size==t['source_bytes'],'Exact target source '+t['module'])
    ck(p.with_suffix('.lean.txt').read_bytes()==p.read_bytes(),'Matching published snapshot '+t['module'])
    ck(re.findall(r'^import (\S+)\s*$',p.read_text(),re.M)==t['imports'],'Exact target imports '+t['module'])
    ck(t['verification_status']=='NOT_COMPILED_NOT_REPLAYED_NOT_AUDITED','No premature target acceptance '+t['module'])
    ck(t['object_relative_path']==t['module'].replace('.','/')+'.olean','Canonical target object path '+t['module'])
standard={s['module'] for s in m['standard_imports']}
for d in m['dependencies']:
    ck(set(d['imports'])<=set(deps)|standard,'Closed accepted imports '+d['module'])
    ck(d['object_relative_path']==d['module'].replace('.','/')+'.olean','Canonical accepted object path '+d['module'])
seen=set()
def visit(n):
    if n in standard or n in seen:return
    ck(n in deps,'Reachable import exists '+n);seen.add(n)
    for x in deps[n]['imports']:visit(x)
for t in m['targets']:
    for n in t['imports']:visit(n)
ck(seen==set(deps),'157 inputs are exact logical closure')
new_records=[]
for n in sorted(added):
    d=deps[n];p=Path(d['acceptance_record']);ck(sha(p)==d['acceptance_record_sha256'],'Original acceptance record '+n);r=rd(p)
    ck(sha(d['source_path'])==d['source_sha256'] and Path(d['source_path']).stat().st_size==d['source_bytes'],'Retained accepted source '+n)
    ck(sha(d['object_path'])==d['object_sha256'] and Path(d['object_path']).stat().st_size==d['object_bytes'],'Retained accepted object '+n)
    ck(re.findall(r'^import (\S+)\s*$',Path(d['source_path']).read_text(),re.M)==d['imports'],'Accepted source imports '+n)
    if n.endswith('FourZero13IndexFourTen'):
        row=next(x for x in r['modules'] if x['module']==n)
        ck(r['status']=='EXACT_SOURCE_OBJECT_INTAKE_OF_ORIGINAL_PASSED_GATE' and row['verification_status']=='COMPILED_OFFICIAL_SAME_OBJECT_REPLAYED_FULL_IMPORTED_AUDIT_PASSED','Original006 acceptance status')
        ck(row['source_sha256']==d['source_sha256'] and row['object_sha256']==d['object_sha256'],'Original006 pair identity')
    else:
        ck(r['status']=='ACCEPTED_FROM_ORIGINAL_EVIDENCE' and r['errors']==[],'Original R90 acceptance status '+n)
        ck(r['source']['sha256']==d['source_sha256'] and r['object']['sha256']==d['object_sha256'],'Original R90 pair identity '+n)
    new_records.append({'module':n,'record_path':str(p),'record_sha256':sha(p),'source_sha256':d['source_sha256'],'object_sha256':d['object_sha256']})
src6=(V/'run_short_bundle_006.py').read_text();src7=(V/'run_short_bundle_007.py').read_text();a6=ast.parse(src6);a7=ast.parse(src7)
b6=next(x for x in a6.body if isinstance(x,ast.ClassDef) and x.name=='Bundle');b7=next(x for x in a7.body if isinstance(x,ast.ClassDef) and x.name=='Bundle')
ck(ast.get_source_segment(src6,b6)==ast.get_source_segment(src7,b7),'Bundle class byte-identical to accepted006 controller')
normalized=src6.replace('sealed single-target bundle','sealed two-target bundle').replace('short-bundle-006','short-bundle-007').replace("EXPECTED = ['P196.Direct196Nongrowth.FourZero13IndexFourTen']","EXPECTED = ['P196.Direct196Nongrowth.' + n for n in [\n    'FourZero13IndexFourSmall', 'FourZero13IndexFourTenMarker']]").replace("len(plan['endpoint_inventory']) == 1","len(plan['endpoint_inventory']) == 2").replace("len(plan['dependencies']) == 154","len(plan['dependencies']) == 157").replace('Only this single target;','Only these two targets;')
ck(normalized==src7,'Full controller differs only in reviewed scope/path substitutions')
ck('CAP = 2 * 1024 ** 3' in src7 and 'BUDGET = 60.0' in src7,'2GiB and60second limits retained')
audit=(V/'short-bundle-007-imported-audit.lean.txt').read_text()
ck(re.findall(r'^import (\S+)\s*$',audit,re.M)==expected,'Imported audit names exactly both targets')
ck(re.findall(r'^#check @(\S+)\s*$',audit,re.M)==m['endpoint_inventory'],'Both exact full theorem types printed')
ck(re.findall(r'^#print axioms (\S+)\s*$',audit,re.M)==m['endpoint_inventory'],'Both exact endpoint axiom inventories')
ck(audit.count('set_option pp.all true in')==2,'Explicit full-print scope for each endpoint')
for k,n in [('manifest_sha256','short-bundle-007-manifest.json'),('runner_sha256','run_short_bundle_007.py'),('audit_sha256','short-bundle-007-imported-audit.lean.txt')]:ck(seal[k]==sha(V/n),'Seal '+k)
for f in handoff['files']+handoff['preserved_original_source_packets']+handoff['independent_source_reviews']:
    ck(sha(f['path'])==f['sha256'] and Path(f['path']).stat().st_size==f['bytes'],'Handoff exact file '+f['path'])
payload=rd(V/'native007-selfcontained-text-payload.json.txt');entries=payload['entries'];ck(len(entries)==len({e['path'] for e in entries})==26,'26 unique public carriers')
for e in entries:ck(e['path'].startswith('research/checkpoints/serotine11-entry-refinements-20261224/') and not e['path'].endswith('.lean'),'Safe inactive carrier '+e['path'])
ck(not any('EarlierPredecessor' in n for n in set(deps)|set(expected)),'EarlierPredecessor excluded')
ck(m['native_commands_run']==seal['native_commands_run']==handoff['native_commands_run']==[],'No native execution claimed by preparation')
out=CP/'review/native007_preparation_review_lean_environment_001.json'
record={'schema':'native007-independent-preparation-review-v1','reviewer':'lean_environment','reviewed_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_SOURCE_ONLY_PREPARATION_REVIEW','pins':pins,'scope':{'targets':2,'endpoints':2,'accepted_dependencies':157,'native_processes':5},'new_original_acceptance_records':new_records,'checks':checks,'check_count':len(checks),'errors':[],'native_commands_run':[],'accepted_dependencies_rebuilt':False,'runtime_restored':False,'controllers_imported_or_executed':False,'limits':'Static byte, source, AST, closure and original receipt inspection only. New targets remain uncompiled.'}
with out.open('x') as f:f.write(json.dumps(record,indent=2)+'\n')
print(json.dumps({'status':record['status'],'checks':len(checks),'path':str(out),'sha256':sha(out),'bytes':out.stat().st_size}))
