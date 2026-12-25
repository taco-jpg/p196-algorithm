from pathlib import Path
from collections import Counter
import hashlib,json,re,shutil
R=Path(__file__).resolve().parent;W=R.parent;P=R/'packet'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
base=W/'p196_next_sharp_sources_inventory_v1/source_identity_catalog.json'
catalog={r['module']:r for r in json.loads(base.read_text())['modules']}
hpath=R/'canonical_residue_acceptance_handoff.json';h=json.loads(hpath.read_text())
catalog[h['module']]={'module':h['module'],'category':'additional_genuinely_accepted_dependency','status':h['status'],'source':h['files']['source'],'object':h['files']['object'],'imports':h['direct_imports'],'handoff_sha256':sha(hpath)}
rows=[];copies={'canonical_residue_acceptance_handoff.json':hpath,'prepare_packet.py':Path(__file__)}
for name,directory,count in [('BThirteenthActualSearch','p196_thirteenth_actual_search_adapter',4),('BOriginalThirteenthSearch','p196_original_thirteenth_search',2)]:
 d=W/directory;s=d/(name+'.lean.txt');a=d/(name+'.ImportedAudit.lean.txt');text=s.read_text();audit=a.read_text();module='P196Research13.'+name
 ends=re.findall(r'^theorem (\w+)',text,re.M);audited=re.findall(r'^#print axioms (\S+)',audit,re.M)
 assert len(ends)==len(audited)==len(re.findall(r'^example\s*:',audit,re.M))==count
 assert audited==[module+'.'+n for n in ends]
 row={'module':module,'category':'new_pending_two','status':'SOURCE_REVIEWED_NATIVE_PENDING','source':{'path':str(s.relative_to(W)),'sha256':sha(s),'bytes':s.stat().st_size},'audit':{'path':str(a.relative_to(W)),'sha256':sha(a),'bytes':a.stat().st_size},'imports':re.findall(r'^import (\S+)',text,re.M),'endpoints':audited,'endpoint_count':count,'review_sha256':sha(d/'independent_source_review.json')}
 rows.append(row);catalog[module]=row
 copies['sources/P196Research13/'+name+'.lean.txt']=s;copies['audits/'+name+'.ImportedAudit.lean.txt']=a
 for f in d.iterdir():
  if f.is_file() and f.suffix in ('.json','.patch','.py'):copies['reviews/'+name+'/'+f.name]=f
 for f in (d/'historical').glob('*'):
  if f.is_file():copies['historical/'+name+'/'+f.name]=f
seen=set();order=[];runtime_imports=set()
def visit(m):
 if m in ('Std','Lean','Init') or m.startswith(('Std.','Lean.','Init.')):
  runtime_imports.add(m);return
 if m in seen:return
 assert m in catalog,('Unresolved import',m)
 seen.add(m)
 for dep in catalog[m]['imports']:visit(dep)
 order.append(m)
for row in rows:visit(row['module'])
inventory={'schema':'p196-r13-additive-original-thirteen-search-lane-v2','status':'SOURCE_ONLY_NOT_A_NATIVE_GATE','parent':'6be85fe75fc3e6fe419ede76aa2a75f1cba5d0e8','scope':{'new_modules':2,'new_endpoints':6,'modules':rows},'base_catalog_sha256':sha(base),'exact_source_closure_count':len(order),'closure_category_counts':dict(Counter(catalog[m]['category'] for m in order)),'topological_source_closure':order,'pending_source_dependencies':[{'module':m,'status':catalog[m]['status'],'category':catalog[m]['category']} for m in order if 'pending' in catalog[m]['status'].lower() or 'pending' in catalog[m]['category']],'additional_accepted_module':h['module'],'additional_accepted_handoff_sha256':sha(hpath),'prospective_twelve_scope_changed':False,'current_native_scope_changed':False,'native_processes':0,'ref_mutations':0,'workflow_dispatches':0}
inventory['standard_toolchain_imports']=sorted(runtime_imports)
(R/'inventory.json').write_text(json.dumps(inventory,indent=2)+'\n');copies['inventory.json']=R/'inventory.json'
(R/'source_closure.json').write_text(json.dumps([catalog[m] for m in order],indent=2)+'\n');copies['source_closure.json']=R/'source_closure.json'
for f in (W/'p196_original_thirteenth_search/accepted_api_sources').glob('*.txt'):copies['accepted_api_sources/'+f.name]=f
for k in ['source','audit']:copies['accepted_api_sources/'+Path(h['files'][k]['local_path']).name]=W/h['files'][k]['local_path']
for stage in h['original_stages']:copies['existing_acceptance_logs/'+stage['label']+'.log']=W/stage['local_original_log']
for name,source in copies.items():
 target=P/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,target);assert sha(target)==sha(source)
(P/'README.md').write_text('''# Original thirteen-row search: pending source continuation

Two new modules / six full-type imported audits. This source lane does not widen either existing native gate.

The conditional adapter preserves one supplied complete13-transition history, exact chronological clock0100100011000, source residue, and its odd-centre flush. The original consumer constructs all14 canonical rows at t-13+j and every complete join using accepted canonical uniqueness. The unchanged sharp hypotheses split into the retained complementary source or a qualified ordinary path, with t>=125,m>=23 from the separately pending Time119 result.

The initial checkpoint remains immutable. Historical adapter942ab9/23d7 and audit282456 are preserved. Current adapter c350 changes only26 proof-local simp/omega sequencing sites; current original consumer5f18 is unchanged, with its audit parent-namespace opening corrected. Exact source/API/full-type review receipts and static reproductions are included. All six new proof endpoints remain native-pending. No finite graph closure, absence of qualifying paths, or resolution ofP196 is asserted.

The extra CanonicalResidue import already passed all three original gates in run51687877016. Reuse its exact original object2ed478; never recompile or replay it. The handoff binds original source/object/audit, three genuine stage commands/logs, standard axiom sets, and original artifact identity. The accepted Signature closure is already in the baseline. Dependency statuses are inherited from the immutable source inventory; no current gate success is presumed.
''')
files=[]
for p in sorted(P.rglob('*')):
 if p.is_file() and p.name!='MANIFEST.json':
  b=p.read_bytes();files.append({'path':str(p.relative_to(P)),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()})
(P/'MANIFEST.json').write_text(json.dumps({'schema':'p196-r13-pending-two-six-manifest-v2','files':files,'source_modules':2,'full_type_endpoints':6,'native_processes':0},indent=2)+'\n')
print(json.dumps({'files':len(files)+1,'bytes':sum(f['bytes'] for f in files),'manifest_sha256':sha(P/'MANIFEST.json'),'inventory_sha256':sha(R/'inventory.json'),'closure_count':len(order),'categories':inventory['closure_category_counts']}))
