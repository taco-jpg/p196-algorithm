from pathlib import Path
from collections import Counter
import hashlib,json,re
ROOT=Path('/workspace/scratch/4b38b451f007');OUT=Path(__file__).resolve().parent
BASE=ROOT/'p196_backward_pending_inventory_v1'
def rec(path):
 p=Path(path)
 if not p.is_absolute():p=ROOT/p
 b=p.read_bytes();return {'path':str(p.relative_to(ROOT)),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
assert rec(BASE/'inventory.json')['sha256']=='83610f2592e5421af4ef6dbcd3dae526a136dae49ab87c22abbe66bc604c9fe0'
assert rec(BASE/'source_closure.json')['sha256']=='a7a4b12bb69581f6890ef064baf145407fae5fc8eaf7c29f8975334c8980bfe8'
inventory=json.loads((BASE/'inventory.json').read_text())
rows=json.loads((BASE/'source_closure.json').read_text());catalog={r['module']:r for r in rows}
added=[]
for name,folder,expected,review_file in [
 ('BOriginalThirteenthBackwardEntry','p196_original_thirteenth_backward_entry',1,'root_source_review.json'),
 ('BThirteenthBackwardResidue','p196_thirteenth_backward_residue',2,'independent_source_review.json')]:
 module='P196Research13.'+name
 s=ROOT/folder/(name+'.lean.txt');a=ROOT/folder/(name+'.ImportedAudit.lean.txt')
 body=s.read_text();audit=a.read_text()
 namespaces=re.findall(r'^namespace\s+(\S+)\s*$',body,re.M);assert len(namespaces)==1
 declarations=re.findall(r'^theorem\s+(\S+)',body,re.M)
 endpoints=[namespaces[0]+'.'+d for d in declarations]
 examples=len(re.findall(r'^example\b',audit,re.M))
 printed=re.findall(r'^#print axioms\s+(\S+)\s*$',audit,re.M)
 assert len(declarations)==examples==len(printed)==expected
 assert [d.split('.')[-1] for d in printed]==declarations
 assert re.findall(r'^import\s+(\S+)\s*$',audit,re.M)==[module]
 imports=re.findall(r'^import\s+(\S+)\s*$',body,re.M)
 assert not re.search(r'\b(sorry|admit|native_decide)\b',body)
 assert module not in catalog
 row={'module':module,'category':'additive_original_entry_and_residue','status':'SOURCE_REVIEWED_NATIVE_PENDING',
      'source':rec(s),'audit':rec(a),'imports':imports,'namespace':namespaces[0],
      'typed_examples':examples,'audited_endpoints':endpoints,'source_review':rec(ROOT/folder/review_file),
      'native_processes':0,'object_sha256':None,'object_acceptance_claim':False}
 catalog[module]=row;added.append(row)
seen=set();active=set();order=[];runtime=set()
def visit(m):
 if m=='Std':runtime.add(m);return
 if m in seen:return
 assert m in catalog and m not in active,m
 active.add(m)
 for dep in catalog[m]['imports']:visit(dep)
 active.remove(m);seen.add(m);order.append(m)
targets=inventory['new_modules_in_dependency_order']+[r['module'] for r in added]
for m in targets:visit(m)
assert len(order)==196 and len(targets)==10
assert set(order)==set(catalog)
counts=dict(Counter(catalog[m]['category'] for m in order))
result={'schema':'p196-r13-backward-lane-additive-source-inventory-v1','status':'SOURCE_ONLY_NOT_A_RELEASE',
 'base_immutable_commit':'e06a7af43d0c1b2df76d4fa58dd05912f9360135',
 'base_inventory':rec(BASE/'inventory.json'),'base_complete_source_closure':rec(BASE/'source_closure.json'),
 'base8_modules23_endpoints_unchanged':True,'fixed12_modules50_endpoints_unchanged':True,
 'addition_module_count':2,'addition_endpoint_count':3,'addition_modules':added,
 'combined_new_lane_modules':10,'combined_new_lane_endpoints':26,
 'combined_project_closure_count':196,'combined_new_module_order':[m for m in order if m in targets],
 'category_counts':counts,'accepted_dependency_identities_reused':181,
 'pending_fixed12_prerequisites_unchanged':inventory['five_pending_prerequisites_from_unchanged_fixed12_packet'],
 'standard_library_imports_bound_to_existing_pinned_runtime':sorted(runtime),
 'new_native_processes':0,'new_object_restores':0,'new_physical_queries':0,
 'new_ordinary_orbit_evaluations':0,'ref_mutations':0,'workflow_changes':0,
 'scope':'The unchanged original sharp conclusion now retains the same source prefix and cut2 entry together with its restricted terminal and m-zero path. The separate residue companion establishes the exact inverse residue convention for a supplied complete source half. Neither module asserts graph closure or P196 resolution.'}
for name,value in [('inventory_addendum.json',result),('additional_source_rows.json',added)]:
 p=OUT/name;assert not p.exists();p.write_text(json.dumps(value,indent=2)+'\n')
receipt={'status':'SOURCE_IDENTITY_AND_ADDITIVE_CLOSURE_PASSED','script':rec(__file__),
 'outputs':[rec(OUT/'inventory_addendum.json'),rec(OUT/'additional_source_rows.json')],
 'base_unchanged':rec(BASE/'inventory.json')['sha256']==result['base_inventory']['sha256'],
 'new_modules':2,'new_endpoints':3,'combined_modules':10,'combined_endpoints':26,
 'combined_project_closure':196,'native_processes':0,'object_restores':0,'physical_queries':0}
p=OUT/'derivation_receipt.json';assert not p.exists();p.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(rec(p)))
