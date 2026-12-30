#!/usr/bin/env python3
"""Static source/API identity and actual-call binding only; no generator or Lean execution."""
import json, hashlib, pathlib, re, collections
R=pathlib.Path('/workspace/scratch/494839441414/semantic_sparse_four_finite_review')
A=pathlib.Path('/workspace/scratch/494839441414/frontier_third_negative_certificate')
G=A/'generated'
NS='W20ScalarT240.Terminal22PersistentThreeColumnFourCut'
MOD='P196.'+NS
OLD='Terminal22PersistentTwoColumnFourCut'
checks=[]; byte_records=[]; full_records=[]; file_records=[]
def pin(b):
 if isinstance(b,str): b=b.encode()
 return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
def ck(name,value):
 checks.append(dict(name=name,pass_=bool(value)))
 if not value: raise AssertionError(name)
def read(path,expected=None):
 b=path.read_bytes(); p=pin(b)
 if expected: ck('whole byte identity:'+str(path),p==expected)
 byte_records.append(dict(path=str(path),pin=p))
 return b.decode()
def dump(name,obj):
 text=json.dumps(obj,ensure_ascii=False,indent=2)+'\n';(R/name).write_text(text)
 return pin(text)
inp=json.loads((R/'INPUTS.json').read_text())
idx=json.loads(read(G/'SOURCE_INDEX.json',inp['source_index']))
api=json.loads(read(G/'PUBLIC_API.json',inp['public_api']))
gen=json.loads(read(G/'GENERATION_RECEIPT.json'))
decl=json.loads(read(G/'DECLARATIONS.json',gen['declarations']))
parts=json.loads(read(G/'PARTITIONS.json',gen['partitions']))
imports=json.loads(read(G/'IMPORTS_AND_PRINTS.json',gen['imports']))
prep=json.loads(read(R/'ACTUAL_PREPARATION.json',inp['actual_preparation']))
ck('source count',len(idx['files'])==185)
ck('all source statuses',all(f['prior_status']=='NOT_INVOKED' for f in idx['files']))
ck('exact build order',[f['module'] for f in idx['files']]==idx['build_order'])
ck('API binds source index',api['source_index']==inp['source_index'])
ck('declarations bind source index',decl['source_index']==inp['source_index'])
ck('partitions bind source index',parts['source_index']==inp['source_index'])
ck('public declarations count',len(api['records'])==291)
ck('full declarations count',len(decl['records'])==1925)
texts={};meta={};decl_names={};seen=set();all_prints=[];external={}
for f in idx['external_imports']:
 ck('external unique:'+f['module'],f['module'] not in external);external[f['module']]=f
for f in idx['files']:
 t=read(G/f['path'],f['pin']);m=f['module'];texts[m]=t;meta[m]=f
 ck('module path:'+m,f['path']=='source/'+m.replace('.','/')+'.lean.txt')
 im=re.findall(r'^import ([\w.]+)$',t,re.M)
 ck('complete imports:'+m,im==f['imports'])
 ck('only declared dependencies:'+m,all(q in seen or q in external for q in im))
 ck('full namespace:'+m,t.count('namespace '+NS+'\n')==1 and t.endswith('end '+NS+'\n'))
 ck('no proof escape:'+m,re.search(r'\b(?:sorry|admit|unsafe|axiom)\b',re.sub(r'^#print axioms .+$','',t,flags=re.M)) is None)
 names=re.findall(r'^(?:private )?(?:def|theorem|abbrev|structure) (\w+)',t,re.M)
 ck('module declaration count:'+m,len(names)==f['declaration_count'])
 ck('all names unique within namespace:'+m,not(set(names)&set(decl_names)))
 for n in names:decl_names[n]=m
 prints=re.findall(r'^#print axioms (\w+)$',t,re.M)
 ck('exact axiom commands:'+m,[NS+'.'+n for n in prints]==f['axiom_names'])
 ck('printed declarations present:'+m,all(n in names for n in prints))
 all_prints.extend([NS+'.'+n for n in prints]);seen.add(m)
 file_records.append(dict(module=m,pin=f['pin'],imports=im,names=names,printed=f['axiom_names'],status='NOT_INVOKED'))
ck('965 exact prints',len(all_prints)==965)
ck('1925 independently parsed declarations',len(decl_names)==1925)
record_by_name={}
for r in decl['records']:
 d=r['declaration'];m=r['module'];n=d['name'];t=texts[m];span=d['source_span']
 ck('record module/name:'+n,decl_names[n]==m and r['qualifiedName']==NS+'.'+n)
 ck('record source pin:'+n,r['source']==meta[m]['pin'])
 ck('source span bytes:'+n,pin(t[span['start']:span['end']])==span['pin'])
 ck('whole declaration interval:'+n,t[span['start']:span['end']].strip()==d['full'])
 ck('unique complete declaration:'+n,t.count(d['full'])==1)
 ck('full/type/body reconstruction:'+n,d['type']+d['separator']+d['body']==d['full'])
 ck('whole declaration pin:'+n,pin(d['full']+'\n')==d['full_pin'])
 ck('complete type pin:'+n,pin(d['type']+'\n')==d['type_pin'])
 ck('complete body pin:'+n,pin(d['body']+'\n')==d['body_pin'])
 if d['kind']=='theorem':
  cut=d['full'].find(' := by')
  ck('independent theorem proof delimiter:'+n,cut>=0 and d['type']==d['full'][:cut])
 else:
  cut=d['full'].find(' :=')
  ck('independent definition delimiter:'+n,cut>=0 and d['type']==d['full'][:cut])
 record_by_name[n]=r;full_records.append(r)
ck('complete record set',set(record_by_name)==set(decl_names))
for r in api['records']:
 n=r['declaration']['name'];ck('full public API:'+n,r==record_by_name[n])
pub={r['declaration']['name']:r['declaration'] for r in api['records']}
ck('same guard alias',pub['oneGuard']['body']==OLD+'.oneGuard s q')
for s in range(22,54):
 for n,b in [('oneTree',f'.join {OLD}.oneTree{s} (.leaf aTree{s})'),('oneAt',f'forestMembers oneTree{s}'),('twoTree',f'.join (.leaf {OLD}.twoTree{s}) (.leaf bTree{s})'),('twoAt',f'forestMembers twoTree{s}'),('threeAt',f'members threeTree{s}')]:
  ck('exact finite interface:'+n+str(s),pub[n+str(s)]['body']==b)
 for n,typ in [('oneAt','List (List Nat)'),('twoAt','List (List Nat)'),('threeAt','List (List Nat)'),('oneTree','Forest'),('twoTree','Forest'),('threeTree','PrefixTree')]:
  ck('exact interface type:'+n+str(s),pub[n+str(s)]['type']==f'def {n}{s} : {typ}')
for s in range(22,53):
 for name,claim in [('oneStep',f'forestStepClaim {s} oneAt{s} oneTree{s+1} (oneGuard {s+1})'),('twoStep',f'projectedForestStepClaim {s} twoAt{s} oneTree{s+1} twoTree{s+1} (oneGuard {s+1})'),('threeStep',f'tripleTreeStepClaim {s} threeAt{s} oneTree{s+1} twoTree{s+1} threeTree{s+1} (oneGuard {s+1})')]:
  ck('actual finite step type:'+name+str(s),pub[name+str(s)]['type']==f'theorem {name}{s} :\n    {claim}')
ck('seed definition literal',pub['seed']['body']=='([[18,11,6,13,16,15,9,7,5,13,0,1],\n  [18,11,6,13,16,15,9,7,5,13,0,10],\n  [18,11,6,13,16,15,9,7,5,13,5,4],\n  [18,11,6,13,16,15,9,7,6,10,0,0]] : List (List Nat)).getD i.val []')
ck('seed cover precise public type',pub['seed_triple_cover']['type']=='theorem seed_triple_cover (i : Fin 4) (x y z : Fin 19)\n    (hc : i.val=2 → x.val≠0) :\n    (forestContains (seed i ++ [x.val]) oneTree22 ||\n      (forestContains (seed i ++ [x.val,y.val]) twoTree22 ||\n        contains (seed i ++ [x.val,y.val,z.val]) threeTree22))=true')
for layer in ['One','Two','Three']:
 n='empty'+layer+'53';ck('empty interface:'+n,pub[n]['type']==f'theorem {n} : {layer.lower()}At53=[]' and pub[n]['body']=='by\n  rfl')
for s in range(22,54):
 for f in idx['files']:
  if f['kind']=='phase_tree' and f['phase']==s:
   ck('tree row count declarations:'+str(s),f['declaration_count']==10)
for s in prep['subjects']+prep['prior_sources']:
 ck('actual preparation source:'+s['module'],pin(s['text'])==s['pin'])
ck('preserved original15 actual binder',prep['subjects'][1]['text'].count(prep['original15']['full'])==1)
ck('original15 exact upstream',prep['original15']['exact_prior_contains'] is True)
components=[]
for j in range(0,len(full_records),400):
 value=dict(schema='p196-sparse-four-complete-source-declaration-comparison-v1',records=full_records[j:j+400],status='ALL_EXACT_LOCAL_SOURCE_IDENTITIES',qualification='Static byte/interval/type/body comparison only; not Lean elaboration.')
 name=f'DECLARATIONS_{j//400:02d}.json';components.append(dict(path=name,pin=dump(name,value)))
api_cmp=dict(schema='p196-sparse-four-actual-finite-api-binding-v1',status='PASS_COMPLETE_PUBLIC_TYPES_AND_SOURCE_IDENTITIES',source_index=inp['source_index'],public_api=inp['public_api'],actuals=[dict(module=s['module'],pin=s['pin']) for s in prep['subjects']],records=api['records'],actual_call_count=31,step_types=93,seed_restriction='Only i=2 implies first extra nonzero',explicit_width=15,native_invocations=0)
components.append(dict(path='ACTUAL_FINITE_API.json',pin=dump('ACTUAL_FINITE_API.json',api_cmp)))
summary=dict(schema='p196-sparse-four-source-identity-review-v1',status='PASS_SOURCE_IDENTITIES_API_AND_CALL_BINDINGS',checks=len(checks),results=checks,files=file_records,whole_readbacks=byte_records,components=components,counts=dict(modules=185,declarations=1925,public=291,prints=965,finite_steps=93),qualification='Exact frozen local source bytes match published source index. Individual immutable source publication remains author-owned. Source bodies/data/template semantics are reviewed separately. No native, generator, extraction, query or recurrence call.')
p=dump('SOURCE_IDENTITY_COMPARISON.json',summary)
print(json.dumps(dict(status=summary['status'],checks=len(checks),pin=p,components=components)))

