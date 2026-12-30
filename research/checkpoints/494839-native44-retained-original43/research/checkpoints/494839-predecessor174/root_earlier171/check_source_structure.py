"""Independent source/data binding checks; no recurrence or Lean evaluation."""
import hashlib,json,pathlib,re

ROOT=pathlib.Path('/dev/shm/semantic_preimage171_earlier_closure')
GEN=ROOT/'generated'
OUT=pathlib.Path('/dev/shm/root_earlier171_peer')
checks=[]
def ck(name,ok,**detail):
 checks.append(dict(name=name,pass_check=bool(ok),**detail))
 if not ok: raise AssertionError(name)
def pin(raw):
 return dict(git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())
def read(p):
 raw=p.read_bytes()
 return raw.decode(),pin(raw)
def normalize(s):return ''.join(s.split())

raw,index_pin=read(GEN/'SOURCE_INDEX.json');index=json.loads(raw)
ck('exact frozen finite source index',index_pin['git_blob']=='2c31a75566eaef619e2f17fef3a2bf67c696fcbc')
raw,data_pin=read(ROOT/'extraction_attempt01/RESULT_DATA.json');data=json.loads(raw)
ck('exact already-completed extraction',data_pin==index['data'])
ck('no new classification or Lean invocation',data['new_feasibility_queries']==0 and data['Lean_invocations']==0)
sources={};decls={};prints=[]
for r in index['records']:
 t,p=read(GEN/r['path'])
 ck('full source pin '+r['module'],p==r['pin'])
 ck('exact import list '+r['module'],re.findall(r'^import (\S+)$',t,re.M)==r['imports'])
 ck('no unchecked proof escape '+r['module'],not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b|skipKernel|extern|implemented_by',t))
 got=re.findall(r'^#print axioms (\S+)$',t,re.M)
 ck('exact source prints '+r['module'],got==r['source_prints'])
 prints+=got;sources[r['module'].split('.')[-1]]=t
 starts=list(re.finditer(r'^(def|theorem)\s+(\w+)\b',t,re.M))
 for k,m in enumerate(starts):
  end=starts[k+1].start() if k+1<len(starts) else t.index('\nend ',m.start())
  section=t[m.start():end];cut=section.index(':=')
  ck('unique declaration '+m[2],m[2] not in decls)
  decls[m[2]]=dict(kind=m[1],header=section[:cut],body=section[cut+2:].split('\n#print axioms')[0].strip(),source=r['module'])
ck('73 source files',len(sources)==73)
ck('338 distinct axiom print targets',len(prints)==len(set(prints))==338)

expected_groups={}
for tag,field in [('a','one_levels'),('b','two_levels')]:
 for level in data[field]:
  s=level['phase'];expected=sorted(n['row'] for n in level['nodes'])
  name=tag+'Tree'+str(s);body=decls[name]['body']
  actual=[json.loads(x) for x in re.findall(r'\[[0-9, ]+\]',body)]
  ck('exact unforced tree rows '+name,actual==expected,rows=len(expected))
  ck('literal tree grammar '+name,re.sub(r'\[[0-9, ]+\]|\.node|\.empty|[()\s]','',body)=='')
  ck('tree node count '+name,body.count('.node')==len(expected) and body.count('.empty')==len(expected)+1)
  expected_groups[(s,tag)]=expected
  full='oneTree' if tag=='a' else 'twoTree'
  ck('reuse entire old forest '+name,normalize(decls[full+str(s)]['body'])==normalize('.join Terminal22PersistentThreeColumnFourCut.'+full+str(s)+' (.leaf '+name+')'))
for tag,field,short,full,base in [('fOneCode','forced_one_levels','fOne','forcedOne','oneTree'),('fTwoCode','forced_two_levels','fTwo','forcedTwo','twoTree')]:
 for level in data[field]:
  s=level['phase'];codes=sorted({n['remaining_code'] for n in level['nodes']})
  for c in codes:
   name=short+str(s)+'_'+str(c)+'Tree';body=decls[name]['body']
   expected=sorted(n['row'] for n in level['nodes'] if n['remaining_code']==c)
   actual=[json.loads(x) for x in re.findall(r'\[[0-9, ]+\]',body)]
   ck('exact forced tree rows '+name,actual==expected,rows=len(expected),phase=s,code=c)
   ck('literal forced tree grammar '+name,re.sub(r'\[[0-9, ]+\]|\.node|\.empty|[()\s]','',body)=='')
   expected_groups[(s,tag+str(c))]=expected
   ck('retain unforced stopping forest '+name,normalize(decls[full+str(s)+'_'+str(c)+'Tree']['body'])==normalize('.join '+base+str(s)+' (.leaf '+name+')'))
partitions=json.loads((GEN/'PARTITIONS.json').read_text())
ck('partition input pin',partitions['data']==data_pin)
grouped={}
for p in partitions['records']:
 s,tag,n=p['phase'],p['tag'],p['index'];name=tag+'Rows'+str(s)+'_'+str(n).zfill(3)
 ck('partition literal '+name,json.loads(decls[name]['body'])==p['rows'])
 ck('bounded nonempty partition '+name,0<len(p['rows'])<=32)
 th=decls[p['theorem']]
 ck('full finite claim '+p['theorem'],normalize(th['header'])==normalize('theorem '+p['theorem']+' : '+p['claim']))
 ck('closed kernel proof '+p['theorem'],th['body']=='by\n  decide +kernel')
 grouped.setdefault((s,tag),[]).append((n,p['rows']))
for key,rows in expected_groups.items():
 parts=sorted(grouped.get(key,[]));flat=[r for _,part in parts for r in part]
 ck('complete source partition '+str(key),flat==rows,rows=len(rows),parts=len(parts))
ck('100 finite partition claims',len(partitions['records'])==100)
public=json.loads((GEN/'PUBLIC_STATEMENTS.json').read_text())
for p in public['records']:
 ck('complete public statement '+p['name'],normalize(decls[p['name']]['header'])==normalize('theorem '+p['name']+' : '+p['type']))
ck('all338 finite theorem statements indexed',len(public['records'])==338 and {x['name'] for x in public['records']}==set(prints))

branch_total=0
for field in ['one_levels','two_levels','forced_one_levels','forced_two_levels']:
 for level in data[field]:
  by_node={k:[] for k in range(len(level['nodes']))}
  for b in level['branches']:by_node[b['source']].append(b['eta'])
  ck('two retained obligations per node '+field+str(level['phase']),all(sorted(a)==[0,1] for a in by_node.values()))
  branch_total+=len(level['branches'])
ck('5118 recorded obligations preserved',branch_total==5118)
ck('final new one/two tree emptiness',decls['aTree53']['body']=='.empty' and decls['bTree53']['body']=='.empty')
ck('final emptiness remains kernel definitional',decls['empty_one_53']['body']=='by\n  rfl' and decls['empty_two_53']['body']=='by\n  rfl')
for u in range(19):
 name='pairCoverSource'+str(u).zfill(2);d=decls[name]
 ck('all actual second coefficients and inlets '+name,'∀ v : Fin 19, ∀ eta : Fin 2,' in d['header'] and d['body']=='by\n  decide +kernel')
 ck('exact same-source nested carry '+name,'('+str(u)+'+(v.val+eta.val)/10)/10=0' in d['header'])
 ck('exact same-source raw pair '+name,'(partialRaw 21 (preimage21++['+str(u)+',v.val]) eta.val)' in d['header'])

actual,actual_pin=read(GEN/'source/P196/W20ScalarT240/Terminal22Preimage171EarlierActual.lean.txt')
ck('exact actual consumer pin',actual_pin['git_blob']=='f41c9222b6f281a96d37b9536bfa65d8a39bece3')
for s in range(25,53):
 ck('all unforced actual phases '+str(s),('hOne g'+str(s+1)+' oneStep'+str(s)) in actual and ('hTwo g'+str(s+1)+' twoStep'+str(s)) in actual)
ck('actual consumer uses complete guard supplier','caps_persistent_one_column_guards' in actual)
ck('actual consumer uses universal pair covers','seed_pair_membership_six' in actual and 'seed_pair_membership_seven' in actual)
ck('all actual finite cases present',all(x in actual for x in ['seed_one_zero','seed_one_one','forcedTwo22_6Step','forcedTwo22_7Step','forcedTwo23_3Step','forcedTwo24_1Step']))
ck('same-row final contradiction',all(x in actual for x in ['intro equal','have h24 : highCarry (b+24) (Q 24) 12=0','have h24 : highCarry (b+24) (Q 24) 12=1','empty_one_53','empty_two_53']))
result=dict(schema='p196-earlier171-root-independent-source-structure-v1',status='STATIC_BINDING_PASS_NOT_LEAN_VERIFICATION',source_index=index_pin,data=data_pin,actual_source=actual_pin,counts=dict(checks=len(checks),finite_sources=73,declarations=len(decls),finite_prints=len(prints),partitions=100,retained_bit_obligations=branch_total),checks=checks,qualifications=['No recurrence, finite feasibility condition, classifier, or Lean proof was executed.','Finite Boolean implications remain pending compiler verification.','Old forests retain their original verification statuses.'])
OUT.mkdir(exist_ok=True)
(OUT/'STRUCTURE_COMPARISON.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(dict(status=result['status'],counts=result['counts'],comparison=pin((OUT/'STRUCTURE_COMPARISON.json').read_bytes()))))
