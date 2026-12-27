from pathlib import Path
import json,hashlib,ast,re
R=Path(__file__).resolve().parent.parent;N=R/'native637';O=Path(__file__).resolve().parent
def ident(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def J(p):return json.loads(p.read_text())
def out(p,v):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
checks=[]
def ck(s,v):
 checks.append({'check':s,'pass':bool(v)})
 if not v:raise AssertionError(s)
raw=(N/'COMPLETE_AUTHOR_MAP.json').read_text();A=json.loads(raw);F=A['files'];H=J(N/'CANDIDATE_HANDOFF.json')
ck('exact author seal',ident(raw)['sha256']=='ffe76b6e3c975e24507a2deaa124c455c2a2084c921d0a9d5a494a3d99b25462')
ck('actual fixed accepted base',H['base_commit']=='ddb56ad63905c00da5e9a1c4b7a6c75606862b99' and H['base_tree']=='dc0f3473ef11c9959baa169432045bcf242effb9')
for p,t in F.items():ck('complete author file '+p,(N/p).read_text()==t)
M=J(N/'preparation/sparse_candidate_mapping.json');sparse={}
for p,pin in M['files'].items():
 t=(N/'sparse_snapshot'/p).read_text();ck('exact sparse sibling '+p,ident(t)==pin);sparse[p]=t
ck('210 author and160 sparse files',len(F)==210 and len(sparse)==160)
P=J(N/'controls/target_plan.json');B=J(N/'preparation/baseline/controls/target_plan.json')
ck('literal native resource guards',P['resources']==B['resources'])
core=J(N/'controls/core653.json');authority={x['module']:x for x in core['pairs']}
ck('core653 exact',ident((N/'controls/core653.json').read_text())['sha256']=='4a344ff9f4a2de1f499fda053e43ba25cade051131d3bab3492ecee72c7685f0' and len(authority)==653)
closure=J(N/'controls/accepted319_closure.json')['pairs'];selected=set();prior=set();reachable=set()
for r in closure:
 ck('literal accepted tuple '+r['module'],all(r[k]==authority[r['module']][k] for k in ['module','imports','source_sha256','object_sha256']))
 ck('accepted input order '+r['module'],r['module'] not in selected and all(not d.startswith('P196.') or d in selected for d in r['imports']));selected.add(r['module'])
def visit(m):
 if not m.startswith('P196.') or m in reachable:return
 ck('available accepted supplier '+m,m in authority);reachable.add(m)
 for d in authority[m]['imports']:visit(d)
for t in P['targets']:
 s=(N/'controls'/t['source_file']).read_text();ii=ident(s)
 ck('exact source '+t['module'],ii['bytes']==t['source_bytes'] and ii['sha256']==t['source_sha256'] and ii['git_blob']==t['source_git_blob'])
 ck('new source only '+t['module'],t['module'] not in authority and t['module'] not in prior)
 ck('source imports '+t['module'],re.findall(r'(?m)^import[ \t]+(\S+)\s*$',s)==t['direct_imports'])
 ck('theorem body count '+t['module'],len(re.findall(r'(?m)^(?:private\s+)?theorem\s+',s))==t['theorem_body_count'])
 ck('all public audit names '+t['module'],re.findall(r'(?m)^#print axioms (\S+)\s*$',s)==t['expected_audits'])
 peer=t['source_review'];pt=(N/'controls'/peer['path']).read_text()
 ck('complete source peer '+t['module'],ident(pt)=={k:peer[k] for k in ['bytes','sha256','git_blob']} and peer['native_acceptance'] is False)
 for d in t['direct_imports']:
  if d not in prior:visit(d)
 prior.add(t['module'])
ck('exact40-source minimal accepted closure',len(P['targets'])==40 and len(selected)==319 and selected==reachable)
ck('40-source counts',sum(t['theorem_body_count'] for t in P['targets'])==413 and sum(len(t['expected_audits']) for t in P['targets'])==242 and sum(t['source_bytes'] for t in P['targets'])==735074)
cat=J(N/'controls/provider_catalog.json');origins=set();total=0
for pid,rows in cat['providers'].items():
 for r in rows:
  ck('disjoint provider '+r['module'],r['module'] not in origins);origins.add(r['module'])
  ck('provider current tuple '+r['module'],all(r[k]==authority[r['module']][k] for k in ['imports','source_sha256','object_sha256']))
  total+=r['source']['bytes']+r['object']['bytes']
ck('selected union and bytes',origins==selected and total==232051416 and len(cat['providers']['original636'])==318 and len(cat['providers']['original614'])==1)
ck('only main provider owns runtime','runtime_archive' in P['providers'][0] and 'runtime_archive' not in P['providers'][1])
ck('both exact exclusions',P['upload_only_exclusions']==H['upload_only_exclusions']==J(R/'root110_checkpoint/native637_upload_scope.json')['approved_exclusions'])
D=J(N/'preparation/execution_delta.json');delta_results=[]
for name,r in D['records'].items():
 base=N/'preparation/baseline/controls'/name;cur=N/'controls'/name
 if name=='copy_original636_selected318.py':base=N/'provider/history/copy_original635_selected317.py';cur=N/'provider'/name
 before=base.read_text();after=cur.read_text()
 ck('literal baseline '+name,ident(before)==r['baseline']);ck('literal current '+name,ident(after)==r['current'])
 good=[]
 for offset in [0,1]:
  lines=before.splitlines(keepends=True);ok=True
  for c in sorted(r['changes'],key=lambda x:x['old_start'],reverse=True):
   start=c['old_start']-offset;old=c['before'].splitlines(keepends=True)
   if start<0 or lines[start:start+len(old)]!=old:ok=False;break
   lines[start:start+len(old)]=c['after'].splitlines(keepends=True)
  if ok and ''.join(lines)==after:good.append(offset)
 ck('full delta reconstruction '+name,bool(good));delta_results.append({'file':name,'offsets':good,'hunks':len(r['changes'])})
for name,pin in D['unchanged_subjects'].items():ck('unchanged control '+name,ident((N/'controls'/name).read_text())==pin)
ck('literal614 provider',(N/'provider614/copy_original614_pair.py').read_text()==(R/'original614_one_pair_provider/copy_original614_pair.py').read_text())
units=[]
for rel in ['provider/copy_original636_selected318.py','controls/run_new_targets.py','controls/restore_runtime36.py']:
 tree=ast.parse((N/rel).read_text())
 units.extend({'file':rel,'function':x.name,'first_line':x.lineno,'last_line':x.end_lineno} for x in tree.body if isinstance(x,ast.FunctionDef))
ck('37 complete owner-read functions',len(units)==37)
findings=[
 'The40 pending sources are disjoint from core653, retain413 bodies/242 audits and reach exactly319 admitted inputs.',
 'Original636 selected318 and historical614 one-pair metadata are disjoint; both source/object identities match current653.',
 'The614 helper validates its distinct receipt schema, common observed prefix, CRC, archive type and exact two readonly files.',
 'Main provider permits one pinned artifact download and637 opened bodies, including only one saved runtime archive.',
 'Runtime restoration, trusted builder, installer, downloader, action pins and all resource limits remain literal.',
 'Every new module requires preceding original compile/checker success; accepted dependencies are never rebuilt or replayed.',
 'Failure preserves completed-prefix and active original evidence, without automatic retry, acceptance or fallback.',
 'Both providers, staged319 pairs, new40 sources, runtime tools and new predecessor objects are bound before and after.',
 'Workflow retains exact attempt1 push, readonly permissions, three sparse prefixes and two authorized upload exclusions.',
 'Original627-through636 consoles remain closed; no637 original was acquired by this review.'
]
report={'schema':'p196-native637-root-owner-review/v1','status':'ROOT_STATIC_PASS_CAP_AND_ACTUAL_CANDIDATE_GATES_PENDING','base_commit':H['base_commit'],'base_tree':H['base_tree'],'author_map':ident(raw),'scope':H['scope'],'checks':len(checks),'complete_current_functions':units,'full_deltas':delta_results,'adopted_reviews':{'native636_controls':6402,'original614_provider':505,'next40_plan':2491,'all40_source_peers':'Exact complete reports retained; no established proof rerun'},'findings':findings,'execution':{'subject_import':0,'provider':0,'native':0,'original_endpoint':0,'ref':0},'activation_authorized_here':False}
out(O/'root_review.json',report);out(O/'independent_checks.json',{'count':len(checks),'checks':checks})
prefix='research/checkpoints/ffba-left-tail-verified52/native637-complete-author-packet-20261223/'
entries=[{'path':prefix+p,'mode':'100644','type':'blob','content':t} for p,t in F.items()]
entries.append({'path':prefix+'AUTHOR_PACKET_INDEX.json','mode':'100644','type':'blob','content':json.dumps({'map':ident(raw),'files':len(F),'individual_full_files_retained':True},indent=2)+'\n'})
entries.extend({'path':p,'mode':'100644','type':'blob','sha':ident(t)['git_blob']} for p,t in sparse.items())
entries.append({'path':H['proposed_workflow'],'mode':'100644','type':'blob','content':F[H['workflow_source']]})
ck('unique candidate paths',len({x['path'] for x in entries})==len(entries))
out(O/'candidate_entries.json',entries)
print(json.dumps({'status':report['status'],'checks':report['checks'],'candidate_paths_pre_peer':len(entries),'author_bytes':sum(len(t.encode()) for t in F.values()),'root_review':ident((O/'root_review.json').read_text())}))
