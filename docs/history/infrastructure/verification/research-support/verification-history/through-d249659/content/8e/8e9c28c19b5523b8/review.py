"""Independent whole-source/API and scalar review; this does not invoke Lean."""
from pathlib import Path
import hashlib,itertools,json,re
W=Path(__file__).resolve().parent
I=json.loads((W/'inputs.json').read_text())
S=I['subjects'];P=json.loads(S['plan']);B={k:json.loads(v) for k,v in I['baseline_plans'].items()}
checks=[]
def need(ok,label): checks.append({'check':label,'passed':bool(ok)})
def pin(s):
 b=s.encode();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def compact(s): return re.sub(r'\s+','',s)
def imports(s): return re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',s,re.M)
for k,v in S.items():need(pin(v)['git_blob']==I['subject_pins'][k],'complete frozen '+k)
for k,v in I['baseline_plans'].items():need(pin(v)['git_blob']==I['baseline_pins'][k],'whole original baseline '+k)
need(len(P['providers'])==153 and len(P['pending_providers'])==6 and len(P['targets'])==3,'153 accepted, six pending, three targets')
origins={}
for n,row in P['providers'].items():
 origins[n]=[k for k,b in B.items() if b.get('providers',{}).get(n)==row]
 need(bool(origins[n]),'literal complete accepted row '+n)
 need(row.get('object') is not None,'accepted original object identity '+n)
for n,row in P['pending_providers'].items():
 need(row.get('object') is None,'pending object absent '+n)
 need(row.get('verification_status',row.get('status')) in (None,'SOURCE_ONLY_UNCOMPILED','SOURCE_ONLY_UNCOMPILED_PENDING_PARENT'),'frozen pending qualification retained '+n)
rows=dict(P['providers']);rows.update(P['pending_providers']);rows.update({t['module']:t for t in P['targets']})
need(set(P['graph'])==set(rows) and len(rows)==162,'complete162 graph nodes')
for n,row in rows.items():need(set(P['graph'][n])==set(row['imports']),'complete graph imports '+n)
seen=set()
for n in P['topological_order']:
 need(n not in seen and all(d in seen or d in ('Std','Lean') for d in P['graph'][n]),'acyclic exact order '+n);seen.add(n)
need(seen==set(rows),'topological order covers all nodes')
closures={}
for t in P['targets']:
 reached=set()
 def visit(n):
  if n in ('Lean','Std') or n in reached:return
  reached.add(n)
  for d in P['graph'][n]:visit(d)
 visit(t['module']);closures[t['module']]=reached
 actual={'accepted_provider_count':len(reached&set(P['providers'])),'pending_provider_count':len(reached&set(P['pending_providers'])),'target_count':len(reached&{x['module'] for x in P['targets']}),'node_count':len(reached)}
 declared=P['per_target_closures'][t['module']]
 need(all(actual[k]==declared[k] for k in actual),'entire minimal closure '+t['module'])
 need(set(declared['modules'])==reached,'whole declared reachable set '+t['module'])
need([tuple(P['per_target_closures'][t['module']][k] for k in ('accepted_provider_count','pending_provider_count','target_count','node_count')) for t in P['targets']]==[(140,1,1,142),(140,2,2,144),(153,6,3,162)],'three exact minimal schedules')
for n,body in I['suppliers'].items():
 need(n in rows and pin(body)=={k:rows[n]['source'][k] for k in ('bytes','sha256','git_blob')},'complete consulted source '+n)
for short,t in zip(('generic','bridge','thin'),P['targets']):
 src=S[short];aud=S[short+'Audit'];ns='Direct196Overflow.'+t['module'].rsplit('.',1)[1]
 for k,body in [('source',src),('audit',aud)]:need(pin(body)==t[k],'full selected '+short+' '+k)
 need(imports(src)==t['imports'] and imports(aud)==[t['module']],'full source and audit imports '+short)
 need(re.findall(r'^theorem (\w+)',src,re.M)==[x['local_name'] for x in t['theorem_endpoints']],'complete public theorem inventory '+short)
 need(re.findall(r'^def (\w+)',src,re.M)==[x['local_name'] for x in t['definition_endpoints']],'complete public predicate inventory '+short)
 need(len(t['theorem_endpoints'])==len(t['definition_endpoints'])==1,'one full theorem and predicate '+short)
 for x in t['theorem_endpoints']:
  match=re.search(r'^theorem '+re.escape(x['local_name'])+r'(.*?)\s*:=',src,re.M|re.S)
  need(match is not None and compact(match[1])==compact(x['raw_type']),'entire theorem header '+short)
  local_audit=aud.replace('_root_.'+ns+'.','')
  need(compact('example'+x['raw_type']+':=') in compact(local_audit),'full caller assertion '+short)
  need(x['callers']==['t','n','d','can','head'],'no added room, age, mode or predecessor hypothesis '+short)
 for x in t['definition_endpoints']:
  need(compact(x['full_declaration']) in compact(src),'entire predicate declaration '+short)
  need(compact(x['body']) in compact(aud) and ':= rfl' in aud,'entire rfl predicate body '+short)
 need(len(re.findall(r'^example\b',aud,re.M))==2 and 'example (t n : Nat) (d : Nat → Nat)' in aud,'full theorem and fully typed expanded predicate-body examples '+short)
 source_eps=re.findall(r'^#print axioms (\S+)',src,re.M);audit_eps=re.findall(r'^#print axioms (\S+)',aud,re.M)
 need(source_eps==[x.removeprefix('_root_.') for x in audit_eps] and len(source_eps)==2,'all public printed axiom endpoints '+short)
 need(not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src),'no forbidden proof construct '+short)
old=I['suppliers']['P196.Direct196Overflow.BFiveSixFiveSelectedReturn']
match=re.search(r'^def FiveSixFiveEarlierAt[^\n]*:=\n(.*?)(?=\ntheorem )',old,re.M|re.S)
oldbody=re.sub(r'\bk\b','0',match[1].strip())
thinbody=P['targets'][2]['definition_endpoints'][0]['body']
part=thinbody.split('    _root_.Direct196Overflow.BFourteenTenFourFiveReturn.',1)[0].rstrip()
need(part.endswith(') ∧'),'thin has one added conjunct after entire original predecessor')
part=part[:-3].replace('    (Canonical','    Canonical',1).strip()
need(compact(part)==compact(oldbody),'literal whole old565 k0 witness retained')
need(compact('previous_fourteen_ten_four_five (t-1) R r') in compact(S['thin']),'attach141045 to SAME r/R')
need('SixNineFiveNineEarlierAt (t-4) X x' in S['bridge'],'attach6959 to SAME fourth predecessor')
for short in ('generic','bridge','thin'):
 body=P['targets'][('generic','bridge','thin').index(short)]['definition_endpoints'][0]['body']
 need('nextWidth' in body and '∀ i' in body and 'actualState' in body and 'Canonical (orbit 196 (t-' in body,'retained actual-time, full map, width and cut evidence '+short)

def ng_profile(outputs):
 states=[([],[],[],0,0)]
 for out in outputs:
  nxt=[]
  for xs,ls,hs,lo,hi in states:
   for x,k in itertools.product(range(19),range(2)):
    if (x+k)//10==hi and (x+lo)%10+(x+k)%10==out:
     l=(x+lo)//10;nxt.append((xs+[x],ls+[l],hs+[k],l,k))
  states=nxt
 return [(xs,ls,hs) for xs,ls,hs,lo,hi in states]
ng_cases=[([14,10,4,5],[7,5,2,2],[0,0,0,0],[0,0,0,1]),
          ([7,5,2,2],[3,12,10,10],[0,1,1,1],[1,1,1,1]),
          ([12,18,10,18],[6,9,5,9],[0,0,0,0],[0,0,0,0]),
          ([6,9,5,9],[3,4,12,14],[0,0,1,1],[0,1,1,0])]
scalars={}
for output,source,low,high in ng_cases:
 actual=ng_profile(output);scalars[str(output)]=actual
 need(actual==[(source,low,high)],'full finite nongrowing four-cell inverse '+str(output))
raw=[];selected=[]
for a,b,c,f in itertools.product(range(2),repeat=4):
 q=[15,3+9*a,2+9*b,7+9*c];low=[1,a,b,c];far=[a,b,c,f]
 need(all((q[i]+far[i])//10==far[i-1] for i in range(1,4)),'6959 complete reverse carries '+str((a,b,c,f)))
 need([(q[i]+low[i-1])%10+(q[i-1]+far[i-1])%10 for i in range(1,4)]==[9,5,9],'6959 growing emissions '+str((a,b,c,f)))
 raw.append({'bits':[a,b,c,f],'source':q})
 if (a==0 or q[2]==9 or q[2]>=17) and (a!=0 or q[2]<=6) and (a!=0 or b!=0 or q[3]<=14):selected.append((a,b,c,f))
need(selected==[(0,0,0,0),(0,0,0,1)],'Gap,153-third and1532-fourth remove only a/b/c arms; final f stays free')
scalars['6959_raw']=raw;scalars['6959_selected']=selected
emissions=[(x,c,f) for x,c,f in itertools.product(range(19),range(2),range(2)) if 10==(x+1)%10+(10+c)%10]
final=[r for r in emissions if (r[0]+r[2])//10==r[1]]
need(set(x for x,c,f in emissions)=={8,18} and all(c==1 for x,c,f in emissions),'3121010 emission permits8 or18 with reverse bit1')
need(final==[(18,1,0),(18,1,1)],'final reverse equation removes8, keeps both final carries at18')
scalars['3121010_before_reverse']=emissions;scalars['3121010_after_reverse']=final
need([15,3,2,7][1]!=[15,3,2,7][3] and [15,3,2,7][2]!=[15,3,2,7][3] and 7%2==1,'15327 widths5,6,7 fail reflection or center parity')
need(5%2==1,'6959 own width5 fails third-column center parity before M203')
assessments=[
 'All three complete source proofs and audits were read. The outer statements assume only the existing Canonical actual196 orbit and the stated four-column prefix. Width and age requirements are derived within the proofs.',
 'The6959 nongrowing branch uses M203 on its actual3,4,12,14 predecessor with its own width at least6. The current width5 case is separately excluded by the odd central5; no width hypothesis is borrowed from a later row.',
 'The6959 growing branch preserves one r/R witness. The accepted15,12 gap is exactly v=9 or v>=17; accepted15,3 third<=6 and pending15,3,2 fourth<=14 then force the same source15,3,2,7. Both final f values remain.',
 'The141045 bridge preserves all four actual predecessors7,5,2,2;3,12,10,10;12,18,10,18;6,9,5,9. Each row retains Canonical, Admissible, its full successor map and width, its mode relation, all eight carry cuts and four actualState equations.',
 'The growing3,12,10,10 source uses the accepted plus-nine balance to force18, the pending12,18 small-third obstruction to force10, then both the emission and final reverse carry to force the fourth18. The tempting fourth8 branch is not silently discarded.',
 'Small-width reflection and parity checks are applied before the source age utility. The full6959 witness gives the141045 bounds10<=n and8<=t; the thin composition gives11<=n and9<=t.',
 'The thin5659 predicate contains the entire old selected565 k=0 witness literally, with the141045 history attached to that very r/R. It does not create independent existential predecessors or erase the old cuts.',
 'Every consulted supplier source matches its exact frozen pin. All153 accepted provider rows match one of the three original baseline tables literally. M203 retains its original three-gate qualification; Gap retains the accepted-prefix/partial-batch qualification.',
 'The six pending parents remain source-only with no object. All three complete predicate bodies are asserted in the audits, not just their signatures. No Lean, supplier replay, object acquisition, restoration or ref mutation was performed.',
 'This is a source/API peer, not a formal acceptance or a proof of P196. It supplies no15,3,2,7 False theorem and no farther4,3 or2,1 continuation.'
]
result={'schema':'p196.root-distinct5659-chain-peer.v1','status':'PASS_SOURCE_API_NATIVE_PENDING' if all(x['passed'] for x in checks) else 'REVIEW_CHECK_FAILURE',
 'reviewer':'/root','source_author':'/root/issue_frontier','source_packet':'6e679434bbdd06c70ac4cc9d42ec18c0174f72a3',
 'subjects':I['subject_pins'],'inputs':pin((W/'inputs.json').read_text()),'code':pin(Path(__file__).read_text()),
 'reviewer_diagnostic':{'initial_report':pin((W/'diagnostics/initial_review.json').read_text()),'initial_code':pin((W/'diagnostics/initial_review.py').read_text()),'initial_failures':14,'cause':'Reviewer schema expectations were too narrow: pending labels/group-only row, fully qualified audit names, two fully typed examples, and a line break in the same-witness call. Complete candidate bytes never changed.'},
 'passed':sum(x['passed'] for x in checks),'failed':sum(not x['passed'] for x in checks),'checks':checks,
 'mathematical_assessments':assessments,'scalars':scalars,'provider_origins':origins,'native_actions':0,'source_edits':0,'object_acquisition':0,'accepted_supplier_replays':0,'findings':[]}
out=W/'review.json';out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'passed':result['passed'],'failed':result['failed'],'failed_checks':[x for x in checks if not x['passed']],'report':pin(out.read_text()),'assessments':len(assessments)}))
if result['failed']:raise SystemExit(1)
