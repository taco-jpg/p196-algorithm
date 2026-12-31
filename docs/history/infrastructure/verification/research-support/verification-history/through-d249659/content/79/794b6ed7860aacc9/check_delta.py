from pathlib import Path
import json,hashlib,re,difflib,copy
W=Path(__file__).resolve().parent
def pin(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def text(n):return (W/'references'/n).read_text()
def obj(n):return json.loads(text(n))
checks=[]
def check(n,v,e=None):
 checks.append({'name':n,'pass':bool(v),'evidence':e})
 if not v:raise AssertionError(n)
old=text('original.source.lean');new=text('selected.source.lean')
ao=text('original.audit.lean');an=text('selected.audit.lean');parent=text('parent.source.lean')
opening='open BFiveNineFiveFourteenReturn\n  (FiveNineFiveFourteenEarlierAt previous_five_nine_five_fourteen)\n'
qual='_root_.Direct196Overflow.BFiveNineFiveFourteenReturn.'
def forward(s,is_audit=False):
 s=s.replace(opening,'',1)
 s=s.replace('(history : FiveNineFiveFourteenEarlierAt t n d)',
             '(history : '+qual+'FiveNineFiveFourteenEarlierAt t n d)',1)
 if not is_audit:s=s.replace('(previous_five_nine_five_fourteen t n d can head)',
             '('+qual+'previous_five_nine_five_fourteen t n d can head)',1)
 return s
def inverse(s):
 s=s.replace(qual,'')
 s=s.replace('set_option autoImplicit false',opening+'set_option autoImplicit false',1)
 return s
expected={'original.source.lean':'27f777cc26d2bf72ba828ab3bb679113d2a327f4',
 'selected.source.lean':'fc08f9bf778b00784eaafe8d9f12c18f48339d93',
 'original.audit.lean':'75b7059b87b4954eee67459138b05eacf13669b6',
 'selected.audit.lean':'6662a00150b07e9a56c25a979046644ab8d9f034',
 'parent.source.lean':'7c836d1c875be18f00d0844ed4fd27ac00e727e3',
 'source.diff':'d698b07b666cda288df0fc807f3c03d3c741c419',
 'audit.diff':'2edcb8144c9cd40eb1613525015f7438df6b44f4',
 'original.plan.json':'afc3238ad9b206df24270cc572fa21d4c540fa67',
 'selected.plan.json':'85a73acd390804e20e30c39a8a6e1078fe39b03d',
 'original_whole_peer.map.json':'77c08ddb3f99d45e9183e9d32c25c18199a7fa9f'}
for n,h in expected.items():check('exact input '+n,pin(W/'references'/n)['git_blob']==h,pin(W/'references'/n))
check('source forward exact',forward(old)==new)
check('source inverse exact',inverse(new)==old)
check('audit forward exact',forward(ao,True)==an)
check('audit inverse exact',inverse(an)==ao)
check('one removed selective source open',old.count(opening)==1 and opening not in new)
check('one removed selective audit open',ao.count(opening)==1 and opening not in an)
check('exact two qualified source uses',new.count(qual)==2)
check('exact one qualified audit use',an.count(qual)==1)
check('source imports unchanged',re.findall(r'^import .+',new,re.M)==re.findall(r'^import .+',old,re.M))
check('audit imports unchanged',re.findall(r'^import .+',an,re.M)==re.findall(r'^import .+',ao,re.M))
check('parent exact public namespace','namespace Direct196Overflow.BFiveNineFiveFourteenReturn\n' in parent)
for kind,name in [('def','FiveNineFiveFourteenEarlierAt'),('theorem','previous_five_nine_five_fourteen')]:
 check('parent public API '+name,re.search(r'^'+kind+' '+name+r'\b',parent,re.M) is not None)
check('selected predicate body byte-exact',old.split('def FiveNineFiveFourteenSelectedAt',1)[1].split('\ntheorem ',1)[0]==new.split('def FiveNineFiveFourteenSelectedAt',1)[1].split('\ntheorem ',1)[0])
def decls(s):
 return [(m.group(1) or '',m.group(2),m.group(3)) for m in re.finditer(r'^(private )?(theorem|def) (\w+)',s,re.M)]
check('all declaration names/visibility unchanged',decls(old)==decls(new))
check('full3 plus one predicate',[(k,n) for p,k,n in decls(new) if not p]==[('theorem','actual_two_nine_twelve_sixteen_impossible'),('def','FiveNineFiveFourteenSelectedAt'),('theorem','refine_five_nine_five_fourteen_history'),('theorem','previous_five_nine_five_fourteen_selected')])
check('all private proof prefix unchanged',old.split('theorem actual_two_nine_twelve_sixteen_impossible',1)[0].replace(opening,'')==new.split('theorem actual_two_nine_twelve_sixteen_impossible',1)[0])
check('all source prints unchanged',re.findall(r'^#print .+',old,re.M)==re.findall(r'^#print .+',new,re.M))
check('all audit prints unchanged',re.findall(r'^#print .+',ao,re.M)==re.findall(r'^#print .+',an,re.M))
check('exact source diff',''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original/BFiveNineFiveFourteenSelectedReturn.lean',tofile='BFiveNineFiveFourteenSelectedReturn.lean'))==text('source.diff'))
check('exact audit diff',''.join(difflib.unified_diff(ao.splitlines(True),an.splitlines(True),fromfile='original/BFiveNineFiveFourteenSelectedReturn.full3.audit.lean',tofile='BFiveNineFiveFourteenSelectedReturn.full3.audit.lean'))==text('audit.diff'))
po=obj('original.plan.json');pn=obj('selected.plan.json')
check('all accepted rows literal',po['accepted_providers']==pn['accepted_providers'])
check('all pending rows literal',po.get('pending_providers')==pn.get('pending_providers'))
check('graph literal',po['graph']==pn['graph'] and po['topological_order']==pn['topological_order'])
for key in ['source','audit']:
 r=pn['target'][key];actual=pin(W/'references'/('selected.'+key+'.lean'))
 check('new plan selected '+key,all(r[k]==actual[k] for k in actual))
cp=copy.deepcopy(po);cn=copy.deepcopy(pn)
for z in [cp,cn]:
 z['target'].pop('source');z['target'].pop('audit')
check('entire other plan metadata unchanged',cp==cn)
oldpeer=obj('original_whole_peer.map.json')
check('original whole peer source pins retained',oldpeer['source']==pin(W/'references/original.source.lean') and oldpeer['audit']==pin(W/'references/original.audit.lean'))
report={'schema':'p196.59514.namespace-delta-peer.v1','status':'PASS_FOCUSED_SOURCE_API_DELTA_PENDING_ROOT_NATIVE',
 'reviewer':'issue_frontier','source_and_repair_author':'Root','prior_participation':'Reviewer performed original373/0 plus20 whole-source peer; did not author this source or namespace repair. Original review is not represented as having checked repaired bytes.',
 'original_whole_peer':pin(W/'references/original_whole_peer.map.json'),
 'original_source':pin(W/'references/original.source.lean'),'selected_source':pin(W/'references/selected.source.lean'),
 'original_audit':pin(W/'references/original.audit.lean'),'selected_audit':pin(W/'references/selected.audit.lean'),
 'selected_plan':pin(W/'references/selected.plan.json'),
 'failure_boundary':'Root reported original cohort80385 strict failure after68.235670867s at selective open and resulting unresolved parent references. This peer reviews the exact namespace delta; it does not fabricate or certify unavailable original failure receipts. No successor native invoked here.',
 'assessments':[
 'Exact inverse restores the original source and audit. Only the selective parent opening and the three intended short parent references change.',
 'The exact imported parent source defines both referenced declarations publicly under Direct196Overflow.BFiveNineFiveFourteenReturn. Root-qualified identifiers resolve that intended namespace explicitly.',
 'Every mathematical expression and existing proof step is unchanged after restoring the intended parent names. No new guard, mode, width, clock, witness or scalar argument is introduced.',
 'The complete selected predicate body, original witness tuple and SAME-r/K preservation are byte-identical. The input history type names the intended parent explicitly.',
 'All full3 audit assertions, predicate-body assertion and prints remain present. Original accepted/pending rows and graph are literal; only candidate source/audit pins change.',
 'This is a focused repair review inheriting the original whole mathematical review. Native correctness and entire-cohort acceptance remain for Root to establish.'
 ],'check_count':len(checks),'passed':sum(c['pass'] for c in checks),'failed':sum(not c['pass'] for c in checks),'unresolved_findings':0,
 'native_actions':0,'candidate_edits':0,'accepted_proof_replays':0,'checks':checks}
(W/'review.json').write_text(json.dumps(report,indent=2)+'\n')
files={p.relative_to(W).as_posix():{'path':str(p),**pin(p)} for p in sorted(W.rglob('*')) if p.is_file() and p.name not in ['path_map.json','publication_receipt.json']}
mapping={'schema':'p196.59514.namespace-delta-peer-map.v1','status':report['status'],'root':str(W),'passed':report['passed'],'failed':report['failed'],'assessment_count':6,'source':report['selected_source'],'audit':report['selected_audit'],'original_whole_peer':report['original_whole_peer'],'files':files,'native_actions':0}
(W/'path_map.json').write_text(json.dumps(mapping,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'failed':report['failed'],'report':pin(W/'review.json'),'map':pin(W/'path_map.json')}))
