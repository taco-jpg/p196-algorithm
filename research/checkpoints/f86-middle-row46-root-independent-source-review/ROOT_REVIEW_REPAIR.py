import base64, gzip, hashlib, json, pathlib, re

B = pathlib.Path(__file__).resolve().parent
P = B / 'immutable_inputs'
E = pathlib.Path('/workspace/scratch/root64-six-r98-original-20261225/evidence/r64-middle-eleven-twelve-through-seventeen-native')
NAME = 'OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport'
records = []
def fp(data):
    if isinstance(data, str): data = data.encode()
    return {'bytes':len(data), 'sha256':hashlib.sha256(data).hexdigest(), 'git_blob_sha1':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(), 'mode':'100644'}
def check(label, ok):
    records.append({'name':label, 'pass':bool(ok)})
def read(name): return (P/name).read_text()
def js(name): return json.loads(read(name))
remote=json.loads((B/'REMOTE_INPUT_BINDINGS.json').read_text())
for name,expected in remote.items(): check('actual complete Git body '+name,fp((P/name).read_bytes())==expected)
before=(E/'lean/P196/Actual196NongrowthAdjacency'/f'{NAME}.lean').read_text()
before_audit=(E/'lean/Audits'/f'{NAME}.lean').read_bytes()
after=read('draft/'+NAME+'.lean.txt'); audit=(P/'draft/FullTypeAudit.lean.txt').read_bytes()
check('actual failed original source',fp(before)['sha256']=='dd0b6376fce76c036a028390a22867b9ffe6a7cafb9aa52654ced801ac987b20')
check('actual original audit',fp(before_audit)['sha256']=='6f125b4523b6457808e21db8f24a49143b29d14d08dcd0f40c4fc2ea39c9f103')
check('current whole source',fp(after)['sha256']=='71cec61d78c2b07e43302f0d18befd9a1e91fd64f895b1e9d4778d3a08a5177b')
check('literal full audit remains byte exact',audit==before_audit)
def spans(text):
    declarations=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)',text))
    end=text.index('\n#print axioms ',declarations[-1].start())+1
    return [(m.group(1),text[m.start():declarations[i+1].start() if i+1<len(declarations) else end]) for i,m in enumerate(declarations)]
old=spans(before); new=spans(after)
check('exact 49 declarations',len(old)==len(new)==49)
for index,((name,previous),(current,body)) in enumerate(zip(old,new),1):
    check(f'declaration {index} exact name',name==current)
    check(f'declaration {index} complete type unchanged',previous.split(':=',1)[0]==body.split(':=',1)[0])
    check(f'declaration {index} whole body unchanged or only46',(previous!=body and index==46) if name=='middle_row_support' else previous==body)
oldpart=dict(old)['middle_row_support'];newpart=dict(new)['middle_row_support']
check('forward one-declaration replacement exact',before.count(oldpart)==1 and before.replace(oldpart,newpart,1)==after)
check('inverse one-declaration replacement exact',after.count(newpart)==1 and after.replace(newpart,oldpart,1)==before)
check('public suffix exact',before[before.index('theorem actual196_'):]==after[after.index('theorem actual196_'):])
delta=js('EXACT_PRIVATE_PROOF_DELTA.json')
check('author delta joins actual bodies',delta['before_text']==oldpart and delta['after_text']==newpart and delta['baseline']==fp(before) and delta['current']==fp(after))
component=read('component/MiddleRowSupportIsolated.lean'); caudit=read('component/MiddleRowSupportIsolatedAudit.lean')
check('exact checked replacement inserted',component.count(newpart)==1)
row=dict(old)['TwentiethMiddleRows'].rstrip()
check('same nine-row definition in isolated component',row in component)
wrapper=component.split('theorem checked_middle_row_support',1)[1].split(':=',1)[0]
private=oldpart.split('private theorem middle_row_support',1)[1].split(':=',1)[0]
check('checked public wrapper exact private type',wrapper==private)
left=caudit.split('theorem literal',1)[1].split(':=',1)[0]
check('literal wrapper same complete arguments',left.split(' :\n',1)[0]==private.split(' :\n',1)[0])
check('literal audit applies exact checked wrapper','checked_middle_row_support x q19 v w q a b c hxlo hxhi ha hb hc hv hw hq h19 hF16 hF17 hNotAB hNotZero' in caudit)
definition=row.split(':=',1)[1].strip()
for source,target in [('u20','x'),('q19','q19'),('q20','q'),('cu','a'),('ct','b'),('cr','c')]:
    definition=re.sub(r'\b'+source+r'\b',target,definition)
check('literal audit exact all nine expanded rows',re.sub(r'\s+',' ',definition) in re.sub(r'\s+',' ',caudit))
types=js('PUBLIC_TYPES.json');prior=js('history/PRIOR_PUBLIC_TYPES.json')
for key in ['complete_source_type','full_type','complete_literal_audit_type','full_literal_type','public_telescope','original_binders','original_premises','original_conclusion_implications','conclusion_implications','additional_public_premises','new_public_premises']:
    check('full interface preservation '+key,types[key]==prior[key])
check('retained17binders14premises5implications',types['original_binders']==17 and types['original_premises']==14 and types['conclusion_implications']==5 and types['additional_public_premises']==0)
report=js('component/LEAN_VERIFICATION.json'); enc=js('component/OBJECT_ENCODING.json')
encoded=(P/'component/MiddleRowSupportIsolated.olean.gz.base64.txt').read_bytes()
compressed=base64.b64decode(encoded.strip(),validate=True); obj=gzip.decompress(compressed)
check('complete saved component carrier',fp(encoded)==enc['base64_text'] and fp(compressed)==enc['gzip'])
check('exact saved component object',fp(obj)==enc['object']==report['object'] and fp(obj)['sha256']=='3359a46483c58a1be9995003cfab26f3b05b5bfebd34cbe6b8f77b609ff018bb')
check('saved component source audit binds',report['source']==fp(component) and report['audit']==fp(caudit))
check('three actual passing stages',report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and [s['stage'] for s in report['stages']]==['compile','official_replay','imported_audit'] and all(s['returncode']==0 and not s['timed_out'] for s in report['stages']))
check('strict component limits',report['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
for stage in report['stages']:
    n=stage['stage'];log=(P/'component'/stage['log']).read_bytes();resource_file=P/'component'/stage['resource_receipt_file'];limits=json.loads(resource_file.read_text())
    check(n+' saved original log exact',fp(log)['sha256']==stage['log_sha256'])
    check(n+' strict measured limits',fp(resource_file.read_bytes())==stage['resource_receipt'] and limits['memory']==[8589934592]*2 and limits['cpu']==[60]*2 and limits['stack']==[67108864]*2 and len(limits['affinity'])==1)
    check(n+' same checked object',stage['object']==fp(obj))
check('official replay exact and empty',(P/'component/official_replay.log').read_bytes()==b'' and report['stages'][1]['command'][-1]=='MiddleRowSupportIsolated')
check('standard component axioms only',report['axioms']==['Quot.sound','propext'])
check('no source placeholders or custom axioms',not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b',after+'\n'+component))
check('no literal audit placeholders','sorry' not in caudit and 'sorryAx' not in read('component/compile.log')+read('component/imported_audit.log'))
scope=js('SOURCE_SCOPE.json')
check('whole consumer remains uncompiled',scope['full_consumer_compiled'] is False and scope['native_acceptance'] is False and scope['new_full_module_object'] is None)
check('no inferred historical kill cause',scope['external_kill_cause'] is None and scope['R98_failing_declaration'] is None)
result={'schema':1,'status':'PASS_ROOT_INDEPENDENT_EXACT_PRIVATE_REPAIR' if all(r['pass'] for r in records) else 'FAIL','candidate':'25399f4676dfebc251249d9dfb7f1b2dbd4bda7d','author_readback':'7ca4956aea02326bb0a05859950b1af816c9fc97','records':records,'checks':len(records),'failed':sum(not r['pass'] for r in records),'source':fp(after),'audit':fp(audit),'baseline':fp(before),'private_before':fp(oldpart),'private_after':fp(newpart),'component_saved_verification':report,'component_reconstructed_object':fp(obj),'whole_Git_inputs':remote,'independent_review':True,'author_reports_rerun':0,'new_Lean_stages':0,'full_consumer_compiled':False,'native_acceptance':False,'P196':'UNDECIDED'}
with (B/'ROOT_INDEPENDENT_SOURCE_REVIEW.json').open('x') as f: f.write(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','checks','failed','source','audit']}))
if result['failed']:
    print(json.dumps([r for r in records if not r['pass']],indent=2))
    raise SystemExit(1)
