import base64, gzip, hashlib, json, pathlib, re, sys

root=pathlib.Path(sys.argv[1]); output=pathlib.Path(sys.argv[2])
records=[]
def check(name, condition):
    records.append({'name':name,'pass':bool(condition)})
def raw(name): return (root/name).read_bytes()
def text(name): return raw(name).decode('utf-8')
def js(name): return json.loads(text(name))
def fp(data):
    if isinstance(data,str): data=data.encode()
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'mode':'100644'}
def spans(source):
    found=list(re.finditer(r'^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)',source,re.M))
    return [(m.group(1),source[m.start():found[i+1].start() if i+1<len(found) else source.index('#print axioms',m.start())]) for i,m in enumerate(found)]

before=text('history/R98_FAILED_SOURCE.lean.txt'); after=text('draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean.txt')
delta=js('EXACT_PRIVATE_PROOF_DELTA.json'); old=delta['before_text']; new=delta['after_text']
check('baseline whole source',fp(before)==delta['baseline'])
check('current whole source',fp(after)==delta['current'])
check('one exact old occurrence',before.count(old)==1)
check('one exact current occurrence',after.count(new)==1)
check('forward whole source',before.replace(old,new,1)==after)
check('inverse whole source',after.replace(new,old,1)==before)
check('exact private header',old.split(':= by',1)[0]==new.split(':= by',1)[0])
check('exact current component proof',text('component/MiddleRowSupportIsolated.lean').count(new)==1)
check('exact nine-row definition',text('component/EXACT_ROW_DEFINITION.lean.txt') in before and text('component/EXACT_ROW_DEFINITION.lean.txt') in after)
oldspans=spans(before); newspans=spans(after); declared=js('DECLARATION_BINDINGS.json')['declarations']
check('49 declarations',len(oldspans)==len(newspans)==len(declared)==49)
for i,((n,a),(m,b),d) in enumerate(zip(oldspans,newspans,declared),1):
    check('declaration '+str(i)+' exact name',n==m==d['name'])
    check('declaration '+str(i)+' exact header',a.split(':=',1)[0]==b.split(':=',1)[0])
    check('declaration '+str(i)+' whole span pins',fp(a)==d['before'] and fp(b)==d['after'])
    check('declaration '+str(i)+' only authorized body change',(a!=b) if n=='middle_row_support' else (a==b))
public_name='actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_middle_support'
check('entire public suffix',before[before.index('theorem '+public_name):]==after[after.index('theorem '+public_name):])
check('imports exact',[l for l in before.splitlines() if l.startswith('import ')]==[l for l in after.splitlines() if l.startswith('import ')])
check('literal full audit unchanged',raw('draft/FullTypeAudit.lean.txt')==raw('history/R98_FULL_TYPE_AUDIT.lean.txt'))
types=js('PUBLIC_TYPES.json'); oldtypes=js('history/PRIOR_PUBLIC_TYPES.json')
check('source type whole aliases',types['complete_source_type']==types['full_type']==oldtypes['complete_source_type']==oldtypes['full_type'])
check('literal type whole aliases',types['complete_literal_audit_type']==types['full_literal_type']==oldtypes['complete_literal_audit_type']==oldtypes['full_literal_type'])
check('exact original telescope',types['public_telescope']==oldtypes['public_telescope'])
check('original 17 14 five',types['original_binders']==17 and types['original_premises']==14 and types['original_conclusion_implications']==5 and types['conclusion_implications']==5)
check('no extra public premises',types['additional_public_premises']==0 and types['new_public_premises']==[])
check('current source and audit pins',types['source']==fp(after) and types['audit']==fp(raw('draft/FullTypeAudit.lean.txt')))
check('proof-only type metadata inverse',{**types,'source':oldtypes['source']}==oldtypes)
instrumented_old=text('history/DIAGNOSTIC_SOURCE.lean.txt'); instrumented_new=text('diagnostic/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean.txt')
check('marked source forward',instrumented_old.replace(old,new,1)==instrumented_new)
check('marked source inverse',instrumented_new.replace(new,old,1)==instrumented_old)
marker_delta=js('history/INSTRUMENTATION_DELTA.json'); unmarked=instrumented_new
check('exact 50 old marker commands',len(marker_delta['operations'])==50)
for op in marker_delta['operations']:
    check('physical marker '+str(op['index'])+' remains exact',instrumented_old.count(op['inserted'])==instrumented_new.count(op['inserted'])==1)
    unmarked=unmarked.replace(op['inserted'],'',1)
check('remove exact markers recovers current normal source',unmarked==after)
run=js('diagnostic_history/RUN.json');log=text('diagnostic_history/ORIGINAL_STDOUT_STDERR.log')
check('actual local diagnostic termination',run['status']=='DIAGNOSTIC_FAILED' and run['returncode']==-9 and run['timed_out'] is False and 347<run['seconds']<348)
check('actual marker 46 active',len(run['markers'])==46 and run['markers'][-1].endswith('BEGIN 46 middle_row_support') and 'BEGIN 47 ' not in log)
check('no textual OOM diagnostic','out of memory' not in log.lower())
check('actual diagnostic log pin',fp(log)==run['log'])
check('diagnostic pool/cache unchanged',run['postcheck']['accepted']==63 and run['postcheck']['standard']==1471 and run['postcheck']['runtime_components']==5 and run['postcheck']['full5145_runtime_restored'] is False)
report=js('component/LEAN_VERIFICATION.json'); enc=js('component/OBJECT_ENCODING.json')
check('component all three pass',report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and len(report['stages'])==3 and all(s['returncode']==0 and s['timed_out'] is False for s in report['stages']))
check('one new attempt three processes',report['launch_attempts']==report['native_processes_started']==3)
check('isolated source pin',report['source']==fp(raw('component/MiddleRowSupportIsolated.lean')))
check('expanded scalar audit pin',report['audit']==fp(raw('component/MiddleRowSupportIsolatedAudit.lean')) and 'TwentiethMiddleRows ' not in text('component/MiddleRowSupportIsolatedAudit.lean'))
check('strict 60 second resources',report['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
for stage in report['stages']:
    check(stage['stage']+' original log pin',fp(raw('component/'+stage['log']))['sha256']==stage['log_sha256'])
    check(stage['stage']+' resource receipt pin',fp(raw('component/'+stage['resource_receipt_file']))==stage['resource_receipt'])
    r=js('component/'+stage['resource_receipt_file'])
    check(stage['stage']+' measured strict limits',r['memory']==[8589934592,8589934592] and r['cpu']==[60,60] and r['stack']==[67108864,67108864] and len(r['affinity'])==1)
    check(stage['stage']+' same object',stage['object']==report['object'])
check('official replay empty',raw('component/official_replay.log')==b'')
check('standard axioms only',report['axioms']==['Quot.sound','propext'] and all('sorryAx' not in text('component/'+p) for p in ['compile.log','imported_audit.log']))
encoded=raw('component/MiddleRowSupportIsolated.olean.gz.base64.txt'); compressed=base64.b64decode(encoded,validate=False); obj=gzip.decompress(compressed)
check('encoded carrier pin',fp(encoded)==enc['base64_text'])
check('gzip carrier pin',fp(compressed)==enc['gzip'])
check('reconstructed exact saved object',fp(obj)==enc['object']==report['object'])
scope=js('SOURCE_SCOPE.json')
check('source-only full consumer',scope['native_acceptance'] is False and scope['full_consumer_compiled'] is False and scope['new_full_module_object'] is None and scope['control_approval'] is False)
check('only new private body',scope['private_proof_changed']=='middle_row_support only' and scope['full_native_or_provider_calls']==0 and scope['old_scalar_or_native_reruns']==0)
check('cause and R98 locator remain unproved',scope['external_kill_cause'] is None and scope['R98_failing_declaration'] is None)
check('prior scalar proof remains unchanged',dict(oldspans)['middle_future_scalar']==dict(newspans)['middle_future_scalar'])
check('prior reviewed source matches exact baseline',js('references/PRIOR_GENUINE_SOURCE_REVIEW.json')['source']['sha256']==fp(before)['sha256'])
for path in ['draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean.txt','component/MiddleRowSupportIsolated.lean']:
    check(path+' no placeholder or new axiom',re.search(r'\b(sorry|admit|axiom|unsafe)\b',text(path)) is None)
result={'schema':1,'status':'PASS_BOUNDED_CURRENT_REPAIR_DATA' if all(x['pass'] for x in records) else 'FAIL','checks':len(records),'passed':sum(x['pass'] for x in records),'failed':sum(not x['pass'] for x in records),'records':records,'native_or_provider_execution':0,'historical_suites_rerun':0,'separate_scalar_enumeration':0}
with output.open('x') as f: f.write(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='records'}))
if result['failed']: print(json.dumps([x for x in records if not x['pass']],indent=2));sys.exit(1)
