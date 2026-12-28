#!/usr/bin/env python3
"""Pure saved-DATA source-delta review. No Lean, controller, provider, or shell execution."""
import hashlib, json, pathlib, re, sys

def fp(data):
    if isinstance(data,str): data=data.encode()
    return dict(bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),
                git_blob_sha1=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),mode='100644')

def declarations(text):
    ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)\b',text))
    return [(m.group(1),text[m.start():ms[i+1].start() if i+1<len(ms) else len(text)]) for i,m in enumerate(ms)]

def telescope(text):
    i=0; out=[]
    while True:
        while i<len(text) and text[i].isspace(): i+=1
        if text[i] not in '({[': return out,text[i:]
        start=i; stack=[]
        for j in range(i,len(text)):
            c=text[j]
            if c in '({[': stack.append(c)
            elif c in ')}]':
                stack.pop()
                if not stack:
                    out.append(text[start:j+1]);i=j+1;break

def verify(p):
    p=pathlib.Path(p); records=[]
    def ck(name,value,detail=None): records.append(dict(check=name,pass_=bool(value),detail=detail))
    def text(name): return (p/name).read_text()
    def data(name): return json.loads(text(name))
    bind=data('CURRENT_INPUT_BINDINGS.json'); comp=data('input/SOURCE_COMPARISON.json')
    old=text('input/FULL_SOURCE_BEFORE.lean.txt'); new=text('input/FULL_SOURCE_REPAIRED.lean.txt')
    audit=text('input/FULL_AUDIT_UNCHANGED.lean.txt'); prior=data('input/ORIGINAL_GENUINE_REVIEW.json')
    run=data('input/FAILED_FULL131_RUN.json'); log=text('input/FAILED_FULL131.log')
    refined=data('reference/REFINED129_RUN.json'); admission=data('reference/REFINED_REPAIR_ADMISSION.json')
    resource=data('reference/FAILED_RESOURCE.json')
    for name,pin in bind['manifest'].items():
        ck('candidate whole identity '+name,fp((p/'input'/name).read_bytes())==pin)
        row=next(r for r in bind['whole_reads'] if r['file']==name)
        ck('independent remote whole read '+name,row['complete'] and all(row[k]==pin[k] for k in pin))
    for name,pin in bind['additional_bindings'].items():
        ck('additional remote whole identity '+name,pin['whole_read'] and all(fp((p/'reference'/name).read_bytes())[k]==pin[k] for k in fp(b'')))
    ck('current raw sole parent',len(bind['raw']['parents'])==1 and bind['raw']['parents'][0]['sha']==comp['closed_failure'])
    ck('raw candidate commit',bind['raw']['sha']==bind['candidate']['commit'])
    ck('raw whole tree',bind['raw']['tree']['sha']==bind['candidate']['whole_tree'])
    expected={bind['candidate']['root']+'/'+n:v['git_blob_sha1'] for n,v in bind['manifest'].items()}
    ck('exact ten added paths',len(bind['delta']['files'])==10 and {r['filename']:r['sha'] for r in bind['delta']['files']}==expected and all(r['status']=='added' for r in bind['delta']['files']))
    before='    rw [cl21, Nat.add_zero, ch22] at he\n    rw [← he]\n'
    after='    rw [cl21, Nat.add_zero, ch22] at he\n    simp only [Nat.add_zero] at he\n    rw [← he]\n'
    ck('unique original edit context',old.count(before)==1)
    ck('unique repaired edit context',new.count(after)==1)
    ck('whole forward replacement',old.replace(before,after,1)==new)
    ck('whole inverse replacement',new.replace(after,before,1)==old)
    ck('exact thirty-five added bytes',len(new.encode())-len(old.encode())==35)
    od=declarations(old);nd=declarations(new)
    ck('exact twenty-two declaration names',[n for n,_ in od]==[n for n,_ in nd] and len(od)==22)
    changed=[]; spans=[]
    for (name,a),(name2,b) in zip(od,nd):
        ah,ab=a.split(':=',1);bh,bb=b.split(':=',1)
        ck('complete header '+name,ah==bh)
        if a!=b: changed.append(name)
        else: ck('whole unchanged declaration '+name,a==b)
        spans.append(dict(name=name,before=fp(a),after=fp(b),header=fp(ah),changed=a!=b))
    ck('only private future22 changed',changed==['mirror_future22_exclusion'])
    private=dict(nd)['mirror_future22_exclusion']; private_header=private.split(':=',1)[0]
    private_type=private_header.split('mirror_future22_exclusion',1)[1]
    private_args,private_tail=telescope(private_type)
    ck('private thirteen original arguments',len(private_args)==13 and private_tail.strip()==':\n    q 22 ≠ 16')
    public_name=prior['endpoint'].split('.')[-1]
    pub=dict(nd)[public_name];oldpub=dict(od)[public_name]
    ck('entire public declaration exact',pub==oldpub)
    ptype=pub.split(':=',1)[0].split(public_name,1)[1]
    ck('whole original source type exact',ptype.strip()==prior['complete_source_type'].strip())
    ck('source full-type alias exact',prior['full_type']==prior['complete_source_type'])
    atype=audit.split('example',1)[1].split(':=',1)[0]
    ck('whole expanded literal type exact',atype.strip()==prior['complete_literal_audit_type'].strip())
    ck('literal full-type alias exact',prior['full_literal_type']==prior['complete_literal_audit_type'])
    args,tail=telescope(ptype)
    ck('seventeen original binders',len(args)==17 and prior['original_binders']==17)
    ck('fourteen original premises',prior['original_premises']==14 and len(args)-3==14)
    prefix=': columnSum d L 4 = 9 → columnSum d L 5 = 8 → columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →'
    ck('five original outer implications',' '.join(tail.split()).startswith(prefix) and prior['original_conclusion_implications']==5)
    ck('no additional public premises',comp['new_public_premises']==0 and prior['additional_public_premises']==0)
    for k,f in [('original_source','FULL_SOURCE_BEFORE.lean.txt'),('repaired_source','FULL_SOURCE_REPAIRED.lean.txt'),('unchanged_audit','FULL_AUDIT_UNCHANGED.lean.txt'),('original_genuine_review','ORIGINAL_GENUINE_REVIEW.json')]:
        ck('author comparison '+k,comp[k]==fp(text('input/'+f)))
    for k,f in [('source',old),('audit',audit)]:
        ck('prior genuine '+k,all(prior[k][x]==fp(f)[x] for x in fp(f)))
    ck('original review candidate retained',prior['candidate']['commit']==comp['original_candidate']==run['original_candidate']['commit'])
    ck('original source-only review qualification',prior['compiled'] is False and prior['native_acceptance'] is False and prior['new_object'] is None)
    ck('imports completely unchanged',[x for x in old.splitlines() if x.startswith('import ')]==[x for x in new.splitlines() if x.startswith('import ')])
    ck('no new admission or unsafe term',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',new))
    ck('actual one error',len(re.findall(r'(?m)^.*?:\d+:\d+: error:',log))==1)
    ck('actual rewrite location',':470:8: error: tactic \'rewrite\' failed' in log)
    he=next(x for x in log.splitlines() if x.startswith('he : '))
    goal=next(x for x in log.splitlines() if x.startswith('⊢ '))
    ck('actual residual additive zero','(C 21 + 0) % 10' in he)
    ck('normalization gives exact goal',he.split(' = ',1)[1].replace('(C 21 + 0)','C 21')+' ≤ 9'==goal[2:])
    ck('existing hsmall application retained',after+'    exact hsmall 21 (by omega)\n' in private)
    ck('only standard Nat additive identity introduced',comp['added_line']=='    simp only [Nat.add_zero] at he')
    ck('failed sorryAx explicitly retained','sorryAx' in log and 'sorryAx' not in new)
    ck('actual failed compile status',run['status']=='FAILED_COMPILE')
    ck('exact one actual native process',run['processes_started']==run['launch_attempts']==1 and len(run['stages'])==1)
    stage=run['stages'][0]
    ck('actual compile rc1 without timeout',stage['stage']=='compile' and stage['returncode']==1 and stage['timed_out'] is False)
    ck('actual elapsed charge retained',stage['seconds']==comp['prior_recorded_wall_seconds']==146.65265735999856)
    ck('zero object replay audit',run.get('object') is None and [x['stage'] for x in run['stages']]==['compile'])
    ck('actual source/audit match',run['source']==fp(old) and run['audit']==fp(audit))
    ck('actual full log match',stage['log']==fp(log))
    ck('actual resource text match',stage['resource']==fp(text('reference/FAILED_RESOURCE.json')))
    ck('actual strict limits',run['limits']==dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200,cpus=1,stack_bytes=67108864))
    ck('actual measured resource limits',resource['cpu']==[1200,1200] and resource['memory']==[8589934592,8589934592] and resource['stack']==[67108864,67108864] and len(resource['affinity'])==1 and resource['stdout_regular_append'] is True)
    ck('unchanged recorded closure postcheck',stage['postcheck']==run['input_scope'])
    ck('exact recorded input scope',run['input_scope']==dict(original_accepted=63,checked_new_predecessors=3,checked_scalar_dependencies=3,total_input_objects=69,standard_objects=1471,runtime_components=5,full5145_equivalence=False))
    ck('sixty-nine input objects',len(run['input_objects'])==69)
    ck('no provider or accepted rebuild',run['provider_calls']==run['old_original_requests']==run['accepted_dependency_rebuilds']==0)
    ck('no native-route acceptance',run['native_route_acceptance'] is False)
    ck('Refined129 current admission exact',run['refined_repair_admission']==fp(text('reference/REFINED_REPAIR_ADMISSION.json')))
    ck('Refined129 full local success',refined['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT')
    ck('Refined129 three completed stages',[x['stage'] for x in refined['stages']]==['compile','official_replay','full_literal_audit'] and all(x['returncode']==0 and not x['timed_out'] for x in refined['stages']))
    refined_path=refined['module'].replace('.','/')+'.olean'
    ck('actual Refined object input equality',run['input_objects'][refined_path]==refined['object'])
    ck('Refined source to current admission',refined['source']==admission['new_source'] and refined['audit']==admission['unchanged_audit'])
    ck('Refined129 authentic stage-count metadata',refined['processes_started']==3 and refined['launch_attempts']==3)
    for file,key in [('RUN.json','FAILED_FULL131_RUN.json'),('ORIGINAL_STDOUT_STDERR.log','FAILED_FULL131.log'),('FULL_SOURCE_FAILED.lean.txt','FULL_SOURCE_BEFORE.lean.txt'),('FULL_AUDIT_UNCHANGED.lean.txt','FULL_AUDIT_UNCHANGED.lean.txt')]:
        r=next(x for x in bind['failure_delta']['files'] if x['filename'].endswith('/'+file))
        ck('immutable failure '+file,r['sha']==fp(text('input/'+key))['git_blob_sha1'])
    ck('source preparation had zero native',comp['native_processes']==0)
    ck('data parser history retained',data('input/PREPARATION_HISTORY.json')['source_repair_unchanged'] is True)
    result=dict(schema=1,status='PASS' if all(r['pass_'] for r in records) else 'FAIL',checks=len(records),failed=sum(not r['pass_'] for r in records),records=records,declaration_bindings=spans,private_argument_count=len(private_args),execution=dict(Lean=0,controller=0,provider=0,old_stage_replays=0))
    return result

if __name__=='__main__':
    p=pathlib.Path(sys.argv[1]);result=verify(p)
    (p/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
    print(json.dumps({k:result[k] for k in ['status','checks','failed']}))
    for r in result['records']:
        if not r['pass_']:print(json.dumps(r))
    sys.exit(bool(result['failed']))
