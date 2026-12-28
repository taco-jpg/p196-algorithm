from pathlib import Path
import json,re,hashlib,sys
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/workspace/scratch/audit-one-eight-zero-nine-future-entry-source183-0001')
out=Path(__file__).resolve().parent
packet=base/'packet'
records=[]
def check(name,value):
    records.append({'name':name,'pass':bool(value)})
    if not value:
        (out/'FAILED_REVIEW_DATA.json').write_text(json.dumps({'failed':name,'records':records,'native_runs':0},indent=2)+'\n')
        raise AssertionError(name)
def fp(s):
    b=s.encode() if isinstance(s,str) else s
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
load=lambda n:json.loads((packet/n).read_text())
desc=json.loads((base/'PUBLICATION_COMPLETE.json').read_text())
readback=json.loads((base/'readback/SOURCE_READBACK.json').read_text())
files={x['path']:(packet/x['path']).read_text() for x in readback['files']}
for x in readback['files']:
    check('whole-input:'+x['path'],fp(files[x['path']])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
check('61-current-leaves',len(files)==61)
check('candidate-identity',desc['candidate']['commit']==readback['candidate']['commit']=='f0d4f99187371d412b67d86d63d4d9fa059da18b')
check('author-sidecar-body',fp((base/'readback/SOURCE_READBACK.json').read_bytes())=={k:desc['readback'][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
parent=load('reference/Parent_SOURCE_READBACK.json')
pbindings=load('PARENT_FILE_BINDINGS.json')
for x in pbindings['files']:
    source_name=x['file'][7:] if x['file'].startswith('parent/') else x['file']
    old=next(y for y in parent['complete_whole_reads'] if y['path']==source_name)
    check('parent-exact-alias:'+x['file'],all(x[k]==old[k] for k in ['bytes','sha256','git_blob_sha1','mode']))
check('full37-parent-aliases',len(pbindings['files'])==37)
def theorem(s,name):
    m=re.search(r'(?m)^theorem\s+'+re.escape(name)+r'\b',s)
    if not m:raise ValueError('missing theorem '+name)
    start=m.end();depth=0;colon=None;assign=None
    for i in range(start,len(s)):
        c=s[i]
        if c in '([{':depth+=1
        elif c in ')]}':depth-=1
        elif c==':' and depth==0:
            if s[i:i+2]==':=':assign=i;break
            if colon is None:colon=i
    if colon is None or assign is None:raise ValueError('theorem delimiters '+name)
    nxt=re.search(r'(?m)^(?:private\s+)?(?:theorem|def|end)\b',s[assign+2:])
    end=assign+2+nxt.start() if nxt else len(s)
    header=s[start:colon]
    args=[];at=0
    while at<len(header):
        while at<len(header) and header[at].isspace():at+=1
        if at==len(header):break
        if header[at] not in '([{':raise ValueError('binder '+name+':'+header[at:at+30])
        begin=at;stack=[header[at]];at+=1
        while stack:
            c=header[at]
            if c in '([{':stack.append(c)
            elif c in ')]}':stack.pop()
            at+=1
        group=header[begin+1:at-1];lhs=group.split(':',1)[0].strip()
        args.extend(lhs.split())
    return {'type':s[start:assign].strip(),'header':header.strip(),'result':s[colon+1:assign].strip(),'args':args,'proof':s[assign+2:end].strip()}
def definition(s,name):
    m=re.search(r'(?m)^def\s+'+re.escape(name)+r'\b',s)
    if not m:raise ValueError('missing definition '+name)
    end=s.find('\n\n',m.start())
    block=s[m.start():end if end>=0 else len(s)].strip()
    return block,block.split(':=',1)[1].strip()
defs=load('LITERAL_DEFINITION_BINDINGS.json')['definitions']
templates={}
for name,row in defs.items():
    block,body=definition(files[row['file']],name)
    check('whole-definition:'+name,fp(block)==row['whole_declaration'])
    check('definition-body:'+name,body==row['body'])
    templates[name]={'args':row['args'],'body':body}
for name in ['ZeroExitReflectedRows','TransientReflectedCarryPorts']:
    block,body=definition(files['parent/draft/HeadTenTransientReflectedCarries.lean'],name)
    t=load('parent/LITERAL_EXPANSION_TEMPLATES.json')['templates'][name]
    check('parent-appended-template:'+name,body==t['body'])
    templates[name]={'args':t['args'],'body':body}
def atom(s,i):
    while s[i].isspace():i+=1
    start=i
    if s[i]=='(':
        depth=1;i+=1
        while depth:
            if s[i]=='(':depth+=1
            if s[i]==')':depth-=1
            i+=1
        return s[start:i],i
    m=re.match(r"[A-Za-z_][A-Za-z_0-9']*|[0-9]+",s[i:])
    if not m:raise ValueError('argument atom '+s[i:i+30])
    return m.group(),i+len(m.group())
pattern=re.compile(r'\b('+'|'.join(sorted(templates,key=len,reverse=True))+r')\b')
def expand(s):
    for iteration in range(40):
        m=pattern.search(s)
        if not m:return s
        row=templates[m.group()];at=m.end();args=[]
        for _ in row['args']:
            a,at=atom(s,at);args.append(a)
        replacement=row['body']
        params=dict(zip(row['args'],args))
        replacement=re.sub(r"\b[A-Za-z_][A-Za-z_0-9']*\b",lambda t:params.get(t.group(),t.group()),replacement)
        s=s[:m.start()]+'('+replacement+')'+s[at:]
    if pattern.search(s):raise ValueError('expansion depth')
    return s
norm=lambda s:re.sub(r'\s+','',s)
interfaces=load('PUBLIC_INTERFACES.json')['interfaces']
derived=[]
for idx,row in enumerate(interfaces):
    source_file=row['source_file'];audit_file=source_file.replace('.lean','Audit.lean')
    a=theorem(files[source_file],row['name']);b=theorem(files[audit_file],row['literal_name'])
    check('source-arity:'+row['name'],len(a['args'])==[15,15,26,31,50][idx])
    check('literal-arity:'+row['name'],len(b['args'])==len(a['args']))
    check('argument-names:'+row['name'],a['args']==b['args']==row['args'])
    if idx<3:
        check('complete-expanded-new-type:'+row['name'],norm(expand(a['type']))==norm(b['type']))
    check('literal-complete-application:'+row['name'],(' '.join(a['args'])) in re.sub(r'\s+',' ',b['proof']))
    check('literal-calls-exact-endpoint:'+row['name'],row['name'] in b['proof'])
    derived.append({'name':row['name'],'arity':len(a['args']),'header_binding':fp(a['header']),'literal_header_binding':fp(b['header']),'full_source_type_binding':fp(a['type']),'full_literal_type_binding':fp(b['type']),'proof_binding':fp(a['proof'])})
composition=load('SOURCE_COMPOSITION.json')
locations={'G':('parent/draft/HeadTenTransientReflectedCarries.lean','draft/OneEightLow111ZeroNineFutureEntry.lean'),'A':('parent/draft/SeventeenOneU26OneTransientReflectedCarries.lean','draft/SeventeenOneU26OneZeroNineFutureEntry.lean'),'GL':('parent/draft/HeadTenTransientReflectedCarriesAudit.lean','draft/OneEightLow111ZeroNineFutureEntryAudit.lean'),'AL':('parent/draft/SeventeenOneU26OneTransientReflectedCarriesAudit.lean','draft/SeventeenOneU26OneZeroNineFutureEntryAudit.lean')}
for row in composition['operations']:
    oldname,newname=locations[row['kind']]
    a=theorem(files[oldname],row['old_name']);b=theorem(files[newname],row['new_name'])
    check('whole-parent-header:'+row['kind'],a['header']==b['header'])
    check('unique-selected-tail-before:'+row['kind'],a['type'].count(row['before'])==1)
    check('unique-selected-tail-after:'+row['kind'],b['type'].count(row['after'])==1)
    check('whole-parent-type-forward:'+row['kind'],a['type'].replace(row['before'],row['after'])==b['type'])
    check('whole-parent-type-inverse:'+row['kind'],b['type'].replace(row['after'],row['before'])==a['type'])
for a,b in [(composition['operations'][0],composition['operations'][2]),(composition['operations'][1],composition['operations'][3])]:
    check('complete-selected-literal-tail:'+a['kind'],norm(expand(a['after']))==norm(b['after']))
generic=files['draft/OneEightLow111ZeroNineFutureEntry.lean']
copies=load('EXACT_HELPER_REUSES.json')['copies']
for x in copies:
    check('exact-copy-current:'+x['name'],generic.count(x['whole_block'])==1)
    check('exact-copy-supplier:'+x['name'],files[x['origin']].count(x['whole_block'])==1)
    check('exact-copy-fingerprint:'+x['name'],fp(x['whole_block'])==x['binding'])
check('six-exact-private-copies',len(copies)==6)
scope=load('SOURCE_SCOPE.json')
check('source-only-status',scope['status']=='SOURCE_ONLY_UNCOMPILED' and scope['native_acceptance'] is False)
check('no-new-caller-premises',scope['new_caller_premises']==0)
check('guards-retained',scope['guards']['inherited_leading']==12 and scope['guards']['inherited_later']==5 and scope['guards']['new_conclusion_guards']==['U(exit+1)=0','U(exit+2)=9'])
check('SAME-complete-witness-list',scope['same_witnesses']==['A','P','U','V','W','L','j','exit'])
for source_file in ['draft/OneEightLow111ZeroNineFutureEntry.lean','draft/SeventeenOneU26OneZeroNineFutureEntry.lean']:
    check('no-proof-bypass:'+source_file,not re.search(r'\b(?:sorry|admit|unsafe|native_decide|axiom)\b',files[source_file]))
    full=theorem(files[source_file],'same_complete_phase_b_zero_nine_future_entry' if 'Seventeen' not in source_file else 'same_u26_one_phase_b_zero_nine_future_entry')
    check('same-j-selection:'+source_file,'obtain ⟨j,prior,exits⟩ := previous.2' in full['proof'])
    check('same-exit-selection:'+source_file,'obtain ⟨exit,data⟩ := exits phaseB firstFourteen secondFourteen' in full['proof'])
    check('same-original-projection:'+source_file,'have original := data.1.1.1' in full['proof'])
    check('derived-ancestor-room:'+source_file,'have room := joined.2.1.1' in full['proof'])
    check('same-ancestor-successor:'+source_file,'A P V (exit+1) hA (by omega) hGrowA hAP original.2.2.2.2.2.1' in full['proof'])
check('derived-strict-predecessor-room','have afterRoom : i+3<W := by' in generic and 'room_after_nonhead P W (i+2) hP room hP0' in generic)
check('checked-lower-transfer-reused','P196.Research.ActualAncestorPhaseClosure.same_lower_ancestor_phase_step' in generic)
check('Q11-contradiction-connected','rw [c0,rEighteen] at rHigh' in generic)
check('Q13-q-only-exclusion-connected','((same_nine_thirteen_next_not_eighteen q L i' in generic)
check('Q14-survivor-retained','exact ⟨q14,rNine,qNine,tBack,rBack⟩' in generic)
check('reflected-q-bit-free','4+carry q (L-(i+2))' in generic)
check('conditional-canonical-future','(q (i+1)=9 →' in theorem(generic,'same_nine_four_back_entry_next_ports')['result'])
check('actual-head-derived','have hP0 : P 0=10 := by' in files['draft/SeventeenOneU26OneZeroNineFutureEntry.lean'])
author=load('AUTHOR_DATA_REPORT.json')
check('saved155-author-records-authenticated',author['passed']==len(author['checks'])==155 and author['failed']==0 and all(x['pass'] for x in author['checks']))
check('current-source-has-no-native-claim',scope['native_runs']==scope['official_replays']==scope['imported_audit_runs']==0 and scope['new_object'] is None)
result={'schema':1,'status':'PASS_INDEPENDENT_SOURCE_DELTA_DATA_UNCOMPILED','candidate':desc['candidate'],'readback':desc['readback'],'passed':len(records),'failed':0,'records':records,'interfaces':derived,'parent_genuine_peer':'PENDING_AT_SOURCE_FREEZE; no completed locator supplied at current review','parent_statement_retention':'All four entire source/literal type inverses passed','author155_reexecuted':False,'old_suite_runs':0,'native_runs':0,'source_changes':0}
(out/'CURRENT_INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'passed':len(records),'failed':0,'native_runs':0}))
