from pathlib import Path
import hashlib,json,re

ROOT=Path(__file__).resolve().parent
records=[]
def read(name):return (ROOT/name).read_text()
def js(name):return json.loads(read(name))
def pin(s):
    b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def check(name,ok,detail=None):records.append({'check':name,'pass':bool(ok),'detail':detail})
def decl(s,name):
    m=re.search(r'(?m)^(?:private )?(?:theorem|abbrev) '+re.escape(name)+r'\b',s);assert m,name
    n=re.search(r'(?m)^(?:(?:private )?(?:theorem|abbrev) |#print |end )',s[m.end():])
    return s[m.start():m.end()+n.start() if n else len(s)]
def body(s,name):return decl(s,name).split(':=',1)[1].strip()
def norm(s):return re.sub(r'\s+','',s)
def atoms(s,count):
    out=[];i=0
    while len(out)<count:
        while i<len(s) and s[i].isspace():i+=1
        start=i
        if s[i]=='(':
            level=0
            while i<len(s):
                c=s[i];i+=1;level+=(c=='(')-(c==')')
                if level==0:break
        else:
            while i<len(s) and not s[i].isspace():i+=1
        out.append(s[start:i])
    return out
def strip_outer(s):
    s=s.strip()
    while s.startswith('('):
        level=0;end=None
        for i,c in enumerate(s):
            if c=='(':level+=1
            elif c==')':
                level-=1
                if level==0:end=i;break
        if end!=len(s)-1:break
        s=s[1:-1].strip()
    return s
def split_top(s,symbol):
    s=strip_outer(s);level=0;points=[]
    for i,c in enumerate(s):
        if c in '([{':level+=1
        elif c in ')]}':level-=1
        elif c==symbol and level==0:points.append(i)
    return [s[a+1:b].strip() for a,b in zip([-1]+points,points+[len(s)])]
def groups(s):
    result=[];i=s.index('(')
    while i<len(s):
        if s[i]!='(':i+=1;continue
        start=i;level=0
        while i<len(s):
            c=s[i];i+=1;level+=(c=='(')-(c==')')
            if level==0:break
        result.append(s[start:i])
    return result

ids=js('SOURCE_AND_AUDIT_IDENTITIES.json');pub=js('PUBLIC_TYPES.json')
s=read('source/'+ids['module'].replace('.','/')+'.lean');a=read('audit/FullTypeAudit.lean')
p=read('reference/PARENT_SOURCE.lean.txt');pa=read('reference/PARENT_LITERAL_AUDIT.lean.txt');pc=read('reference/PARENT_CORE_SOURCE.lean.txt')
sup=read('reference/FIVE_ROWS49_SUPPLIER_SOURCE.lean.txt');sup_a=read('reference/FIVE_ROWS49_SUPPLIER_LITERAL_AUDIT.lean.txt')
st=next(x for x in js('reference/FIVE_ROWS49_SUPPLIER_PUBLIC_TYPES.json')['public_endpoints'] if x['name']=='same_u26_one_return40_five_rows49')
old='actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_same_witness_high100_support'
new=ids['endpoint'].rsplit('.',1)[1]
old_header=decl(p,old).split(' := by',1)[0]
check('current_source_identity',pin(s)==ids['source'])
check('current_audit_identity',pin(a)==ids['audit'])
check('public_header_occurs_whole',pub['public_source_header'] in s)
check('literal_header_occurs_whole',pub['public_literal_header'] in a)
check('entire_original17_header_and_five_guards_unchanged',pub['public_source_header'].replace(new,old,1).replace('FullFiveRows49Conclusion t d L','FullHigh100Conclusion t d L')==old_header)
check('literal_header_exact_counterpart',pub['public_literal_header']==pub['public_source_header'].replace('theorem '+new,'example',1).replace('FullFiveRows49Conclusion','LiteralFiveRows49Conclusion'))
g=groups(pub['public_source_header'].split(' :\n',1)[0])
check('actual_original17_groups',len(g)==17)
check('actual_fourteen_proof_arguments',len(g)-3==14)
check('five_outer_implications',pub['public_source_header'].split(' :\n',1)[1].count('→')==5)
check('no_new_caller_premises',ids['new_caller_premises']==[])
check('whole_High100_first_conjunct',body(s,'FullFiveRows49Conclusion')=='FullHigh100Conclusion t d L ∧ GuardedFiveRows49WitnessConclusion t d L')
check('whole_same_witness_High100_first_conjunct',body(s,'FiveRows49Witness')=='High100Witness t d a p L V W ∧ FiveRows49GuardedPort d p L W')
check('outer_nine_guards_unchanged',body(s,'GuardedFiveRows49WitnessConclusion').replace('FiveRows49Witness','High100Witness')==body(p,'GuardedHigh100WitnessConclusion'))
check('same_selected_a_p_V_W_hExisting_returned','a, p, V, W, hExisting, ?_' in s)
check('same_parent_projection','have hParent : ParentWitness t d a p L V W := hExisting.1.1.1' in s)
check('same_forward_projection','have hForward : Forward26Witness t d a p L V W := hParent.1.1.1.1' in s)
check('parent_extended_witness_definition',body(pc,'ExtendedWitness')=='PackedWitness t d a p L V W ∧ FullNineGuardedPort d a p L V W')
check('parent_legacy_witness_definition',body(pc,'PackedWitness')=='ParentWitness t d a p L V W ∧ LegacyGuardedPorts d a p L V W')
check('parent_high100_witness_definition',body(p,'High100Witness')=='ExtendedWitness t d a p L V W ∧ High100GuardedPort d a p L V W')
check('five_entry_guards_returned',body(s,'FiveRows49GuardedPort').count('→')==5)
check('U26one_and_U27nine_are_returned','columnSum d L 26 = 1 →\n  columnSum d L 27 = 9 →' in body(s,'FiveRows49GuardedPort'))
for name in ['row_bit','seven_index','actual_growing_data']:
    check('exact_parent_private_copy.'+name,decl(s,name)==decl(p,name))
frame=decl(s,'same_original_witness_five_rows49_port');adapt=js('FRAME_ADAPTATION.json');inverse=frame
for i,op in reversed(list(enumerate(adapt['operations']))):
    check('unique_exact_frame_inverse.'+str(i+1),inverse.count(op['after'])==1)
    inverse=inverse.replace(op['after'],op['before'],1)
check('whole_frame_inverse',inverse==decl(p,'same_original_witness_high100_port'))
call='exact (P196.Research.SeventeenOneU26OneReturn40FiveRows49.same_u26_one_return40_five_rows49\n'
check('one_actual50_application',frame.count(call)==1)
calltext=frame.split(call,1)[1].rsplit(').2',1)[0]
actual=atoms(calltext,62)
expected=['(columnSum a V)','(columnSum p W)','(columnSum d L)','V','W','L','hA','hP','hUad','hTad','hRad','hQad','hB','hV26','hWV','hLW','hGrowA','hGrowP','hAP','hPU','hA0','hA24','hAl25','hP25','hPl25','hcU','hcT','hcR','hg','h0','h1','hsmall','hQ20twelve','hQ21ten','hQ22seventeen','hQ23one','hQ24nine','hQ25nine','hOne24.1','hOne24.2.1','hR23','hOne24.2.2','hU25','hT25','hR25','hUh26','hTh26','hRh26','hU26one','hU27nine']
check('exact50_parameter_schema',st['argument_count']==50 and len(st['arguments'])==len(expected)==50)
for i,(parameter,want,got) in enumerate(zip(st['arguments'],expected,actual[:50])):
    check('supplier_argument.'+str(i+1)+'.'+parameter,got==want,{'actual':got})
guard_names=['h28','h29','h31','hP31','h32','hQ32','h33','h35','hQ35','hQ36','hQ37','hQ40']
for i,(want,got) in enumerate(zip(guard_names,actual[50:])):check('returned_guard_application.'+str(i+1),got==want)
check('twelve_guards_introduced_inside_port','  intro '+' '.join(guard_names)+'\n' in frame)
check('supplier_second_conjunct_only',frame.rstrip().endswith('hQ37 hQ40).2'))
check('supplier_source_header_complete',st['complete_source_header'] in sup)
check('supplier_literal_header_complete',st['complete_literal_audit_header'] in sup_a)
parts=split_top(st['complete_source_header'].split('(hU27nine : U 27 = 9) :\n',1)[1],'→')
check('supplier_has_twelve_returned_guards',len(parts)==13)
pair=split_top(parts[-1],'∧');check('supplier_full_parent_plus_new_tail',len(pair)==2)
currentparts=split_top(body(s,'FiveRows49Result'),'→')
lateparts=split_top(currentparts[-1],'→')
check('current_twelve_guards_and_three_late_guards',len(currentparts)==13 and len(lateparts)==4)
for i,(left,right) in enumerate(zip(parts[:12],currentparts[:12])):check('returned_guard_type.'+str(i+1),norm(left)==norm(right))
check('exact_supplier_tail_returned',norm(strip_outer(currentparts[-1]))==norm(strip_outer(pair[1])))
oldparts=split_top(body(p,'High100Result'),'→')
check('entire_supplier_parent_is_existing_High100',norm(strip_outer(pair[0]))==norm(strip_outer(oldparts[-1])))
check('full_high100_guard_prefix_preserved',[norm(x) for x in oldparts[:12]]==[norm(x) for x in parts[:12]])
check('late_Q42_Q44_U46_guards_remain',lateparts[:3]==['Q U L 42=15','Q U L 44=15','U 46=4'])
check('new_U49_six_exclusion_present','U 49≠6 ∧' in body(s,'FiveRows49Result'))
check('five_row_disjunctions_only',body(s,'FiveRows49Result').count(' ∨\n')==4)
check('literal_new_result_exact',body(a,'LiteralFiveRows49Result')==body(s,'FiveRows49Result'))
aliases=re.findall(r'(?m)^private abbrev ([A-Za-z0-9_]+)',pa)
check('all75_inherited_literal_abbreviations',len(aliases)==75)
for name in aliases:check('exact_parent_literal_declaration.'+name,decl(a,name)==decl(pa,name))
check('full_literal_first_conjunct',body(a,'LiteralFiveRows49Conclusion').startswith('LiteralHigh100Conclusion t d L ∧'))
check('literal_same_existing_witness_retained',body(a,'LiteralFiveRows49Witness').startswith('LiteralHigh100Witness t d a p L V W ∧'))

def replace1(s,key,value):
    assert s.count(key)==1,(key,s.count(key))
    return s.replace(key,'('+value+')',1)
src=body(s,'FullFiveRows49Conclusion')
assert src.count('GuardedFiveRows49WitnessConclusion t d L')==1
src=src.replace('GuardedFiveRows49WitnessConclusion t d L',body(s,'GuardedFiveRows49WitnessConclusion'),1)
src=replace1(src,'FiveRows49Witness t d a p L V W',body(s,'FiveRows49Witness'))
src=replace1(src,'FiveRows49GuardedPort d p L W',body(s,'FiveRows49GuardedPort'))
lit=body(a,'LiteralFiveRows49Conclusion')
lit=replace1(lit,'LiteralFiveRows49Witness t d a p L V W',body(a,'LiteralFiveRows49Witness'))
src=src.replace('FullHigh100Conclusion','PARENT_COMPLETE').replace('High100Witness','PARENT_WITNESS')
lit=lit.replace('LiteralHigh100Conclusion','PARENT_COMPLETE').replace('LiteralHigh100Witness','PARENT_WITNESS').replace('LiteralFiveRows49Result','FiveRows49Result')
check('exact_new_transparent_literal_layer',norm(src)==norm(lit))
check('full_quantified_bridge_Iff_rfl','FullFiveRows49Conclusion t d L ↔ LiteralFiveRows49Conclusion t d L := Iff.rfl' in a)
outerargs=['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree','hUfour','hUfive','hUseven','hUeight','hUnine']
actualaudit=atoms(a.split('('+ids['endpoint']+'\n',1)[1],22)
actualaudit[-1]=actualaudit[-1].rstrip(')')
for i,(left,right) in enumerate(zip(actualaudit,outerargs)):check('original17_plus_five_literal_application.'+str(i+1),left==right)
check('both_required_axiom_queries',a.count('#print axioms ')==2 and '#print axioms full_quantified_five_rows49_exact_iff' in a and '#print axioms '+ids['endpoint'] in a)
check('no_sorry_admit_axiom_or_native_decide',not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',s+'\n'+a))
authority=js('CURRENT_SOURCE_AUTHORITY.json');union=js('EXACT_OBJECT_DEPENDENCY_UNION.json');claim=js('ACTUAL_SOURCE_CLAIM.json')['task']
check('current_supplier_checked_pair',authority['supplier']['checked']['commit']=='d836e22dede62b96bebd0f9772ce95de2d343a08' and authority['supplier']['readback']['commit']=='02e0d03e696b17b67ea7231964e112bdb2302dc4')
check('actual_supplier_three_stages_saved',[x['returncode'] for x in authority['supplier']['stages']]==[0,0,0] and all(not x['timed_out'] for x in authority['supplier']['stages']))
check('current_supplier_source_audit_bound',pin(sup)==authority['supplier']['source'] and pin(sup_a)==authority['supplier']['audit'])
check('parent_source_whole_bound',pin(p)==js('reference/HIGH100_SOURCE_PUBLICATION.json')['source']['source'])
check('parent_pending_literal_qualification',authority['parent']['original_literal_audit']=='TIMEOUT' and authority['parent']['full_native_acceptance']==False)
check('same_root468_fence4_lane',claim['taskId']=='p196-f86-original17-two-checked-exit-successors-attachment' and claim['agentNumber']==468 and claim['fence']==4 and claim['owner']=='bowen')
check('237_exact_dependency_identities',len(union['objects'])==237 and len({x['module'] for x in union['objects']})==237)
check('94_equal_overlap_rows',union['overlap_rows']==94 and union['conflicts']==[])
check('no_object_materialization_or_pool_claim',union['binary_materialization_performed']==False and union['global_pool_admission']==False)
scope=js('RESOURCE_AND_STATUS_BOUNDARY.json')
check('no_resource_or_native_grant',scope['source_only'] and scope['new_native_permission']==False and scope['new_resource_allowance']==False)
check('original_shared_costs_not_reset',scope['parent_consumed_at_intake']=='1105.710400911997596' and scope['parent_residual_at_intake']=='94.289599088002404' and scope['budget_reset']==False)
check('new_source_uncompiled',ids['status']=='SOURCE_ONLY_UNCOMPILED' and ids['native_executions']==0)
report={'schema':1,'status':'PASS_CURRENT_SOURCE_DATA_ONLY' if all(x['pass'] for x in records) else 'FAIL_CURRENT_SOURCE_DATA_ONLY','checks':len(records),'passed':sum(x['pass'] for x in records),'failed':sum(not x['pass'] for x in records),'records':records,'native_executions':0,'historical_suites_repeated':0,'source_compiled':False}
(ROOT/'AUTHOR_DATA_REPORT.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='records'}))
if report['failed']:
    print(json.dumps([x for x in records if not x['pass']],indent=2));raise SystemExit(1)
