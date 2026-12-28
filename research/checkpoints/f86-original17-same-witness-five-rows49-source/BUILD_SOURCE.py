from pathlib import Path
import hashlib, json, re

BASE = Path(__file__).resolve().parent
PACKET = BASE / 'packet'
PARENT = Path('/workspace/scratch/uniform-original17-same-witness-high100-source-0001/packet')
FACTOR = Path('/workspace/scratch/uniform-high100-literal-factoring-proposal-0001/packet')
SUPPLIER = Path('/workspace/scratch/audit-five-rows49-mod-normalization-retry-native-0001/checked_packet')
OLD_SHORT = 'OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessHigh100Support'
NEW_SHORT = 'OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessFiveRows49Support'
OLD_NS = 'P196.Actual196NongrowthAdjacency.' + OLD_SHORT
NEW_NS = 'P196.Actual196NongrowthAdjacency.' + NEW_SHORT
OLD_END = 'actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_same_witness_high100_support'
NEW_END = 'actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_same_witness_five_rows49_support'
OLD_SUP = 'P196.Research.SeventeenOneU26OneReturn40SixHigh100Exclusion.same_u26_one_return40_six_high100_excluded'
NEW_SUP = 'P196.Research.SeventeenOneU26OneReturn40FiveRows49.same_u26_one_return40_five_rows49'

def pin(s):
    b = s.encode() if isinstance(s, str) else s
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
        'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}

def write(name,body):
    p=PACKET/name;p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists() and p.read_text()!=body:raise ValueError('Refuse to overwrite different frozen text: '+name)
    p.write_text(body)

def writej(name,value):write(name,json.dumps(value,indent=2,ensure_ascii=False)+'\n')

def decl(s,name):
    m=re.search(r'(?m)^(?:private )?(?:theorem|abbrev) '+re.escape(name)+r'\b',s)
    assert m,name
    n=re.search(r'(?m)^(?:(?:private )?(?:theorem|abbrev) |#print |end )',s[m.end():])
    return s[m.start():m.end()+n.start() if n else len(s)]

def body(s,name):return decl(s,name).split(':=',1)[1].strip()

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

parent=(PARENT/('source/P196/Actual196NongrowthAdjacency/'+OLD_SHORT+'.lean')).read_text()
parent_audit=(FACTOR/'FullTypeAuditFactored.lean').read_text()
original_parent_audit=(PARENT/'audit/FullTypeAudit.lean').read_text()
supplier=(SUPPLIER/'source/SeventeenOneU26OneReturn40FiveRows49.lean').read_text()
supplier_audit=(SUPPLIER/'source/SeventeenOneU26OneReturn40FiveRows49Audit.lean').read_text()
supplier_types=json.loads((SUPPLIER/'source_candidate/PUBLIC_TYPES.json').read_text())
supplier_type=next(x for x in supplier_types['public_endpoints'] if x['name']=='same_u26_one_return40_five_rows49')
assert supplier_type['argument_count']==50
supplier_header=supplier_type['complete_source_header']
assert supplier_header in supplier
separator='(hU27nine : U 27 = 9) :\n'
full_result=supplier_header.split(separator,1)[1].strip()
parts=split_top(full_result,'→')
assert len(parts)==13,len(parts)
guards=parts[:12]
pair=split_top(parts[12],'∧')
assert len(pair)==2,len(pair)
prior_supplier_result=pair[0]
new_tail=pair[1]
old_high100=body(parent,'High100Result')
old_parts=split_top(old_high100,'→')
assert len(old_parts)==13
assert [re.sub(r'\s+','',x) for x in old_parts[:12]]==[re.sub(r'\s+','',x) for x in guards]
assert re.sub(r'\s+','',strip_outer(old_parts[12]))==re.sub(r'\s+','',strip_outer(prior_supplier_result))
five_result=' →\n    '.join(guards)+' →\n    '+new_tail
assert not re.search(r'\b(?:A|V|W)\b',five_result)

old_port=decl(parent,'same_original_witness_high100_port')
frame=old_port;operations=[]
def change(before,after):
    global frame
    assert frame.count(before)==1,(before[:100],frame.count(before))
    frame=frame.replace(before,after,1);operations.append({'before':before,'after':after})
change('private theorem same_original_witness_high100_port','private theorem same_original_witness_five_rows49_port')
change(': High100GuardedPort d a p L V W := by',': FiveRows49GuardedPort d p L W := by')
change('  intro hQ23one hQ24nine hQ25nine hU26one hU27nine\n',
    '  intro hQ23one hQ24nine hQ25nine hU26one hU27nine\n'
    '  intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40\n')
start=frame.index('  exact '+OLD_SUP+'\n')
old_application=frame[start:].rstrip()
arguments=old_application.split('\n',1)[1].strip()
new_application='  exact ('+NEW_SUP+'\n    '+arguments+'\n    h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40).2'
change(old_application,new_application)
inverse=frame
for op in reversed(operations):
    assert inverse.count(op['after'])==1
    inverse=inverse.replace(op['after'],op['before'],1)
assert inverse==old_port

guarded_port='''Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
  Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →
  columnSum d L 27 = 9 →
  FiveRows49Result (columnSum p W) (columnSum d L) L'''
old_guarded=body(parent,'GuardedHigh100WitnessConclusion')
assert old_guarded.count('High100Witness t d a p L V W')==1
new_guarded=old_guarded.replace('High100Witness t d a p L V W','FiveRows49Witness t d a p L V W')
old_public=decl(parent,OLD_END)
old_header=old_public.split(' := by',1)[0]
new_header=old_header.replace(OLD_END,NEW_END,1).replace('FullHigh100Conclusion t d L','FullFiveRows49Conclusion t d L')
prefix=parent[parent.index('open P196.Actual196NongrowthAdjacency\n'):parent.index('abbrev High100Result')]
source=('import '+OLD_NS+'\nimport SeventeenOneU26OneReturn40FiveRows49\n\n'
    '/-! Source-only attachment of the checked FiveRows49 restriction to the same original17 witnesses.\n'
    'The complete High100 conclusion is retained. No additional caller premise or native execution. -/\n\n'
    'namespace '+NEW_NS+'\n'+prefix+'open '+OLD_NS+'\n\n')
source+='abbrev FiveRows49Result (P U : Nat → Nat) (L : Nat) : Prop :=\n'+five_result+'\n\n'
source+='abbrev FiveRows49GuardedPort (d p : Nat → Nat) (L W : Nat) : Prop :=\n  '+guarded_port+'\n\n'
source+='abbrev FiveRows49Witness (t : Nat) (d a p : Nat → Nat) (L V W : Nat) : Prop :=\n  High100Witness t d a p L V W ∧ FiveRows49GuardedPort d p L W\n\n'
source+='abbrev GuardedFiveRows49WitnessConclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n'+new_guarded+'\n\n'
source+='abbrev FullFiveRows49Conclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  FullHigh100Conclusion t d L ∧ GuardedFiveRows49WitnessConclusion t d L\n\n'
copies=[decl(parent,n) for n in ['row_bit','seven_index','actual_growing_data']]
source+=''.join(copies)+frame
source+=new_header+''' := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrevious : FullHigh100Conclusion t d L :=
    '''+OLD_NS+'.'+OLD_END+'''
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hPrevious, ?_⟩
  intro hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve hQ21ten hQ22seventeen
  obtain ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hExisting⟩ :=
    hPrevious.2 hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve hQ21ten hQ22seventeen
  have hParent : ParentWitness t d a p L V W := hExisting.1.1.1
  have hForward : Forward26Witness t d a p L V W := hParent.1.1.1.1
  refine ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hExisting, ?_⟩
  exact same_original_witness_five_rows49_port
    t d a p L V W hcan hcU hcT hcR hg h0 h1 h2 hpal hQ20twelve hQ21ten hQ22seventeen hForward

#print axioms '''+NEW_END+'\nend '+NEW_NS+'\n'

audit_prefix=parent_audit[:parent_audit.index('theorem full_quantified_high100_exact_iff')]
audit_prefix=audit_prefix.replace('import '+OLD_NS,'import '+NEW_NS,1)
audit_prefix=audit_prefix.replace('namespace P196.Research.Original17SameWitnessHigh100LiteralAudit',
    'open '+NEW_NS+'\n\nnamespace P196.Research.Original17SameWitnessFiveRows49LiteralAudit',1)
literal_port=guarded_port.replace('FiveRows49Result','LiteralFiveRows49Result')
literal_guarded=new_guarded.replace('FiveRows49Witness','LiteralFiveRows49Witness')
audit=audit_prefix
audit+='private abbrev LiteralFiveRows49Result (P U : Nat → Nat) (L : Nat) : Prop :=\n'+five_result+'\n\n'
audit+='private abbrev LiteralFiveRows49Witness (t : Nat) (d a p : Nat → Nat) (L V W : Nat) : Prop :=\n  LiteralHigh100Witness t d a p L V W ∧\n  ('+literal_port+')\n\n'
audit+='private abbrev LiteralFiveRows49Conclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  LiteralHigh100Conclusion t d L ∧\n  '+literal_guarded+'\n\n'
audit+='''theorem full_quantified_five_rows49_exact_iff
    (t : Nat) (d : Nat → Nat) (L : Nat)
    : FullFiveRows49Conclusion t d L ↔ LiteralFiveRows49Conclusion t d L := Iff.rfl

'''
audit_header=new_header.replace('theorem '+NEW_END,'example',1).replace('FullFiveRows49Conclusion t d L','LiteralFiveRows49Conclusion t d L')
audit+=audit_header+''' := by
  intro hUfour hUfive hUseven hUeight hUnine
  exact (full_quantified_five_rows49_exact_iff t d L).mp
    ('''+NEW_NS+'.'+NEW_END+'''
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine)

#print axioms full_quantified_five_rows49_exact_iff
#print axioms '''+NEW_NS+'.'+NEW_END+'\nend P196.Research.Original17SameWitnessFiveRows49LiteralAudit\n'

write('source/P196/Actual196NongrowthAdjacency/'+NEW_SHORT+'.lean',source)
write('audit/FullTypeAudit.lean',audit)
writej('SOURCE_AND_AUDIT_IDENTITIES.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','module':NEW_NS,'endpoint':NEW_NS+'.'+NEW_END,'source':pin(source),'audit':pin(audit),'original_binders':17,'original_premises':14,'outer_implications':5,'new_caller_premises':[],'entire_parent_result_retained':True,'same_actual_witnesses':True,'native_executions':0,'new_resource_allowance':False})
writej('FRAME_ADAPTATION.json',{'schema':1,'baseline_parent':pin(parent),'baseline_declaration':pin(old_port),'current_declaration':pin(frame),'operations':operations,'whole_inverse_exact':True,'actual_supplier_arguments':50,'additional_returned_guards_applied':12,'projection_of_supplier_result':'.2','all_fifty_argument_texts_unchanged':True})
writej('SUPPLIER_RESULT_SPLIT.json',{'schema':1,'supplier_endpoint':NEW_SUP,'complete_supplier_result':full_result,'twelve_returned_guards':guards,'retained_supplier_first_conjunct':prior_supplier_result,'new_second_conjunct':new_tail,'new_returned_result':five_result,'parent_High100Result':old_high100,'prior_first_conjunct_token_equal':True,'only_new_restriction_exposed':True,'entire_parent_retained_separately_in_same_witness':True})
writej('PUBLIC_TYPES.json',{'schema':1,'public_source_header':new_header,'public_literal_header':audit_header,'complete_supplier_source_header':supplier_header,'complete_supplier_literal_header':supplier_type['complete_literal_audit_header'],'supplier_actual_parameters':supplier_type['arguments'],'actual_parameter_count':50,'returned_guard_count':12,'outer_telescope_unchanged':old_header.split(' :\n')[0].replace(OLD_END,NEW_END)==new_header.split(' :\n')[0]})
writej('EXACT_PRIVATE_COPIES.json',{'schema':1,'parent':pin(parent),'copies':[{'name':n,**pin(x)} for n,x in zip(['row_bit','seven_index','actual_growing_data'],copies)],'body_changes':0})
writej('LITERAL_PARENT_REUSE.json',{'schema':1,'parent_factored_audit':pin(parent_audit),'parent_original_audit':pin(original_parent_audit),'retained_private_declarations':[{'name':n,**pin(decl(parent_audit,n))} for n in re.findall(r'(?m)^private abbrev ([A-Za-z0-9_]+)',parent_audit)],'source_of_exact_factoring':'5d6f67619c485bb8d7b81d54f7937c8b09c8f3d3','factoring_readback':'08fa2142e67b5cdbe3b346aa6ef40aa8f10c485b','full_bridge':'Iff.rfl','new_opaque_axioms':0,'whole_parent_retained':True,'native_executions':0})
for name,body0 in [('PARENT_SOURCE.lean.txt',parent),('PARENT_LITERAL_AUDIT.lean.txt',parent_audit),('PARENT_ORIGINAL_LITERAL_AUDIT.lean.txt',original_parent_audit),('FIVE_ROWS49_SUPPLIER_SOURCE.lean.txt',supplier),('FIVE_ROWS49_SUPPLIER_LITERAL_AUDIT.lean.txt',supplier_audit)]:write('reference/'+name,body0)
write('reference/FIVE_ROWS49_SUPPLIER_PUBLIC_TYPES.json',(SUPPLIER/'source_candidate/PUBLIC_TYPES.json').read_text())
write('reference/PARENT_CORE_SOURCE.lean.txt',(PARENT/'reference/PARENT_CORE_SOURCE.lean.txt').read_text())
write('BUILD_SOURCE.py',Path(__file__).read_text())
print(json.dumps({'source':pin(source),'audit':pin(audit),'packet':str(PACKET),'new_tail_bytes':len(new_tail.encode()),'source_adaptation_operations':len(operations),'native_executions':0},indent=2))
