from pathlib import Path
import re, json, hashlib

ROOT = Path(__file__).parent
MODULE = 'OneEightLow111OneFourReturnReduction'
SOURCE = (ROOT/'draft'/(MODULE+'.lean')).read_text()
AUDIT = (ROOT/'draft'/(MODULE+'Audit.lean')).read_text()
ASSEMBLY = json.loads((ROOT/'SOURCE_ASSEMBLY.json').read_text())
OLD = 'same_low111_one_q_four_finite_odd_return'
NEW = 'same_low111_one_q_four_same_witness_reduction'
records = []

def check(name, passed, detail=None):
    records.append({'check':name,'pass':bool(passed),'detail':detail})

def binding(text):
    b=text.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
      'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def header(text,name):
    a=text.index('theorem '+name+'\n')
    b=text.index(' := by',a)
    return text[a:b]

def binders(h):
    h=h.split(' :\n',1)[0]
    depth=0;start=None;out=[]
    for i,c in enumerate(h):
        if c=='(':
            if depth==0:start=i
            depth+=1
        elif c==')':
            depth-=1
            if depth==0 and start is not None:
                names=h[start+1:i].split(':',1)[0].strip()
                assert re.fullmatch(r'[A-Za-z0-9_ ]+',names),names
                out.extend(names.split())
    return out

def balanced(text):
    stack=[]
    for c in text:
        if c in '([{':stack.append(c)
        elif c in ')]}':
            if not stack or '([{'.index(stack.pop())!=')]}'.index(c):return False
    return not stack

parent=(ROOT/'reference/OneEightLow111OneFourOddReturn.lean').read_text()
parent_audit=(ROOT/'reference/OneEightLow111OneFourOddReturnAudit.lean').read_text()
old_prefix=header(parent,OLD).split(' :\n',1)[0]
current_prefix=header(SOURCE,NEW).split(' :\n',1)[0]
check('original26_source_telescope_byte_exact_after_only_name_inverse',
      current_prefix.replace(NEW,OLD,1)==old_prefix)
old_literal=header(parent_audit,'literal_'+OLD).split(' :\n',1)[0]
current_literal=header(AUDIT,'literal_'+NEW).split(' :\n',1)[0]
check('original26_literal_telescope_byte_exact_after_only_name_inverse',
      current_literal.replace(NEW,OLD,1)==old_literal)
check('full_literal_parent_retained_as_first_conjunct',
      header(AUDIT,'literal_'+NEW).split(' :\n',1)[1].startswith('    ('+ASSEMBLY['complete_literal_parent']+') ∧'))
check('one_parent_supplier_application',SOURCE.count('have previous := '+OLD+'\n')==1)
check('one_selected_parent_witness',SOURCE.count(':= previous qFour')==1)
check('existing_witness_tuple_extended',
      '⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,refined⟩' in SOURCE)
check('no_new_original_boundary_premise',binders(header(SOURCE,NEW))==binders(header(parent,OLD)))
check('Q4_remains_a_returned_implication',
      '(nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →' in header(SOURCE,NEW))
for row in ASSEMBLY['copied_private_declarations']:
    body=row['body']
    original=(ROOT/row['from']).read_text()
    check('exact_private_copy_'+row['name'],body in original and SOURCE.count(body)==1,
          {'binding':binding(body),'separator_only_normalization':True,'new_mathematical_result':False})
expected=[NEW,'same_q4_delayed_five_future_frame','same_q4_five_existing_return_step']
interfaces=[]
for name,arity in zip(expected,[26,10,26]):
    sh=header(SOURCE,name); ah=header(AUDIT,'literal_'+name)
    args=binders(sh); literal_args=binders(ah)
    check('complete_public_arity_'+name,len(args)==arity and literal_args==args,{'arity':arity})
    check('one_source_axiom_query_'+name,SOURCE.count('#print axioms '+name+'\n')==1)
    check('one_literal_axiom_query_'+name,AUDIT.count('#print axioms literal_'+name+'\n')==1)
    check('complete_literal_application_'+name,
          ('exact '+name+' '+' '.join(args)) in AUDIT)
    interfaces.append({'name':name,'arity':arity,'arguments':args,'source_header':sh,'literal_header':ah})
check('source_delimiters_balanced',balanced(SOURCE))
check('literal_delimiters_balanced',balanced(AUDIT))
check('no_unproved_or_native_escape_token',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',SOURCE+'\n'+AUDIT))
check('literal_has_no_unexpanded_project_predicate',not re.search(
    r'\b(?:Q4ReturnProfiles|Q4RefinedFirstReturn|UpperHighTRQFirstReturn|UpperHighTRQFrame|UpperFourLowZeroArrival|UpperLow100NextRows|LowerFourNinePorts|LowerFourNineRow|Matched|UpperMismatch|LowerMismatch|Frame)\b',AUDIT))
check('arrival_literal_capture_safe_alpha_inverse',
    re.sub(r'\bnextBase\b','base',ASSEMBLY['existing_arrival_literal_after_alpha'])==ASSEMBLY['existing_arrival_literal_before'])
check('arrival_literal_exact_index_substitution',
    re.sub(r'\bk\b','(finish+1)',ASSEMBLY['existing_arrival_literal_after_alpha'])==ASSEMBLY['existing_arrival_literal_at_next'])
check('retained_Q4_source_pin',binding(parent)['sha256']=='784e584d26e838fb3cd291a37e11c5e3a9efc2d5d2403c98bc90b6e38bd36992')
check('retained_canonical_filter_source_pin',binding((ROOT/'reference/OneEightLow111UpperCanonicalFilter.lean').read_text())['sha256']=='8d17a805c745277723f094fe5953ef3a46a804f433ed11cd9436f090114fe28b')
check('retained_checked_future_cut_source_pin',binding((ROOT/'reference/NormalSixteenSixRowsFutureCut.lean').read_text())['sha256']=='07a5788c2db2c4b070f7a0369cb4f1bf035e0dfa2926a36766383d470bf0e5c8')
report={'status':'PASS_SOURCE_DATA_ONLY' if all(x['pass'] for x in records) else 'FAIL_SOURCE_DATA_ONLY',
 'checks':len(records),'failures':sum(not x['pass'] for x in records),'records':records,
 'source':binding(SOURCE),'audit':binding(AUDIT),'lean_runs':0,'historical_suites_repeated':0,
 'finite_enumerations':0,'proof_validity_established':False}
(ROOT/'CURRENT_SOURCE_DATA_REPORT.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
(ROOT/'PUBLIC_INTERFACES.json').write_text(json.dumps({'status':'SOURCE_ONLY_UNCOMPILED','interfaces':interfaces},indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:report[k] for k in ['status','checks','failures','source','audit']}))
if report['failures']:
    print(json.dumps([r for r in records if not r['pass']],ensure_ascii=False))
