"""Construct from saved inverse parents; compute only two new ordinary joins."""
from pathlib import Path
import hashlib,json

ROOT=Path(__file__).resolve().parent
def load(name):return json.loads((ROOT/(name+'.json')).read_text())
assert not (ROOT/'predecessor_witness.json').exists(),'Saved witness already constructed'
nodes=load('nodes');parents=load('parents');report=load('report');original=load('original_control_witness')
assert report['status']=='FULL_FIXED_WORD_PREDECESSOR_EXISTS'
candidate=report['centre_candidates'][0]
assert len(report['centre_candidates'])==1
path=[];sid=candidate['node']
while sid:
    edge=parents[sid];path.append(edge);sid=edge['from']
path.reverse()
half=[e['input'] for e in path]
low=[min(a,9) for a in half]
if half[0]-low[0]==0:low[0]-=1
high=[a-b for a,b in zip(half,low)]
digits=low+[candidate['source_center_digit']]+list(reversed(high))
assert len(digits)==33 and all(0<=a<=9 for a in digits) and digits[-1]>0
n=sum(a*10**i for i,a in enumerate(digits))
image=n+int(str(n)[::-1])
merge=image+int(str(image)[::-1])
image_digits=[int(a) for a in str(image)[::-1]]
image_columns=[a+b for a,b in zip(image_digits,reversed(image_digits))]
checks={
    'source_width33':len(str(n))==33,'image_width33':len(str(image))==33,
    'source_prefix':[2,17,1]==half[:3],
    'source_word_exact':[a+b for a,b in zip(digits,reversed(digits))]==half+[candidate['source_center']]+list(reversed(half)),
    'same_full_image_coefficient_word':image_columns==original['coefficient_rows'][0],
    'second_new_join_equals_original_saved_row1':merge==int(original['orbit'][1]),
    'source_mod11_zero':n%11==0,'source_mod9_two':n%9==2,
    'first_two_nonpalindromic':str(n)!=str(n)[::-1] and str(image)!=str(image)[::-1],
}
assert all(checks.values()),checks
witness={
    'status':'COMPLETE_EARLIER_ORDINARY_ROW_PENDING_LEAN','seed':str(n),'image':str(image),'merge_value':str(merge),
    'source_half':half,'source_center':candidate['source_center'],'source_digits_little_endian':digits,
    'source_coefficient_word':half+[candidate['source_center']]+list(reversed(half)),
    'image_coefficient_word':image_columns,'widths_first_two':[33,33],'incoming_carry':0,
    'saved_path':path,'centre_candidate':candidate,'checks':checks,
    'original_seed':original['seed'],'original_witness_sha256':report['input_control_sha256'],
    'saved_tail_start_index':1,'saved_downstream_values':original['orbit'][1:],
    'downstream_values_copied_without_reevaluation':True,'new_numeric_joins':2,
    'expected_first_palindrome_index_by_tail_merge':15,'m':14,'actual196_membership_claimed':False,
    'new_inverse_or_physical_queries':0,'native_processes':0,
    'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
(ROOT/'predecessor_witness.json').write_text(json.dumps(witness,indent=2)+'\n')
print(json.dumps({k:v for k,v in witness.items() if k in ['seed','image','merge_value','source_half','source_center','checks']},indent=2))
