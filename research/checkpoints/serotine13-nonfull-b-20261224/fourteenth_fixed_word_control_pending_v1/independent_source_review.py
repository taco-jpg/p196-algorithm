from pathlib import Path
import ast,datetime,hashlib,json,re
R=Path('/workspace/scratch/4b38b451f007');D=R/'p196_fourteenth_fixed_word_inverse'
sha=lambda b:hashlib.sha256(b).hexdigest()
def rec(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':sha(b)}
rows=[]
for name,ss,aa,n in [('BFourteenthFixedWordQuerySpec','7c11f90e2fea9c8fdb77b38c3ac3539319fb986ed8a5871132fbee84c7b2ede5','5d543d2ec4f9659845ad1fc3621902edff11561d50c70f3c21ac180ff650ffde',4),('BFourteenthFixedWordControl','023ad45f39de5a7d76ed786d166815fc26b1a1f33eac6605d0557e0ab1182ebe','1557425b5dfdcd3b2b6f367ba77d216ba4afe775d61ccd784ac159635238874b',7)]:
 p=D/(name+'.lean.txt');a=D/(name+'.ImportedAudit.lean.txt');s=p.read_text();t=a.read_text();assert sha(p.read_bytes())==ss and sha(a.read_bytes())==aa
 hs=re.findall(r'^theorem\s+(\w+)([\s\S]*?)\s*:= by',s,re.M);es=re.findall(r'^example([\s\S]*?)\s*:=',t,re.M)
 assert len(hs)==len(es)==n
 for (nm,h),e in zip(hs,es):assert re.sub(r'\s+','',h)==re.sub(r'\s+','',e),(name,nm)
 assert re.findall(r'^#print axioms (\S+)',t,re.M)==['P196Research13.'+name+'.'+x[0] for x in hs]
 assert not re.search(r'\b(sorry|admit|axiom)\b',s)
 rows.append({'module':'P196Research13.'+name,'source':rec(p),'audit':rec(a),'public_types_matched':n,'endpoints':[x[0] for x in hs]})
q=(D/'BFourteenthFixedWordQuerySpec.lean.txt').read_text();c=(D/'BFourteenthFixedWordControl.lean.txt').read_text()
def lit(text,name):return ast.literal_eval(re.search(r'def '+name+r' : List Nat := (\[[^\n]*\])',text).group(1))
w=json.loads((D/'predecessor_witness.json').read_text());ow=json.loads((R/'p196_thirteenth_center_continuation2/result/witness.json').read_text())
assert lit(q,'targetHalf')==ow['source_half'] and lit(c,'sourceHalf')==w['source_half']
assert w['image_coefficient_word']==ow['coefficient_rows'][0] and w['saved_downstream_values']==ow['orbit'][1:]
assert w['merge_value']==ow['orbit'][1]
assert re.search(r'def seed : Nat := (\d+)',c).group(1)==w['seed'] and re.search(r'def intermediate : Nat := (\d+)',c).group(1)==w['image']
control=R/'p196_thirteenth_center_control/BThirteenthCenterControl.lean.txt';assert sha(control.read_bytes())=='b46b6db82b74634e31b53756b15ee72d5085407e8a8102cb26000e94762d1365'
old=R/'nonfull_b_thirteenth_canonical_run51687877016/evidence/frozen_packet/sources/P196Research13/BThirteenthFixedWordObstruction.lean.txt';assert sha(old.read_bytes())=='b6c70007493bd0da86966c40c71171a99ca2238f1257f26ea37419cf910803a9'
report=json.loads((D/'report.json').read_text());assert (report['states'],report['edges'],report['centre_checks'])==(20,19,20)
assert report['target_half']==ow['source_half'] and report['target_center']==14
assert len(report['centre_candidates'])==1 and report['centre_candidates'][0]['source_center']==16
review={'schema':'p196-r13-fourteenth-fixed-word-independent-source-review-v1','reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'/root/frontier_audit','status':'SOURCE_API_AND_FULL_TYPE_REVIEW_PASSED_NATIVE_PENDING','modules':rows,
'accepted_single_port_source':rec(old),'pending_control_dependency':rec(control),'saved_predecessor_record':rec(D/'predecessor_witness.json'),'original_query_report':rec(D/'report.json'),
'checked_arguments':[
'The original accepted inverseStep/inverse_step_complete retain the SAME q at width33 and all sixteen output coefficients.',
'The original odd nongrowth tail retains source centre parity and the high/low state. finishLayer completeness follows the accepted b6c7 call pattern; only the fixed word and centre differ.',
'The final state literals match the saved inverse. The closed Fin19 and exact-layer propositions require new Lean verification; this review does not accept their finite computations.',
'The source and image are canonical at width33; the complete normalization join uses canonical uniqueness at every original reflected position.',
'The intermediate number is NOT equated to the thirteen-control seed. Equality of complete33 coefficient words and step_eq_word_value yield equality of their NEXT numbers.',
'The merged-tail indices new(k+2)=old(k+1) transport firstpal14 to firstpal15 after separately checking only the two new initial numbers.',
'The dependency APIs match frozen b46b control. All11 full imported examples match the original theorem types.'],
'data_only_checks':{'half_and_full_image_literals_match_saved_records':True,'saved_downstream_values_copied_exactly':True},
'new_inverse_queries':0,'numeric_orbit_evaluations':0,'physical_transition_generations':0,'native_processes':0,'source_mutations':0,'refs_changed':0,'actual196_membership_claimed':False}
p=D/'independent_source_review.json';p.write_text(json.dumps(review,indent=2)+'\n');print(json.dumps(rec(p),indent=2))
