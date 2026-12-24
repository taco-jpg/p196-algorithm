from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,re
R=Path('/workspace/scratch/4b38b451f007');D=R/'p196_fourteenth_complementary_rejection';sha=lambda b:hashlib.sha256(b).hexdigest();norm=lambda s:' '.join(s.split())
def rec(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':sha(b)}
def header(s,n):
 h=re.search(r'^theorem '+re.escape(n)+r'\b',s,re.M);assert h,n
 return s[h.end():].split(':= by',1)[0]
sp=D/'BDeltaOneFourteenthGrowthRefined.lean.txt';ap=D/'BDeltaOneFourteenthGrowthRefined.ImportedAudit.lean.txt';s=sp.read_text();a=ap.read_text()
assert rec(sp)['sha256']=='4c7284e060070f870ed8c0d445a7ebc977685b4caf754545566903b8f6e1665c'
assert rec(ap)['sha256']=='feabd125ca4f993eaefca04e225e0d795b9b53123162acd35400702774990e67'
names=['actual_fourteenth_growth_prefix_retained','actual_delta_one_fourteenth_refined_history'];ex=[x.split(':=',1)[0] for x in re.split(r'^example\b',a,flags=re.M)[1:]];assert len(ex)==2
for n,t in zip(names,ex):assert norm(header(s,n))==norm(t),n
assert re.findall(r'^#print axioms (\S+)$',a,re.M)==['P196Research13.BDeltaOneFourteenthGrowthRefined.'+n for n in names]
assert not re.search(r'\b(sorry|admit)\b|^\s*(axiom|unsafe)\b',s,re.M)
oldp=R/'p196_fourteenth_original_history/BDeltaOneFourteenthHistory.lean.txt';old=oldp.read_text();assert rec(oldp)['sha256']=='c48c934f26d31bb3611a2f17ba0b2e04c1c0b64b250a9e927dfc7a7a954e5e56'
h=header(old,'actual_delta_one_fourteenth_history')
assert h.count('BDeltaOneFourteenthGrowthProfiles.growthSources')==1
h=h.replace('BDeltaOneFourteenthGrowthProfiles.growthSources','retainedGrowthPrefixes')
for n in ['retainedThirteenthPrefixes','refinedSourceImagePairs']:
 h=re.sub(r'(?<!\.)\b'+n+r'\b','BDeltaOneFourteenthHistory.'+n,h)
assert norm(h)==norm(header(s,names[1]))
widthtext=s.split('  let widths : Nat → Nat',1)[1].split('  let rows',1)[0]
widths=[int(b) for i,b in re.findall(r'\| (\d+) => 2 \* m \+ (\d+)',widthtext)]
assert widths==[4,5,6,6,6,6,7,7,7,7,8,9,9,9,9]
rowtext=s.split('  let rows : Nat → Nat → Nat',1)[1].split('  have hwide',1)[0]
rowdata=[(int(i),x,int(w)) for i,x,w in re.findall(r'\| (\d+) => columnSum (\S+) \(2 \* m \+ (\d+)\)',rowtext)]
expected=['e14','e13','e12','e11','e10','e9','e8','h.seventh','h.sixth','h.fifth','e4','e3','e2','e1','d']
assert [i for i,_,_ in rowdata]==list(range(15)) and [x for _,x,_ in rowdata]==expected and [w for _,_,w in rowdata]==widths
clock=[1,1,0,0,0,1,0,0,0,1,1,0,0,0];assert [widths[i+1]-widths[i] for i in range(14)]==clock
jointext=s.split('  have hnext :',1)[1].split('  have hsource',1)[0]
joins=re.findall(r'using ([A-Za-z0-9_.]+)',jointext)
assert joins==['hcols14','hcols13','hcols12','hcols11','hcols10','hcols9','hcols8','h.seventh_to_sixth','h.sixth_to_fifth','hcols5','hcols4','hcols3','hcols2','hcols1']
ret=ast.literal_eval(s.split('def retainedGrowthPrefixes : List (List Nat) :=',1)[1].split('\n\n',1)[0].strip())
profile=R/'p196_fourteenth_growth_queries/BDeltaOneFourteenthGrowthProfiles.lean.txt';ps=profile.read_text();allold=ast.literal_eval(ps.split('def growthSources : List (List Nat) :=',1)[1].split('\n\n',1)[0].strip())
rejected=[[9,15,1],[9,15,10],[9,15,3],[9,15,12]];assert ret==[w for w in allold if w not in rejected] and len(ret)==7
review={'schema':'p196-r13-independent-actual-fourteenth-growth-refinement-review-v1','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),'reviewer':'/root/frontier_audit','status':'SOURCE_API_TYPE_REVIEW_PASSED_NATIVE_PENDING','source':rec(sp),'full_type_audit':rec(ap),'public_endpoints':names,'original_full_history_source':rec(oldp),'finite_generic_source_review':rec(D/'independent_source_review.json'),'retained_prefixes':ret,'original_rows_in_order':expected,'width_offsets':widths,'original_clock':clock,'full_successor_join_order':joins,
 'checks':['Both complete imported examples match the full public types.','The second public statement differs from the frozen joined history only by the one eleven-to-seven growth-prefix field; namespace qualification changes no object. All ordered pairs, three full joins and time bounds remain.','The first public statement accepts an arbitrary supplied canonical actual e14 at width2m+4. Canonical uniqueness equates its width and all bounded column coefficients with the history-supplied f14.','Both nongrowth e14 alternatives contradict the supplied width. The remaining SAME e12/e13/f14 rows carry0/1/1 at widths2m+6,2m+5,2m+4.','All fifteen original rows are recovered at times t-14 through t. Separate predecessor calls are tied by canonical_successor_columns wherever their actual digits may differ.','The original Seventh/Sixth/Fifth history fields and all14 original carry/width/complete-join bindings match the generic clock.','The B prefix provides target first four11,11,0,0 using m>=4, without a centre/modular or additional time premise.','The original generic exclusion removes exactly the four new rejected prefixes. The retained seven are the original ordered11 list minus those four.','The fifth .2 then .1 projection in the second old-history branch selects exactly its J=2m+5 field.','Every canonical_admissible reference is explicitly qualified; reflected indices remain within the SAME canonical width.'],
 'scope':'Actual original196 refinement, conditional on the pending original14 history and new finite/generic exclusion. All three new modules require native gates; no acceptance is inferred from source review.',
 'native_processes':0,'source_mutations':0,'physical_or_inverse_queries':0,'new_acceptance_claim':False}
p=D/'independent_actual_source_review.json';p.write_text(json.dumps(review,indent=2)+'\n');print(json.dumps({'status':review['status'],'review':rec(p)},indent=2))
