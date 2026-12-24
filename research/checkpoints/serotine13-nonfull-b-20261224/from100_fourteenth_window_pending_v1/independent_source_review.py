from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,re
R=Path('/workspace/scratch/4b38b451f007');D=R/'p196_from100_fourteenth_window'
sha=lambda b:hashlib.sha256(b).hexdigest()
norm=lambda s:' '.join(s.split())
def rec(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':sha(b)}
def header(s,name):
 h=re.search(r'^theorem '+re.escape(name)+r'\b',s,re.M);assert h,name
 return s[h.end():].split(':= by',1)[0].strip()
def binders(s):
 out=[];s=s.lstrip()
 while s.startswith('('):
  depth=0;end=None
  for i,c in enumerate(s):
   if c=='(':depth+=1
   elif c==')':
    depth-=1
    if depth==0:end=i;break
  assert end is not None
  out.append(s[1:end]);s=s[end+1:].lstrip()
 return out,s

def top_arrows(s):
 out=[];start=0;depth=0
 for i,c in enumerate(s):
  if c in '([{':depth+=1
  elif c in ')]}':depth-=1
  elif c=='→' and depth==0:out.append(s[start:i]);start=i+1
 assert depth==0
 return out+[s[start:]]

sp=D/'BOriginalFrom100FourteenthWindow.lean.txt';ap=D/'BOriginalFrom100FourteenthWindow.ImportedAudit.lean.txt'
assert rec(sp)['sha256']=='9f0b0c28178aaefd898a505501b1367dbd3153330c57c1e25cbacb78cd0a8215'
assert rec(ap)['sha256']=='2e90dbd2e226677c0e77e4b3f7a3dfa24459d47ebc05ad283f5fe4ca1a285af6'
s,a=sp.read_text(),ap.read_text();name='actual_original_sharp_from100_fourteenth_window'
b,tail=binders(header(s,name));assert len(b)==7 and tail.startswith(':')
assert not re.search(r'\b(sorry|admit)\b|^\s*(axiom|unsafe)\b',s,re.M)
aud=a.split('example :',1)[1].split(':=',1)[0].strip();assert aud.startswith('∀')
ab,at=binders(aud[1:]);assert len(ab)==2 and at.startswith(',')
assert [norm(x) for x in b[:2]]==[norm(x) for x in ab]
proof_types=[x.split(':',1)[1] for x in b[2:]]
assert [norm(x) for x in proof_types+[tail[1:]]]==[norm(x) for x in top_arrows(at[1:])]
assert re.findall(r'^#print axioms (\S+)$',a,re.M)==['P196Research13.BOriginalFrom100FourteenthWindow.'+name]
prior=R/'p196_original_sharp_fourteenth/BOriginalFourteenthHistory.lean.txt'
pb,_=binders(header(prior.read_text(),'actual_original_sharp_fourteenth_history'))
assert [norm(x) for x in b]==[norm(x) for x in pb]
binding=json.loads((D/'source_binding.json').read_text())
deps=[(R/'p196_later_start_potentials/BOriginalFrom100WidthBounds.lean.txt','BOriginalFrom100WidthBounds'),
 (R/'p196_original_time113/BOriginalTime113.lean.txt','BOriginalTime113'),
 (R/'p196_fourteenth_original_history/BDeltaOneFourteenthHistory.lean.txt','BDeltaOneFourteenthHistory')]
for p,n in deps:assert rec(p)['sha256']==binding['pending_dependencies'][n]
profile=R/'p196_fourteenth_growth_queries/BDeltaOneFourteenthGrowthProfiles.lean.txt'
refined=R/'p196_fourteenth_zero_prefix/BDeltaOneFourteenthRefined.lean.txt'
assert rec(profile)['sha256']=='495d2629268b8a935bee2ebeef1b4eb7c20e65133886014fdcda32480dd6c35d'
assert rec(refined)['sha256']=='5e5b0006ce44685dc67828a212d4d82ebeb1c98a07dc701ec352fb48ebb8f7c4'
heads=[]
for p,n,want,count in [(profile,'nongrowthSources',5,17),(profile,'growthSources',9,11),(refined,'retainedFourteenthPrefixes',2,2)]:
 body=p.read_text().split('def '+n+' : List (List Nat) :=',1)[1].split('\n\n',1)[0].strip()
 vals=ast.literal_eval(body);assert len(vals)==count and all(len(x)==3 and x[0]==want for x in vals)
 heads.append({'definition':n,'literal_prefixes':len(vals),'common_head':want,'source':rec(p)})
review={
 'schema':'p196-r13-independent-original110-from100-fourteenth-review-v1',
 'reviewed_at_utc':datetime.now(timezone.utc).isoformat(),'reviewer':'/root/frontier_audit',
 'status':'SOURCE_API_TYPE_REVIEW_PASSED_NATIVE_PENDING','source':rec(sp),'full_type_audit':rec(ap),
 'endpoint':'P196Research13.BOriginalFrom100FourteenthWindow.'+name,
 'public_endpoint_count':1,'full_type_examples':1,
 'original_hypotheses_unchanged_from':rec(prior),
 'pending_direct_source_dependencies':[{'module':'P196Research13.'+n,**rec(p)} for p,n in deps],
 'same_history_tuple_review':{
  'existentials':['e11','e12','e13','e14','K','J'],
  'following_fields':['he11','hc11','hp11','he12','he13','he14','hcases','hcols12','hcols13','hcols14'],
  'first_case_seven_conjuncts':'h14 is the sixth conjunct and retains the SAME e14 and J; its two branches have five conjuncts each.',
  'second_case_eleven_conjuncts':'hJ is sixth and hp14 is eighth, for the SAME supplied e14 and J.',
  'no_independently_chosen_row_or_prefix':True,
  'three_complete_joins_preserved_by_consumed_history':True},
 'literal_head_tables':heads,
 'branch_arithmetic':[
  {'head':5,'width':'2*m+5','lowerPotential':2,'outerPotential':0,'lower':'4*m+29 <= t','upper':'t+55 <= 8*m'},
  {'head':9,'width':'2*m+4','lowerPotential':1,'outerPotential':2,'lower':'4*m+29 <= t','upper':'t+58 <= 8*m'},
  {'head':2,'width':'2*m+5','lowerPotential':3,'outerPotential':0,'lower':'4*m+29 <= t','upper':'t+56 <= 8*m'}],
 'time_arithmetic':{
  'actual_time113_dependency':'21ec source supplies119 <= t and original phase5 with exactly the original110 hypotheses.',
  'same_e14_anchor_time':'119 <= t implies100 <= t-14, so the accepted time100 anchor applies without an added premise.',
  'derive_old_history_m4':'Original numeric196_width_bounds and canonical uniqueness derive4 <= m from110 <= t.',
  'derive_m22':'119 <= t and t+55 <=8*m imply174 <=8*m, hence22 <=m in Nat.',
  'weakest_common_upper':'Head5 branch; head9/head2 bounds imply it linearly.'},
 'complete_audit_type_matches_after_explicit_currying':True,
 'standard_api_review':'Reuses accepted prefix_value, List.all_eq_true, canonical_unique and numeric196_width_bounds with their original types.',
 'source_mutations':0,'native_processes':0,'new_orbit_evaluations':0,
 'inverse_queries':0,'physical_graph_queries':0,'existing_gate_scope_modified':False,
 'new_acceptance_claim':False,'p196_resolved':False
}
p=D/'independent_source_review.json';p.write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'status':review['status'],'review':rec(p),'source':rec(sp),'audit':rec(ap)},indent=2))
