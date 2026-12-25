from pathlib import Path
import json,hashlib,re
R=Path('/workspace/scratch/ab208c869d0b/research_cache');P=R/'incoming_tenth'
S=(P/'ElevenSixFourteenIncomingTenth.lean.txt').read_text();O=(R/'incoming_ninth/ElevenSixFourteenIncomingNinth.lean.txt').read_text()
A=(P/'ImportedAudit.lean.txt').read_text();M=json.loads((P/'ENDPOINTS.json').read_text())
MOD='P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth';checks=[]
def pin(p):
 p=Path(p);b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'gitblob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def ck(n,c,e):
 assert c,n
 checks.append({'check':n,'pass':True,'evidence':e})
def head(s,n):return s.split('theorem '+n+'\n',1)[1].split(' := by\n',1)[0]
def helper(s,n):return s.split('private theorem '+n,1)[1].split('\n\n',1)[0]
def strip(s):
 s=s.strip()
 while s.startswith('(') and s.endswith(')'):
  d=0;whole=True
  for i,c in enumerate(s):
   if c=='(':d+=1
   elif c==')':d-=1
   if d==0 and i<len(s)-1:whole=False;break
  if not whole:break
  s=s[1:-1].strip()
 return s
def flat(s):
 s=strip(s);d=0;at=0;parts=[]
 for i,c in enumerate(s):
  if c in '([{':d+=1
  elif c in ')]}':d-=1
  elif c=='∧' and d==0:parts.append(s[at:i]);at=i+1
 if not parts:return [s]
 parts.append(s[at:]);out=[]
 for p in parts:out+=flat(p)
 return out
sp=pin(P/'ElevenSixFourteenIncomingTenth.lean.txt');ap=pin(P/'ImportedAudit.lean.txt')
ck('source pin',sp['bytes']==16794 and sp['sha256']=='7407bf77d4abec5191428665d3ee39628b83f5d0348b2dc8585cacf4e17e8049',sp)
ck('full3 audit pin',ap['bytes']==5759 and ap['sha256']=='c4b4576ce56603e34137f0585cbf4bf0fe5039eb1132faff5317f0e3ef8230d1',ap)
names=['physical_three_growths_tenth','actual196_same_predecessors_tenth','actual196_tenth_restriction']
ck('sole direct parent',re.findall(r'^import (.+)$',S,re.M)==['P196.Direct196Nongrowth.ElevenSixFourteenIncomingNinth'],'Parent original acceptance remains pending.')
ck('exact public endpoints',re.findall(r'^theorem (\w+)',S,re.M)==names and M['endpoints']==[MOD+'.'+n for n in names],names)
for n,e in zip(names,M['type_examples']):
 ck('full intended type '+n,head(S,n)==e.split('example\n',1)[1].split(' :=\n',1)[0],'Complete expanded header equals audit example.')
 ck('only additional SAME U8 premise '+n,head(S,n).split(' :\n',1)[0]==head(O,n.replace('tenth','ninth')).split(' :\n',1)[0]+'\n    (hu8 : '+('u 8' if n.startswith('physical') else 'columnSum d L 8')+' = 9)','Every earlier binder remains byte-exact.')
for n,count in [(names[0],43),(names[1],44)]:
 old=head(O,n.replace('tenth','ninth')).split(' :\n',1)[1];new=head(S,n).split(' :\n',1)[1]
 ck('complete parent preserved '+n,new.startswith('    ('+old.strip()+') ∧\n'),'Entire parent conclusion is the first conjunct.')
 ck('all parent facts plus fourteen '+n,len(flat(old))==count and len(flat(new))==count+14,{'parent':count,'appended':14,'total':count+14})
ck('full3 batched audit regeneration',M['audit_header']+'\n'.join(M['type_examples'])+'\n'+''.join('#print axioms '+e+'\n' for e in M['endpoints'])==A and M['audit_layout']=='batched','Three full types and three axiom queries are exact.')
for n in ['next_agrees','back_equation','growth_identity']:
 ck('exact helper copy '+n,helper(S,n)==helper(O,n),'Entire signature and proof text match; separator blank lines excluded.')
start='  have hcurrent5 := congrArg (fun w : List Nat => w.take 5) hcurrent\n';end='  have hphysical :='
ck('entire canonical transport copied',S.split(start,1)[1].split(end,1)[0]==O.split(start,1)[1].split(end,1)[0],'Prefix extraction, accepted ThirdGrowth call, history projection, internal age, all step identities and same-row transports are byte-identical.')
ck('physical parent and tail exact','hf4 hfdiff ha4 he4 hu5 hf0 hu6 hu7\n  refine ⟨hprevious,?_⟩' in S and 'hfa hae heu hf0 hu8 hprevious.2' in S,'The private step consumes the fourteen-fact same-row parent tail.')
ck('actual supplied rows preserved','t f a e d F A E L hf ha he hd hL hcurrent hu6 hu7' in S and 'hf0 hu8 hprevious.2\n  exact ⟨hprevious,hphysical⟩' in S,'No replacement f/a/e/d witnesses.')
ck('qualified width/time API','DecimalWidthGrowth.numeric196_width_bounds t' in S and 'have ht3 : 3 ≤ t := by omega' in S,'Canonical width agreement derives time room internally.')
ck('successor agreement orientations',all(x in S for x in ['(fun i hi => (hfa i hi).symm)','(fun i hi => (hae i hi).symm)','(fun i hi => (hed i (by omega)).symm)']),'All three supplied successor rows agree with the actual nextColumns; L=E+1 handles the last bound.')
ck('same e8 exactly nine','have e8Nine : e 8 = 9 := by omega' in S and 'he8Lower,he8Upper,hu8Rem' in S,'Parent e8 in[9,13] and U8=e8%10 with U8=9 determine e8.')
ck('next low e carry explicit','change (e 8 + carry e 8) / 10 = 0' in S,'Successor carry definition exposed before arithmetic.')
ck('a8 explicit thresholds','by_cases hsmall : a 8 ≤ 8' in S and 'by_cases hnine : a 8 = 9' in S,'Small, boundary-nine, and high possibilities all handled.')
ck('f8 balance and actual bit split','have f8Balance : f 8 + carry f (F-8) = 6 + 10 * carry f 9' in S and 'have hbit : carry f 9 = 0 ∨ carry f 9 = 1 := by omega' in S,'Both f7 cases and actual reflected recurrence yield6/15.')
ck('reflection before index9','have hFexact : F = 9 := by omega' in S and 'change f 8 = f 0 at hs' in S and S.index('have hF10 : 9 < F')<S.index('have fToA9 :='),'F=9 would reflect6/15 to outer18, so F>=10 precedes interior formulas.')
ck('fixed reflected indices normalized',all(x in S for x in ['change carry f (F-8) = (f 8 + carry f (F-9)) / 10 at fBack8','change carry a (A-8) = (a 8 + carry a (A-9)) / 10 at aBack8','change carry a (A-9) = (a 9 + carry a (A-10)) / 10 at aBack9','change carry e (E-9) = (e 9 + carry e (E-10)) / 10 at eBack9']),'Arithmetic sees exact shared indices.')
ck('lower-five corridor retained','have a9Lower : 5 ≤ a 9' in S and 'have a9Upper : a 9 ≤ 16' in S and '5 ≤ a 9 ∧ a 9 ≤ 16' in head(S,names[0]),'The f8=15 branch can contribute a delayed digit5; no false lower-six bound.')
ck('next interval and exact remainder',all(x in S for x in ['have e9Lower : 9 ≤ e 9','have e9Upper : e 9 ≤ 12','have u9Output : u 9 = output e 9','change (e 9 + carry e 9) % 10 = e 9 % 10','have u9Cases : u 9 ≤ 2 ∨ u 9 = 9']),'Actual carry equations and bounded output yield e9 in[9,12] and U9=e9%10.')
ck('three current-only predecessor witnesses',all(S.count(x)==1 for x in ['obtain ⟨f,F,hf⟩ := canonical_exists (orbit 196 (t-3))','obtain ⟨a,A,ha⟩ := canonical_exists (orbit 196 (t-2))','obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))']),'Only actual predecessor witnesses are constructed; current d,L remains supplied.')
ck('correct nested width projection','have hLF : L = F+3 := hprevious.1.1.1' in S and head(S,names[2]).split(' :\n',1)[1]=='    13 ≤ L ∧ (columnSum d L 9 ≤ 2 ∨ columnSum d L 9 = 9)','Two nested parent wrappers precede the original width conjunct. F>=10 gives L>=13.')
clean=re.sub(r'/\-.*?\-/','',S,flags=re.S)
ck('no placeholder or native evaluation',not re.search(r'\b(sorry|admit|native_decide|unsafe|by_contra)\b',clean) and not re.search(r'^\s*axiom\b',clean,re.M),'The constant by-decide calls concern fixed arithmetic/positivity, not inverse or state evaluation.')
ck('no added future/age premise',all('Palindrome' not in head(S,n) and '(ht' not in head(S,n) for n in names),'The new condition is only SAME U8=9, retaining prior U6=U7=9.')
math=[
 {'name':'second growth at8','finding':'e8=9 gives output_a8+back_a8=5. With a8>=6, low_a8=1 and the exact reflected recurrence, small and boundary-nine cases are impossible; the high case is a8=13,low_a9=back_a8=1.'},
 {'name':'first growth at8','finding':'Both f7=7/16 cases give f8+back_f8=6+10*low_f9. Splitting the actual low bit and using back_f8=(f8+back_f9)/10 gives6 or15 with correlated0/1 reflected values.'},
 {'name':'interior room','finding':'F>=9 and F=9 would give f8=f0=18, contradicting6/15. Thus F>=10 before index9 is used.'},
 {'name':'next a interval','finding':'f8=6 emits output_f9+6+back_f9 in[6,16]; f8=15 emits output_f9+5+back_f9 in[5,15]. The combined interval is[5,16].'},
 {'name':'next e interval','finding':'e9=output_a9+3+back_a9. If a9<=8, e9=a9+4<=12; if a9=9, the output is0; if a9>=10, e9=a9-5<=11. Existing reflected carry1 and the next actual bit<=1 supply e9>=9.'},
 {'name':'current coefficient','finding':'Third-growth delayed high digit9+1-10 is zero. Low_e9=0 gives U9=e9%10; e9 in[9,12] gives U9<=2 or9.'},
 {'name':'canonical transport and width','finding':'Accepted ThirdGrowth and exact copied next-column transport preserve all four supplied rows. Qualified width bounds derive t>=3 internally. The current-only wrapper combines F>=10 with retained L=F+3 to obtain L>=13.'}
]
result={'schema':'p196-independent-source-api-review-v1','status':'PASS_STATIC_SOURCE_API_FULL3_SAME_ROWS_LOWER_FIVE_RETAINED_NO_NATIVE','reviewer':'support_witness_lean','source_author':'direct196_frontier','module':MOD,'source_owner':'LOCAL_FROZEN_AWAITING_ROOT_PUBLICATION','source':sp,'audit':ap,'metadata':pin(P/'ENDPOINTS.json'),'provenance':pin(P/'PROVENANCE.json'),'parent_source':pin(R/'incoming_ninth/ElevenSixFourteenIncomingNinth.lean.txt'),'parent_review':pin(R/'incoming_ninth/root_source_review.json'),'parent_native_acceptance':None,'checks':checks,'check_count':len(checks),'mathematical_findings':math,'mathematical_check_count':len(math),'source_edits_requested':[],'native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'ref_mutations':0,'limitations':'Independent static source/API/full-type review only. IncomingNinth and this module require original compile/replay/audit before acceptance. No periodic invariant or original196 closure is inferred.'}
out=P/'support_source_review.json';out.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':result['status'],'checks':len(checks),'mathematical_checks':len(math),'review':pin(out)}))
