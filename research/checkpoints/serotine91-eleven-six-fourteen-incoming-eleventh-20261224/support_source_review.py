from pathlib import Path
import json,hashlib,re
R=Path('/workspace/scratch/ab208c869d0b/research_cache');P=R/'incoming_eleventh'
S=(P/'ElevenSixFourteenIncomingEleventh.lean.txt').read_text();O=(R/'incoming_tenth/ElevenSixFourteenIncomingTenth.lean.txt').read_text()
A=(P/'ImportedAudit.lean.txt').read_text();M=json.loads((P/'ENDPOINTS.json').read_text())
MOD='P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh';checks=[]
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
sp=pin(P/'ElevenSixFourteenIncomingEleventh.lean.txt');ap=pin(P/'ImportedAudit.lean.txt')
ck('source pin',sp['bytes']==21016 and sp['sha256']=='9107d5f9ea9c54bb7033562d629cad4feb2eebd859bcb1c06ecf527182afa143',sp)
ck('full3 audit pin',ap['bytes']==7362 and ap['sha256']=='af933f405c895c000f38797ba87145ed370f6d1ae509948589a9be8101b3dfdb',ap)
names=['physical_three_growths_eleventh','actual196_same_predecessors_eleventh','actual196_eleventh_restriction']
ck('sole direct parent',re.findall(r'^import (.+)$',S,re.M)==['P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth'],'Parent original acceptance remains pending.')
ck('exact public endpoints',re.findall(r'^theorem (\w+)',S,re.M)==names and M['endpoints']==[MOD+'.'+n for n in names],names)
for n,e in zip(names,M['type_examples']):
 ck('full intended type '+n,head(S,n)==e.split('example\n',1)[1].split(' :=\n',1)[0],'Complete expanded header equals audit example.')
 ck('only additional SAME U9 premise '+n,head(S,n).split(' :\n',1)[0]==head(O,n.replace('eleventh','tenth')).split(' :\n',1)[0]+'\n    (hu9 : '+('u 9' if n.startswith('physical') else 'columnSum d L 9')+' = 9)','Every earlier binder remains byte-exact.')
for n,count in [(names[0],57),(names[1],58)]:
 old=head(O,n.replace('eleventh','tenth')).split(' :\n',1)[1];new=head(S,n).split(' :\n',1)[1]
 ck('complete parent preserved '+n,new.startswith('    ('+old.strip()+') ∧\n'),'Entire parent conclusion is the first conjunct.')
 ck('all parent facts plus nine '+n,len(flat(old))==count and len(flat(new))==count+9,{'parent':count,'appended':9,'total':count+9})
ck('full3 batched audit regeneration',M['audit_header']+'\n'.join(M['type_examples'])+'\n'+''.join('#print axioms '+e+'\n' for e in M['endpoints'])==A and M['audit_layout']=='batched','Three full types and three axiom queries are exact.')
for n in ['next_agrees','back_equation','growth_identity']:
 ck('exact helper copy '+n,helper(S,n)==helper(O,n),'Entire signature and proof text match; separator blank lines excluded.')
start='  have hcurrent5 := congrArg (fun w : List Nat => w.take 5) hcurrent\n';end='  have hphysical :='
ck('entire canonical transport copied',S.split(start,1)[1].split(end,1)[0]==O.split(start,1)[1].split(end,1)[0],'Prefix extraction, accepted ThirdGrowth call, history projection, internal age, all step identities and same-row transports are byte-identical.')
tail=head(S,'eleventh_from_tenth').split(' :\n',1)[1]
oldphys=head(O,'physical_three_growths_tenth').split(' :\n',1)[1]
newphys=head(S,names[0]).split(' :\n',1)[1];pt='    ('+oldphys.strip()+') ∧\n'
ck('private tail matches public physical tail',newphys[len(pt):].strip()==tail.strip() and len(flat(tail))==9,'Nine top-level facts include the complete correlated branch object.')
oldact=head(O,'actual196_same_predecessors_tenth').split(' :\n',1)[1]
newact=head(S,names[1]).split(' :\n',1)[1];pa='    ('+oldact.strip()+') ∧\n'
mapped=re.sub(r'\b(f|a|e|u)\b',lambda m:{'f':'(columnSum f F)','a':'(columnSum a A)','e':'(columnSum e E)','u':'(columnSum d L)'}[m.group()],tail)
ck('canonical tail exact SAME column substitution',' '.join(mapped.split())==' '.join(newact[len(pa):].split()),'All function and carry correlations survive canonical substitution; whitespace normalized only.')
ck('physical parent call exact','hf4 hfdiff ha4 he4 hu5 hf0 hu6 hu7 hu8\n  refine ⟨hprevious,?_⟩' in S and 'hfa hae heu hf0 hu9 hprevious.2' in S,'Only the new SAME U9 equality reaches the private step.')
ck('actual rows and parent preserved','t f a e d F A E L hf ha he hd hL hcurrent hu6 hu7 hu8' in S and 'hf0 hu9 hprevious.2\n  exact ⟨hprevious,hphysical⟩' in S,'Original f/a/e/d witnesses and whole parent conclusion remain.')
ck('a9 threshold cases retain five','have a9Cases : a 9 = 14 ∨ a 9 = 5' in S and 'by_cases hsmall : a 9 ≤ 8' in S and 'by_cases hnine : a 9 = 9' in S,'No lower-six assumption replaces the parent corridor.')
ck('A correlated alternatives',all(t in tail for t in ['f 9 = 8 ∧ carry f 10 = 0 ∧ carry f (F-9) = 0','f 9 = 17 ∧ carry f 10 = 1 ∧ carry f (F-9) = 1','carry a 10 = 1 ∧ carry a (A-9) = 1']),'A1 and A2 retain their actual low/reflected bits.')
ck('B all correlated facts',all(t in tail for t in ['a 9 = 5 ∧ f 8 = 15 ∧ f 9 = 9','carry f 9 = 1 ∧ carry f 10 = 1','carry f (F-9) = 0 ∧ carry f (F-10) = 0','carry a 10 = 0 ∧ carry a (A-9) = 0']),'Exceptional B keeps all nine conjuncts; no free-bit replacements.')
ck('actual f9 balance','have f9Balance : f 9 + carry f (F-9) = 8 + 10 * carry f 10' in S and 'change carry f (F-9) = (f 9 + carry f (F-10)) / 10 at fBack9' in S,'Both low and reflected recurrences constrain the A split.')
ck('B next reflected zero explicit','have fBack10Zero : carry f (F-10) = 0 := by omega' in S,'Actual f9=9/back_f9=0 forces back_f10=0.')
ck('reflection before index10','have hFexact : F = 10 := by omega' in S and 'change f 9 = f 0 at hs' in S and S.index('have hF11 : 10 < F')<S.index('have fToA10 :='),'F=10 would identify8/17/9 with outer18; exactly F>=11 is established first.')
ck('bounds retain fifteen','have e10Lower : 9 ≤ e 10' in S and 'have e10Upper : e 10 ≤ 15' in S and 'by_cases hnine : a 10 = 9' in S,'B retains a10=9 and e10=15; the common bound is fifteen.')
ck('index10 arithmetic normalized',all(t in S for t in ['change carry a (A-10) = (a 10 + carry a (A-11)) / 10 at aBack10','change carry e (E-10) = (e 10 + carry e (E-11)) / 10 at eBack10','change output a 10 + 10 * carry a 11 = a 10 + carry a 10 at aCol10']),'Actual adjacent indices are exposed before arithmetic.')
ck('third growth exact remainder','have u10Output : u 10 = output e 10' in S and 'change (e 10 + carry e 10) % 10 = e 10 % 10' in S and 'have u10Cases : u 10 ≤ 5 ∨ u 10 = 9' in S,'The delayed high digit is zero; low_e10=0 gives U10=e10%10.')
ck('nested width projection','have hLF : L = F+3 := hprevious.1.1.1.1' in S and head(S,names[2]).split(' :\n',1)[1]=='    14 ≤ L ∧ (columnSum d L 10 ≤ 5 ∨ columnSum d L 10 = 9)','One more parent wrapper than Tenth. F>=11 gives L>=14, not a stronger width.')
ck('no extra age or future premise',all('Palindrome' not in head(S,n) and '(ht' not in head(S,n) for n in names),'Only SAME U9=9 is added; U6/U7/U8 remain.')
clean=re.sub(r'/\-.*?\-/','',S,flags=re.S)
ck('no placeholder or native evaluation',not re.search(r'\b(sorry|admit|native_decide|unsafe|by_contra)\b',clean) and not re.search(r'^\s*axiom\b',clean,re.M),'Constant by-decide calls concern fixed arithmetic and positivity.')
math=[
 {'name':'e9 exact','finding':'Parent e9 in[9,12] and U9=e9%10 plus U9=9 force e9=9. Low_e10=0 and back_e10=1 follow from the actual recurrences.'},
 {'name':'a9 alternatives','finding':'The second growth gives output_a9+back_a9=6. The corridor[5,16] yields a9=5 in the small case, excludes9, and yields14 in the high case.'},
 {'name':'A correlations','finding':'For either f8=6/15, the first growth gives f9+back_f9=8+10*low_f10. The actual reflected equation yields8 with low/back0/0 or17 with1/1; a low10 and back9 are both1.'},
 {'name':'B correlations','finding':'a9=5 excludes f8=6. f8=15 forces output_f9=back_f9=0, low_f9=1, hence f9=9,low_f10=1,back_f10=0; a low10/back9 are0/0.'},
 {'name':'room','finding':'Every f9 is8,17 or9. Reflection at F=10 would make it18, so F>=11 before index10.'},
 {'name':'bounds with the five branch','finding':'A gives a10 in[7,18], e10=(a10+1)%10+4+back_a10 and upper14. B gives a10 in[9,18], e10=a10%10+5+back_a10, retaining15 when a10=9/back_a10=1. The actual e reflected bit supplies lower9.'},
 {'name':'actual current result','finding':'The third-growth delayed term9+1-10 vanishes, so U10=e10%10 gives<=5 or9. Exact copied canonical transport and L=F+3 yield the current-only width14 without any age/future hypothesis.'}
]
result={'schema':'p196-independent-source-api-review-v1','status':'PASS_STATIC_SOURCE_API_FULL3_CORRELATED_A1_A2_B_RETAINED_NO_NATIVE','reviewer':'support_witness_lean','source_author':'direct196_frontier','source_owner':'LOCAL_FROZEN_AWAITING_ROOT_PUBLICATION','module':MOD,'source':sp,'audit':ap,'metadata':pin(P/'ENDPOINTS.json'),'provenance':pin(P/'PROVENANCE.json'),'parent_source':pin(R/'incoming_tenth/ElevenSixFourteenIncomingTenth.lean.txt'),'parent_review':pin(R/'incoming_tenth/support_source_review.json'),'bounded_arithmetic_review':pin(R/'r6_reflected_assessment/support_after_tenth_arithmetic_review.json'),'checks':checks,'check_count':len(checks),'mathematical_findings':math,'mathematical_check_count':len(math),'source_edits_requested':[],'native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'ref_mutations':0,'parent_native_acceptance':None,'limitations':'Independent static source/API/full-type review only; target and source parents require original acceptance. No U10=5 exclusion, periodic invariant, outgoing result or original196 closure is inferred.'}
out=P/'support_source_review.json';out.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':result['status'],'checks':len(checks),'mathematical_checks':len(math),'review':pin(out)}))
