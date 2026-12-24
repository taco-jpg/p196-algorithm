from pathlib import Path
import hashlib,json,re
p=Path('/tmp/p196-root10-source/research/checkpoints/serotine10-7114-eight-fifth-join-20261224')
s=(p/'sources/Incoming10176SevenOneFourteenEightFifth.lean.txt').read_text()
a=(p/'ImportedTypes.lean.txt').read_text()
prod=(p/'original-producer89/EightEighteenFifthOutput.lean.txt').read_bytes()
pa=(p/'original-producer89/ImportedTypes.lean.txt').read_bytes()
checks=[]
def check(label,condition):
 checks.append({'label':label,'pass':bool(condition)})
 assert condition,label
check('original backward producer unchanged',hashlib.sha256(prod).hexdigest().startswith('ff34be5b'))
check('original full22 backward audit unchanged',hashlib.sha256(pa).hexdigest().startswith('0020cdfb'))
check('one original backward producer call',s.count('EightEighteenFifthOutput.physical_eight_eighteen_fifth_output')==1)
check('one common original forward call',s.count(':= incoming10176_eight_fifth')==1)
check('no independent scalar proof',all(w not in s for w in ['private theorem','scalar_join','decide','native_decide']))
check('no proof holes or new axioms',re.search(r'\b(sorry|admit|axiom|unsafe)\b',s) is None)
name='physical_7114_eight_fifth_future'
head=s.split('theorem '+name,1)[1].split(' := by',1)[0]
check('complete original header repeated',('example'+head+' :=') in a)
args='C D E F Q W hW haC hCD hDE hEF hFQ hzC hzD hgE hzF hCp hDp hEp hFp hQp hQ3 hgQ h0 h1 hsmall hs9'.split()
check('all27 binders in full audit',len(args)==27 and ' '.join(args) in ' '.join(a.split()))
check('no Q4 exclusions added to premises',all(w not in head.split('    6 ≤ W')[0] for w in ['Q 4 ≠','hNotZero','hNotFour','hNotFive','hNotNine']))
check('original weak width premise retained','(hW : 4 ≤ W)' in head)
check('strong width derived','have hW6 : 6 ≤ W' in s)
check('actual carry expression retained','carry Q (W-3) = 0' in head)
check('all fifth surviving coefficient alternatives explicit','(Q 4 = 1 ∨ Q 4 = 2 ∨ Q 4 = 3 ∨ Q 4 = 6 ∨ Q 4 = 7)' in head)
check('full prior fourth product retained','FourthCorrelations C D E F Q W' in head)
check('full prior future product retained','EightFifthCases Q (nextColumns Q (W+1)) (W+1)' in head)
check('only original same-row arguments supplied','C D E F Q W (by omega) haC hCD hDE hEF hFQ' in s)
check('required full type axiom audit','#print axioms P196.Actual196NongrowthAdjacency.Incoming10176SevenOneFourteenEightFifth.'+name in a)
r={'status':'BOUNDED_SOURCE_INTERFACE_CHECKS_PASS_NATIVE_PENDING','checks':checks,'count':len(checks),'native_commands':0,'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'source_bytes':len(s.encode()),'full_audit_sha256':hashlib.sha256(a.encode()).hexdigest(),'full_audit_bytes':len(a.encode()),'dependency_acceptances_pending':True}
(p/'source-interface-review.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
