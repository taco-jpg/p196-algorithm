from pathlib import Path
import json, hashlib, re
ROOT=Path('/workspace/scratch/ab208c869d0b/research_cache')
P=ROOT/'future_tenth_cuts'
S=(P/'ElevenSixFourteenFutureTenthCuts.lean.txt').read_text()
A=(P/'ImportedAudit.lean.txt').read_text()
M=json.loads((P/'ENDPOINTS.json').read_text())
F=(ROOT/'future_ninth_cuts/ElevenSixFourteenFutureNinthCuts.lean.txt').read_text()
I=(ROOT/'incoming_tenth/ElevenSixFourteenIncomingTenth.lean.txt').read_text()
G=(ROOT/'future_eighth_cuts/ElevenSixFourteenFutureEighthCuts.lean.txt').read_text()
D=(ROOT/'r5_review_dependencies/LychrelDigitSums.lean.txt').read_text()
MODULE='P196.Direct196Nongrowth.ElevenSixFourteenFutureTenthCuts'
checks=[]
def pin(p):
 p=Path(p); b=p.read_bytes(); return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'gitblob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(name,c,evidence):
 assert c,name
 checks.append({'check':name,'pass':True,'evidence':evidence})
def header(s,n): return s.split('theorem '+n+'\n',1)[1].split(' := by\n',1)[0]
sp=pin(P/'ElevenSixFourteenFutureTenthCuts.lean.txt'); ap=pin(P/'ImportedAudit.lean.txt')
check('source pin',sp['bytes']==5010 and sp['sha256']=='3b1833806df3e0f8712a5c09fc14e571460814665a35b332ed9106e08144174d',sp)
check('audit pin',ap['bytes']==2819 and ap['sha256']=='e395b537e65df280b9c9df39b465a867463420a84fb640d9bce30e2a9729d3ed',ap)
names=['reflected_nine_block_width','actual196_future_tenth_cuts']
check('exact two public endpoints',re.findall(r'^theorem (\w+)',S,re.M)==names and M['endpoints']==[MODULE+'.'+n for n in names],'One generic width lemma and one actual SAME-current continuation.')
for j,n in enumerate(names):
 check('complete expanded type '+n,M['type_examples'][j].split('example\n',1)[1].split(' :=\n',1)[0]==header(S,n),'The entire source theorem header matches the corresponding complete audit example.')
check('exact batched audit regeneration',M['audit_header']+'\n'.join(M['type_examples'])+'\n'+''.join('#print axioms '+e+'\n' for e in M['endpoints'])==A and M['audit_layout']=='batched','Full2 audit regenerates byte-for-byte, including both axiom queries.')
check('exact direct imports',re.findall(r'^import (.+)$',S,re.M)==['P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth','P196.Direct196Nongrowth.ElevenSixFourteenFutureNinthCuts'],'Foundation admissibility and generic reflected transport are in the existing transitive closure.')
check('accepted Foundation source pin',pin(ROOT/'r5_review_dependencies/LychrelDigitSums.lean.txt')['sha256']=='ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57','Cached original accepted Foundation source, without another proof/object intake.')
check('exact admissibility field structure','(∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)' in D,'Reflection is hu.2.2.2.1 and center parity is hu.2.2.2.2.')
width=S.split('theorem reflected_nine_block_width\n',1)[1].split('\ntheorem actual196_future_tenth_cuts',1)[0]
check('exhaustive short-width split','by_cases hwide : 16 ≤ L' in width and 'L = 12 ∨ L = 13 ∨ L = 14 ∨ L = 15' in width and 'rcases hcases with h12 | h13 | h14 | h15' in width,'L>=12 and not L>=16 leave exactly four widths; this is a scalar proof split, not an inverse/orbit enumeration.')
check('L12 reflection contradiction','hu.2.2.2.1 6 (by omega)' in width and 'have hi : L-1-6 = 5 := by omega' in width and 'rw [hi,hu6,hu5] at h' in width,'At L=12, the actual reflected indices6 and5 equate9 and14.')
check('L13 odd-center contradiction','hu.2.2.2.2 6 (by omega) (by omega)' in width and 'rw [hu6] at h' in width,'At L=13, index6 is the center and its coefficient9 violates even-center parity.')
check('L14 reflection contradiction','hu.2.2.2.1 8 (by omega)' in width and 'have hi : L-1-8 = 5 := by omega' in width and 'rw [hi,hu8,hu5] at h' in width,'At L=14, the actual reflected indices8 and5 equate9 and14.')
check('L15 odd-center contradiction','hu.2.2.2.2 7 (by omega) (by omega)' in width and 'rw [hu7] at h' in width,'At L=15, index7 is the center and its coefficient9 violates even-center parity.')
h=header(S,'actual196_future_tenth_cuts'); old=header(F,'actual196_future_ninth_cuts')
op,orr=old.split(' :\n',1); np,nrr=h.split(' :\n',1)
check('identical actual premises',op==np,'All original Canonical/current6/14/width6/six actual symbolic carry/palindrome-at-t+7 premises are byte-identical.')
lets,conc=orr.split('    ((10 ≤ L',1); conc='    ((10 ≤ L'+conc
check('entire FutureNinth retained',nrr.startswith(lets+'    ('+conc.strip()+') ∧\n'),'The complete parent conclusion is the first conjunct, with only an outer pair of parentheses added.')
check('single SAME-row parent call',S.count('ElevenSixFourteenFutureNinthCuts.actual196_future_ninth_cuts')==1 and 't d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal' in S,'The parent consumes the original supplied d,L and all original actual carry hypotheses.')
check('correct nested U6 projections','(hparent.1.1.2.2.2.1 h16).1' in S and '(hparent.1.1.2.2.2.2 h17).1' in S,'FutureSeventh is the first conjunct of FutureEighth, which is the first conjunct of FutureNinth.')
check('correct U7 and full index8 tuple','(hparent.1.2 hhigh).2.1' in S and 'obtain ⟨hL12,hu8,_hT8,_hR8,hUB9,hTB9,hRB9,hUL9,hTL9⟩ := hparent.2 hhigh' in S,'Same U7 and all nine parent index8 outputs are projected in their exact order.')
ih=header(I,'actual196_tenth_restriction')
check('incoming current-only API',all(x in ih for x in ['(hu6 : columnSum d L 6 = 9)','(hu7 : columnSum d L 7 = 9)','(hu8 : columnSum d L 8 = 9)','13 ≤ L ∧ (columnSum d L 9 ≤ 2 ∨ columnSum d L 9 = 9)']),'Reviewed IncomingTenth supplies L>=13 and U9<=2 or9 from the same actual current row.')
check('single SAME-row incoming call',S.count('ElevenSixFourteenIncomingTenth.actual196_tenth_restriction t d L hd hL hp hu6 hu7 hu8')==1,'No public age premise or replacement canonical witness is introduced.')
check('range weakening is exact','change u 9 ≤ 2 ∨ u 9 = 9 at hIncoming' in S and 'have hRange : u 9 ≤ 3 ∨ u 9 = 9' in S,'Only the small upper bound2 is weakened to3 for the imported generic theorem.')
check('generic API present','theorem physical_reflected_nine_transport\n' in G and '(hi : i < L)' in header(G,'physical_reflected_nine_transport') and '(hui : u i ≤ 3 ∨ u i = 9)' in header(G,'physical_reflected_nine_transport'),'The generic transport is exactly the independently reviewed FutureEighth endpoint.')
check('generic index9 SAME-cut binding',S.count('ElevenSixFourteenFutureEighthCuts.physical_reflected_nine_transport')==1 and 'u L 9 hu (by omega) hcU hcT hUL9 hUB9 hTL9 hTB9 hRange' in S,'i=9, actual U/T nonoverflow, low1/0, reflected0/1 and actual U9 range are bound once; 9<L follows from L>=13.')
check('actual admissibility and no replaced rows','NormalizationBridge.canonical_admissible (orbit 196 t) d L hd' in S and 'canonical_exists' not in S,'The generic uses the admissibility of the supplied actual row.')
check('all eight transport results retained','obtain ⟨hu9,hUB10,hT9,hTB10,hR9,hRBEq,hUL10,hTL10⟩ := hTransport' in S,'The complete transport tuple is consumed without discarding a needed carry correlation.')
check('all reflected indices normalized',all(x in S for x in ['change carry u (L-10) = 0 at hUB10','change carry T (L-10) = 1 at hTB10','change carry R (L-9) = carry R (L-10) at hRBEq','change carry R (L-9) = Q 5 - 16 at hRB9']),'The inherited Rback9 and transport equality use exactly the same normalized index.')
check('same prefix supplies U5','have hu5 := congrArg (fun w : List Nat => w[5]!) hp' in S and 'change u 5 = 14 at hu5' in S,'The sixth entry is extracted from the original literal six-coordinate prefix; no additional hypothesis.')
check('width lemma and final assembly','reflected_nine_block_width u L hu hL12 hu5 hu6 hu7 hu8' in S and 'exact ⟨hL16,hu9,hT9,hR9,hUB10,hTB10,by omega,hUL10,hTL10⟩' in S,'L>=16 uses only inherited coefficients; the new actual conclusion preserves the exact Q5-16 R-cut distinction.')
check('Q15 branch untouched',nrr.count('Q 5 = 15')==1 and nrr.count('Q 5 = 16 ∨ Q 5 = 17 →')==3,'Only Q5=16/17 receives the appended index9 and width16 clause.')
clean=re.sub(r'/\-.*?\-/','',S,flags=re.S)
check('no holes or new evaluation',not re.search(r'\b(sorry|admit|unsafe|native_decide|decide|by_contra|prefixPredecessors)\b',clean) and not re.search(r'^\s*axiom\b',clean,re.M),'No new axiom, finite inverse evaluation or native procedure appears in the source.')
findings=[
 'The generic width proof uses exactly the reflection and center-parity properties of the accepted Admissible definition; it needs no canonical or orbit premise.',
 'L12 and L14 contradict the actual reflected coefficients14 and9; L13 and L15 contradict the even center coefficient requirement with9. All queried indices are inside their stated widths.',
 'The nested parent projections preserve U6=U7=U8=9 on the same current row, together with the original low/reflected index9 cuts.',
 'IncomingTenth supplies U9<=2 or9 and sufficient width. The imported generic transport therefore fixes U9=T9=R9=9 and advances the exact R reflected bit from9 to10.',
 'The separate width lemma raises the conditional actual bound to16 without adding a public premise; the entire FutureNinth conclusion, including Q5=15, remains unchanged.'
]
review={'schema':'p196-static-source-api-review-v1','status':'PASS_STATIC_SOURCE_API_FULL2_REFLECTION_PARITY_SAME_INDEX9_NO_NATIVE','reviewer':'support_witness_lean','source_author':'root','source_owner':'LOCAL_FROZEN_AWAITING_ROOT_PUBLICATION','module':MODULE,'source':sp,'audit':ap,'metadata':pin(P/'ENDPOINTS.json'),'provenance':pin(P/'PROVENANCE.json'),'checks':checks,'check_count':len(checks),'mathematical_findings':findings,'mathematical_check_count':len(findings),'parents':[{'module':'ElevenSixFourteenIncomingTenth','source':pin(ROOT/'incoming_tenth/ElevenSixFourteenIncomingTenth.lean.txt'),'review':pin(ROOT/'incoming_tenth/support_source_review.json'),'native_acceptance':None},{'module':'ElevenSixFourteenFutureNinthCuts','source':pin(ROOT/'future_ninth_cuts/ElevenSixFourteenFutureNinthCuts.lean.txt'),'review':pin(ROOT/'future_ninth_cuts/support_source_review.json'),'source_commit':'f3ad4e2dabbfc046f965cd887daaeb5fed479b06','native_acceptance':None},{'module':'ElevenSixFourteenFutureEighthCuts','source':pin(ROOT/'future_eighth_cuts/ElevenSixFourteenFutureEighthCuts.lean.txt'),'review':pin(ROOT/'future_eighth_cuts/support_source_review.json'),'native_acceptance':None}],'source_edits_requested':[],'native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'ref_mutations':0,'scope_limit':'Independent static source/API/full-type review only. Parent and target original acceptance remain pending; no actual196 closure is claimed.'}
out=P/'support_source_review.json';out.write_text(json.dumps(review,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':review['status'],'checks':len(checks),'mathematical_checks':len(findings),'review':pin(out)}))
