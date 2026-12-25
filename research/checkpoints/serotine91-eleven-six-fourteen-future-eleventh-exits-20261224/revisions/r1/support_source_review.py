from pathlib import Path
import json,hashlib,re
R=Path('/workspace/scratch/ab208c869d0b/research_cache')
P=R/'future_eleventh_exits/revisions/r1'
S=(P/'ElevenSixFourteenFutureEleventhExits.r1.lean.txt').read_text()
O=(P/'original-full2.lean.txt').read_text()
A=(P/'ImportedAudit.lean.txt').read_text()
M=json.loads((P/'ENDPOINTS.json').read_text())
OM=json.loads((P/'original-full2-ENDPOINTS.json').read_text())
T=(R/'future_tenth_cuts/ElevenSixFourteenFutureTenthCuts.lean.txt').read_text()
I=(R/'incoming_eleventh/ElevenSixFourteenIncomingEleventh.lean.txt').read_text()
G=(R/'reflected_exit_transport/ElevenSixFourteenReflectedExitTransport.lean.txt').read_text()
D=(R/'r5_review_dependencies/LychrelDigitSums.lean.txt').read_text()
MODULE='P196.Direct196Nongrowth.ElevenSixFourteenFutureEleventhExits'
checks=[]
def pin(p):
 p=Path(p);b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'gitblob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def ck(n,c,e):
 assert c,n
 checks.append({'check':n,'pass':True,'evidence':e})
def head(s,n):return s.split('theorem '+n+'\n',1)[1].split(' := by\n',1)[0]
def ws(s):return re.sub(r'\s+','',s)
sp=pin(P/'ElevenSixFourteenFutureEleventhExits.r1.lean.txt');ap=pin(P/'ImportedAudit.lean.txt')
ck('exact final source',sp['bytes']==9617 and sp['sha256']=='3a23703cca6402ade77daedeb4d3f3375704208e0c95df4012436c34c43f9044',sp)
ck('exact final audit',ap['bytes']==5157 and ap['sha256']=='77006f9ef8b613ea1438eff63ad535d32d5146d21fdce721c092ee46cd452b27',ap)
ck('exact final metadata',pin(P/'ENDPOINTS.json')['sha256']=='5b4b2f75fe5ad621bf8c7ea5c3dfa42e56cc54a81158fb7c4b3519028cd0f6c3','Full3 metadata supplied by the author.')
ck('original full2 source and audit retained',pin(P/'original-full2.lean.txt')['sha256']=='3037bb8c7bd546df551ddadb3919ee4cf47839278b62f4b225c0558257285e4f' and pin(P/'original-full2-audit.lean.txt')['sha256']=='296fefbcb8a389b9790e5dc6291c96ecf7bd0fb1d77c7b2d9f0fd04479aa846b','Original files remain byte-exact beside the additive revision.')
a=S.index('theorem actual196_future_eleventh_width\n');b=S.index('#print axioms reflected_exit_width')
ck('exact additive reversal',S[:a]+S[b:].replace('#print axioms actual196_future_eleventh_width\n','')==O,'Removing only the appended theorem block and its axiom query reverses to the exact original full2 source.')
names=['reflected_exit_width','actual196_future_eleventh_exits','actual196_future_eleventh_width']
ck('exact full3 endpoint set',re.findall(r'^theorem (\w+)',S,re.M)==names and M['endpoints']==[MODULE+'.'+n for n in names],'No endpoint is replaced or renamed.')
for j,n in enumerate(names):
 ck('full intended type '+n,M['type_examples'][j].split('example\n',1)[1].split(' :=\n',1)[0]==head(S,n),'Complete source header equals its expanded audit example.')
ck('original two audit examples exact',M['type_examples'][:2]==OM['type_examples'] and M['endpoints'][:2]==OM['endpoints'] and M['audit_header']==OM['audit_header'],'All original intended types and the audit header remain byte-identical.')
ck('full3 audit regenerates',M['audit_header']+'\n'.join(M['type_examples'])+'\n'+''.join('#print axioms '+e+'\n' for e in M['endpoints'])==A and M['audit_layout']=='batched','Three complete type examples and three axiom queries regenerate the exact final audit.')
ck('exact project imports',re.findall(r'^import (\S+)',S,re.M)==['P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh','P196.Direct196Nongrowth.ElevenSixFourteenFutureTenthCuts','P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport'],'The consumer uses only the declared source parents.')
width=S.split('theorem reflected_exit_width\n',1)[1].split('\ntheorem actual196_future_eleventh_exits',1)[0]
ck('width18 split and Foundation fields','L = 16 ∨ L = 17' in width and 'hu.2.2.2.1 10 (by omega)' in width and 'hu.2.2.2.2 8 (by omega) (by omega)' in width and '(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)' in D,'Accepted Admissible reflection rules out L16; its center parity rules out L17.')
ck('width16 exact reflected contradiction','have hi : L-1-10 = 5 := by omega' in width and 'rw [hi,hu5] at h' in width,'U10=U5=14 contradicts U10<=5 or9. Index10 is inside L16.')
ck('width17 exact center contradiction','rw [hu8] at h' in width,'Index8 is the center of L17; its coefficient9 has odd parity.')
h=head(S,'actual196_future_eleventh_exits');th=head(T,'actual196_future_tenth_cuts');wh=head(S,'actual196_future_eleventh_width')
tp,tr=th.split(' :\n',1);hp,hr=h.split(' :\n',1);wp,wr=wh.split(' :\n',1)
ck('all actual premises unchanged',tp==hp==wp,'Both actual endpoints keep the original supplied Canonical row, width6, current6/14 prefix, six actual terminal bits and palindrome-at-t+7 premises.')
extra='    let eta := carry u (L-11)\n    let theta := carry T (L-11)\n    let phi := carry R (L-11)\n'
lets,conc=tr.split('    (((10 ≤ L',1);conc='    (((10 ≤ L'+conc
ck('entire FutureTenth first conjunct',hr.replace(extra,'',1).startswith(lets+'    ('+conc.strip()+') ∧\n'),'The complete original conclusion remains the first conjunct; the extra let-bindings name actual carries only.')
ck('one SAME-current parent call',S.count('ElevenSixFourteenFutureTenthCuts.actual196_future_tenth_cuts')==1 and 't d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal' in S,'Original d,L and every original actual premise are supplied unchanged.')
ck('nested U6 U7 U8 projections exact',all(x in S for x in ['(hparent.1.1.1.2.2.2.1 h16).1','(hparent.1.1.1.2.2.2.2 h17).1','(hparent.1.1.2 hhigh).2.1','(hparent.1.2 hhigh).2.1']),'These select the prior FutureSeventh/Eighth/Ninth clauses through the full preserved parent nesting.')
ck('complete index9 tuple retained','obtain ⟨hL16,hu9,_hT9,_hR9,hUB10,hTB10,hRB10,hUL10,hTL10⟩ := hparent.2 hhigh' in S,'All nine width/coefficient/reflected/low outputs are bound in exact order.')
ih=head(I,'actual196_eleventh_restriction')
ck('IncomingEleventh exact current API',all(x in ih for x in ['(hu6 : columnSum d L 6 = 9)','(hu7 : columnSum d L 7 = 9)','(hu8 : columnSum d L 8 = 9)','(hu9 : columnSum d L 9 = 9)','14 ≤ L ∧ (columnSum d L 10 ≤ 5 ∨ columnSum d L 10 = 9)']),'The independently reviewed current-only endpoint keeps the five alternative.')
ck('single SAME-current incoming call','t d L hd hL hp hu6 hu7 hu8 hu9' in S and S.count('ElevenSixFourteenIncomingEleventh.actual196_eleventh_restriction')==1,'No selected/replacement predecessor or additional age premise enters the actual consumer.')
ck('actual generic index10 call','u L 10 hu (by omega) hcU hcT hUL10 hUB10 hTL10 hTB10 hIncoming' in S and S.count('ElevenSixFourteenReflectedExitTransport.physical_reflected_five_nine_transport')==1,'All four low/reflected cuts are inherited actual carries; 10<L follows from width16.')
gh=head(G,'physical_reflected_five_nine_transport');gc='    eta ≤ 1'+gh.split('    eta ≤ 1',1)[1]
inst=re.sub(r'\bi\b','10',gc).replace('(10+1)','11')
ck('entire generic output retained',ws(inst) in ws(hr) and 'have hGenericFull := hGeneric' in S and 'refine ⟨hL18,hGenericFull,hRB10,?_,?_,?_⟩' in S,'Every actual eta/theta/phi bound and all four conditional tuples are kept as a complete conjunct.')
ck('width18 internally supplied','reflected_exit_width u L hu hL16 hu5 hu8 hIncoming' in S and 'change u 5 = 14 at hu5' in S,'The literal prefix supplies U5=14 and the original actual row supplies admissibility.')
ck('five and four eta1 correct zero-cut projections','(hFive hfive).2.2.2.1' in S and '(hFour1 hfour heta).2.2.1' in S,'Rback10=0 is the fourth five-case field and the third four/eta1 field. Together with the inherited Q5-16 bit and Qhigh this forces Q5=16.')
ck('Q17 retains both correlated exits',all(x in hr for x in ['eta = 0 ∧ theta = 1 ∧ phi = 1 ∧ T 10 = 9 ∧ R 10 = 9','carry T 11 = 0','((u 10 = 4 ∧ carry u 11 = 0) ∨ (u 10 = 9 ∧ carry u 11 = 1))']),'Q17 excludes the five and four/eta1 branches; four/eta0 and nine retain their distinct actual next low U carries.')
ck('Q17 exact branch proof','rcases hCases with hfour | hfive | hnine' in S and 'have ho : eta = 1 := by omega' in S and 'change carry R (L-10) = phi at hEq' in S,'The bounded actual eta bit, the two zero-cut contradictions and the unchanged Rback10 label establish the correlated conclusion.')
wc=S[a:b]
ck('width corollary same actual theorem','have h := actual196_future_eleventh_exits\n    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal' in wc,'The new corollary calls the reviewed full2 theorem on exactly the same row and assumptions.')
ck('width corollary low-carry projections',all(x in wc for x in ['h.1.1.1.2 hhigh','h.1.1.2 hhigh','h.1.2 hhigh']),'The nested preserved parent clauses provide lowU8=1, lowU9=1 and lowU10=1 respectively.')
ck('actual width collision aliases normalized',all(x in wc for x in ['change carry u 8 = 1 at hUL8','change carry u 9 = 1 at hUL9','change carry u 10 = 1 at hUL10','change carry u (L-10) = 0 at hUB10']),'No unrelated low or reflected carry is substituted.')
ck('L18 L19 L20 excluded exactly',all(x in wc for x in ['L = 18 ∨ L = 19 ∨ L = 20','rw [hi,hUL8] at hUB10','rw [hi,hUL9] at hUB10','rw [hi,hUL10] at hUB10']),'The shared reflected index L-10 is8,9,10 in these cases, contradicting its actual zero value.')
ck('Q17 next cuts and lowT11 exact',all(x in wc for x in ['hSeventeen h17','change carry u (L-11) = 0 at hEta0','change carry T (L-11) = 1 at hTheta1','change carry T 11 = 0 at hTL11']),'The Q17 tuple supplies the exact next reflected U/T cuts and the exact low T carry.')
ck('L21 L22 excluded exactly','L = 21 ∨ L = 22' in wc and 'rw [hi,hUL10] at hEta0' in wc and 'rw [hi,hTL11] at hTheta1' in wc,'L21 identifies backU11 with lowU10=1; L22 identifies backT11 with lowT11=0, contradicting eta0/theta1.')
ck('new width type exact','Q 5 = 16 ∨ Q 5 = 17 → 21 ≤ L ∧ (Q 5 = 17 → 23 ≤ L)' in wr,'Width21 applies only under Qhigh, and width23 only under Q17. No global width or occurrence statement is added.')
clean=re.sub(r'/\-.*?\-/','',S,flags=re.S)
ck('no placeholders census or native',not re.search(r'\b(sorry|admit|unsafe|native_decide|decide|prefixPredecessors|by_contra)\b',clean) and not re.search(r'^\s*axiom\b',clean,re.M),'No new proof execution, enumerated transition table, or unverified axiom.')
findings=[
 'The initial width18 bound combines reflection U10=U5 at width16 with odd-center U8 at width17. The incoming range excludes14 while retaining4,5,9.',
 'The entire FutureTenth statement and the entire generic actual-bit tuple are preserved. The new actual hypothesis list is byte-identical to the earlier actual theorem.',
 'The five and four/eta1 cases have Rback10=0; the inherited Rback10=Q5-16 and Qhigh force Q5=16 in each case.',
 'Under Q5=17, only four/eta0 and nine remain. Both fix eta/theta/phi=0/1/1 and T10=R10=9, but the actual next low U bit remains correlated with U10 as0/4 or1/9.',
 'The added width corollary consumes three actual low carries already preserved in the parent. Widths18,19,20 make the actual zero backU10 collide with those actual one-valued low carries.',
 'Under Q17, width21 makes eta0 collide with lowU10=1; width22 makes theta1 collide with lowT11=0. These are same-function/same-index contradictions, not independent coefficient bounds.',
 'The generic transport source was authored by support_witness_lean and independently reviewed by root. This review checks its exact API instantiation and preservation, without claiming another independent arithmetic review of that parent.'
]
review={'schema':'p196-static-source-api-review-v1','status':'PASS_STATIC_SOURCE_API_FULL3_SAME_INDEX10_CORRELATED_EXITS_AND_WIDTH21_23_NO_NATIVE','reviewer':'support_witness_lean','source_author':'root','source_owner':'LOCAL_FROZEN_AWAITING_ROOT_PUBLICATION','module':MODULE,'source':sp,'audit':ap,'metadata':pin(P/'ENDPOINTS.json'),'provenance':pin(P/'PROVENANCE_R1.json'),'checks':checks,'check_count':len(checks),'mathematical_findings':findings,'mathematical_check_count':len(findings),'parents':[{'module':'ElevenSixFourteenFutureTenthCuts','source':pin(R/'future_tenth_cuts/ElevenSixFourteenFutureTenthCuts.lean.txt'),'review':pin(R/'future_tenth_cuts/support_source_review.json'),'native_acceptance':None},{'module':'ElevenSixFourteenIncomingEleventh','source':pin(R/'incoming_eleventh/ElevenSixFourteenIncomingEleventh.lean.txt'),'review':pin(R/'incoming_eleventh/support_source_review.json'),'native_acceptance':None},{'module':'ElevenSixFourteenReflectedExitTransport','source':pin(R/'reflected_exit_transport/ElevenSixFourteenReflectedExitTransport.lean.txt'),'independent_review':pin(R/'reflected_exit_transport/root_source_review.json'),'native_acceptance':None}],'source_edits_requested':[],'native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'ref_mutations':0,'scope_limit':'Independent source/API/full3 review only. Source parents and target remain contingent on genuine original verification; no actual196 occurrence or global exclusion is claimed.'}
out=P/'support_source_review.json';out.write_text(json.dumps(review,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':review['status'],'checks':len(checks),'mathematical_checks':len(findings),'review':pin(out)}))
