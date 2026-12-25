from pathlib import Path
import hashlib, json, re

ROOT = Path('/workspace/scratch/ab208c869d0b/research_cache')
P = ROOT / 'future_eighth_cuts'
MODULE = 'P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts'
S = (P / 'ElevenSixFourteenFutureEighthCuts.lean.txt').read_text()
A = (P / 'ImportedAudit.lean.txt').read_text()
M = json.loads((P / 'ENDPOINTS.json').read_text())
F = (ROOT / 'future_seventh_cuts/ElevenSixFourteenFutureSeventhCuts.lean.txt').read_text()
I = (ROOT / 'incoming_eighth/ElevenSixFourteenIncomingEighth.lean.txt').read_text()
X = (ROOT / 'six_fourteen_sixth_r1/ElevenSixFourteenSixthCoupling.r1.lean.txt').read_text()
D = (ROOT / 'r5_review_dependencies/LychrelDigitSums.lean.txt').read_text()
checks = []

def check(name, condition, evidence):
    assert condition, name
    checks.append({'check': name, 'pass': True, 'evidence': evidence})

def pin(path):
    path = Path(path)
    raw = path.read_bytes()
    return {'path': str(path), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'gitblob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def header(text, name):
    return text.split('theorem ' + name + '\n', 1)[1].split(' := by\n', 1)[0]

def top_and(text):
    pieces, start, depth = [], 0, 0
    for n, c in enumerate(text):
        if c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        elif c == '∧' and depth == 0:
            pieces.append(text[start:n].strip()); start = n + 1
    pieces.append(text[start:].strip())
    return pieces

source_pin = pin(P / 'ElevenSixFourteenFutureEighthCuts.lean.txt')
audit_pin = pin(P / 'ImportedAudit.lean.txt')
check('frozen source pin', source_pin['bytes'] == 7456 and source_pin['sha256'] == '79b2e5668e9b630f2c2dd14cc8a96a60ea5b8cf9c64acd80081f7cb4f49de35e', source_pin)
check('frozen audit pin', audit_pin['bytes'] == 2816 and audit_pin['sha256'] == '12c06dc3e2ef05eec16e069cc59536c591409607134ada62ea915624a711b293', audit_pin)
names = ['physical_reflected_nine_transport', 'actual196_future_eighth_cuts']
check('exact public endpoint list', re.findall(r'^theorem (\w+)', S, re.M) == names and M['endpoints'] == [MODULE + '.' + x for x in names], names)
for name, example in zip(names, M['type_examples']):
    eh = example.split('example\n', 1)[1].split(' :=\n', 1)[0]
    check('full intended type ' + name, header(S, name) == eh, 'Complete source header equals the independently extracted audit example header.')
rebuilt = M['audit_header'] + '\n'.join(M['type_examples']) + '\n' + ''.join('#print axioms ' + ep + '\n' for ep in M['endpoints'])
check('full2 audit regeneration', rebuilt == A and M['audit_layout'] == 'batched', 'Exact source-independent metadata rendering; two full types and both axiom queries.')
check('minimal direct imports', re.findall(r'^import (.+)$', S, re.M) == ['P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth', 'P196.Direct196Nongrowth.ElevenSixFourteenFutureSeventhCuts'], 'No new finite-data, projection, or external mathematical dependency.')
check('exact private helper reuse', S.split('private theorem back_equation',1)[1].split('\ntheorem physical_',1)[0] == F.split('private theorem back_equation',1)[1].split('\ntheorem physical_',1)[0], 'Byte-exact private back_equation body and signature from the reviewed FutureSeventh source.')
old = header(F, 'actual196_future_seventh_cuts')
new = header(S, 'actual196_future_eighth_cuts')
old_params, old_result = old.split(' :\n', 1)
new_params, new_result = new.split(' :\n', 1)
check('actual public premise bytes unchanged', old_params == new_params, 'Same t,d,L, Canonical hypothesis, current six coefficients, original six symbolic carries, and palindrome at t+7.')
old_lets, old_conc = old_result.split('    10 ≤ L', 1)
old_conc = '    10 ≤ L' + old_conc
check('complete parent conclusion first', new_result.startswith(old_lets + '    (' + old_conc.strip() + ') ∧\n'), 'Every FutureSeventh clause is retained verbatim, with only outer parentheses added.')
check('one unchanged parent call', S.count('have hparent := ElevenSixFourteenFutureSeventhCuts.actual196_future_seventh_cuts') == 1 and 't d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal' in S, 'No reconstructed or replacement current row.')
check('same-row Sixth API reuse', S.count('have hsix := ElevenSixFourteenSixthCoupling.actual196_six_fourteen_future_sixth') == 1 and 't d L hd hL hp hcU hcT hcR' in S, 'Transitive public API is present through the FutureSeventh import closure.')
six_result = header(X, 'actual196_six_fourteen_future_sixth').split(' :\n',1)[1]
six_clauses = top_and(six_result)
check('correct fifth conjunct projection', len(six_clauses) == 16 and six_clauses[4] == 'carry (nextColumns (columnSum d L) L) 6 = 0' and 'hsix.2.2.2.2.1' in S, 'Exactly the fifth of sixteen SixthCoupling conjuncts gives T low carry at6.')
check('IncomingEighth exact public interface', '11 ≤ L ∧ (columnSum d L 7 ≤ 2 ∨ columnSum d L 7 = 9)' in header(I,'actual196_eighth_restriction') and '(hu6 : columnSum d L 6 = 9)' in header(I,'actual196_eighth_restriction'), 'Only the existing same-row u6=9 consequence is supplied; width11 is obtained internally.')
check('generic index remains bounded', '(hi : i < L)' in header(S,names[0]) and 'L-(i+1)' in header(S,names[0]), 'No fixed-width or arbitrary reflected-bit premise replaces admissibility.')
check('source canonical admissibility', 'NormalizationBridge.canonical_admissible (orbit 196 t) d L hd' in S and 'theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)' in D, 'Accepted Foundation signature read from the exact cached source.')
check('admissible successor widths', all(x in S for x in ['have wU : nextWidth u L = L', 'have wT : nextWidth T L = L', 'NormalizationBridge.admissible_next u L hu', 'NormalizationBridge.admissible_next T L hT', 'simpa only [wU] using h', 'simpa only [wT] using h']), 'Actual nonoverflow bits determine both successor widths before their admissibility is used.')
check('all reflected next carries bounded', all('carry_bounded '+q+' L '+h+'.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))' in S for q,h in [('u','hu'),('T','hT'),('R','hR')]), 'All three next reflected bits are natural numbers at most1, at indices no larger than L.')
check('three explicit reflected equations', all('change carry '+q+' (L-i) = ('+q+' i + carry '+q+' (L-(i+1))) / 10 at '+n+'Back' in S for q,n in [('u','u'),('T','t'),('R','r')]), 'No unresolved L-(i+1) versus L-1-i expression is left in arithmetic hypotheses.')
check('two exact folded emissions', 'change T i = (u i + carry u i) % 10 + (u i + carry u (L-(i+1))) % 10 at uEmit' in S and 'change R i = (T i + carry T i) % 10 + (T i + carry T (L-(i+1))) % 10 at tEmit' in S, 'Both emissions use SAME actual low/reflected carries and normalized indices.')
check('explicit generic low carry successors', 'change (u i + carry u i) / 10 = 1' in S and 'change (T i + carry T i) / 10 = 0' in S, 'The successor definition is exposed before arithmetic, preventing the earlier carry-index alias failure.')
check('correct parent conditional projections', 'hparent.2.2.2.1 h16' in S and 'hparent.2.2.2.2 h17' in S, 'Fourth and fifth right-associated parent conjuncts are the Q5=16 and Q5=17 conditional clauses.')
check('same-row incoming eighth call', S.count('ElevenSixFourteenIncomingEighth.actual196_eighth_restriction t d L hd hL hp hu6') == 1, 'Uses supplied d,L with no new canonical witness or age assumption.')
check('actual low carries normalized explicitly', all(x in S for x in ['change (u 5 + carry u 5) / 10 = 1','change (u 6 + carry u 6) / 10 = 1','change (T 6 + carry T 6) / 10 = 0']), 'Current coefficient14 and inherited u6=T6=9 yield the low carries at6 and7.')
check('generic immediately applied at7', S.count('physical_reflected_nine_transport u L 7 hu') == 1 and 'hcU hcT hUL7 hUB7 hTL7 hTB7 (by omega)' in S, 'L>=11 from IncomingEighth supplies7<L; the stronger bound u7<=2 or9 supplies the generic<=3 or9 premise.')
check('three index8 result normalizations', all(x in S for x in ['change carry u (L-8) = 0 at hUB8','change carry T (L-8) = 1 at hTB8','change carry R (L-7) = carry R (L-8) at hRBEq']), 'All final reflected index aliases are normalized before arithmetic.')
check('Q15 sibling remains inherited only', '(Q 5 = 16 ∨ Q 5 = 17 →' in new_result and new_result.count('Q 5 = 15') == 1, 'No unsupported new transport conclusion is asserted on Q5=15.')
clean = re.sub(r'/\-.*?\-/','',S,flags=re.S)
check('no proof placeholders or native evaluation', not re.search(r'\b(sorry|admit|unsafe|native_decide|by_contra)\b',clean) and not re.search(r'^\s*axiom\b',clean,re.M), 'Source-only structural review; no compiler/checker/enumerator is invoked.')
check('no new enumeration primitive', not re.search(r'\b(decide|prefixPredecessors|orbit_compute|native_decide)\b',clean), 'New argument is scalar symbolic transport with existing public APIs.')

findings = [
 {'name':'small coefficient contradiction','result':'If u_i<=3, both actual emitted digits are at most4, so T_i<=8. Its reflected next carry is at most1, contradicting carry T(L-i)=1.'},
 {'name':'nine forces zero upper source bit','result':'For u_i=9, carry u(L-i)=0 and the exact reflected equation force carry u(L-i-1)=0.'},
 {'name':'first emitted nine','result':'The actual low source carry1 gives (9+1)%10+(9+0)%10=9.'},
 {'name':'second emitted nine','result':'T_i=9 and reflected carry1 force its next reflected bit1; T low carry0 yields (9+0)%10+(9+1)%10=9.'},
 {'name':'R reflected bit preserved','result':'For the actual next R bit b<=1, (9+b)/10=b. The two adjacent reflected R carries coincide.'},
 {'name':'forward low carries','result':'The same coefficient/carry pairs yield low successors1 for u and0 for T by the carry recursion.'},
 {'name':'actual index room','result':'The same-row IncomingEighth API gives L>=11 and u7<=2 or9 from the inherited u6=9. Thus the generic i=7 application has all required room.'},
 {'name':'case-specific R value','result':'Q5=16/17 supplies inherited Rback7=0/1. The generic equality transports this exact bit to Rback8=Q5-16; no free bit or replacement witness is introduced.'}
]
review = {'schema':'p196-static-source-api-review-v1','status':'PASS_STATIC_SOURCE_API_FULL2_SAME_ROW_INDEX7_TRANSPORT_NO_NATIVE',
 'reviewer':'support_witness_lean','source_author':'root','source_owner':'LOCAL_FROZEN_AWAITING_ROOT_PUBLICATION','module':MODULE,
 'source':source_pin,'audit':audit_pin,'metadata':pin(P/'ENDPOINTS.json'),'provenance':pin(P/'PROVENANCE.json'),
 'checks':checks,'check_count':len(checks),'mathematical_findings':findings,'mathematical_check_count':len(findings),
 'parents':[
  {'module':'ElevenSixFourteenIncomingEighth','source':pin(ROOT/'incoming_eighth/ElevenSixFourteenIncomingEighth.lean.txt'),'review':pin(ROOT/'incoming_eighth/root_source_review.json'),'source_owner':'81b36114ec67df8a011b101e999b6a3efaa731c5','native_acceptance':None},
  {'module':'ElevenSixFourteenFutureSeventhCuts','source':pin(ROOT/'future_seventh_cuts/ElevenSixFourteenFutureSeventhCuts.lean.txt'),'review':pin(ROOT/'future_seventh_cuts/support_source_review.json'),'source_owner':'81b36114ec67df8a011b101e999b6a3efaa731c5','native_acceptance':None},
  {'module':'ElevenSixFourteenSixthCoupling','source':pin(ROOT/'six_fourteen_sixth_r1/ElevenSixFourteenSixthCoupling.r1.lean.txt'),'role':'transitively available public API; repaired source R1 reviewed, no acceptance inferred'},
  {'module':'P196.Foundations.LychrelDigitSums','source':pin(ROOT/'r5_review_dependencies/LychrelDigitSums.lean.txt'),'role':'accepted fixed API source; no reproof or native intake'}],
 'source_edits_requested':[],'native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'ref_mutations':0,
 'scope_limit':'Static source/API/full-type review only. Both direct parents and this target remain native-pending. No overall196 or future-case closure is claimed.'}
out=P/'support_source_review.json';out.write_text(json.dumps(review,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':review['status'],'checks':len(checks),'mathematical_checks':len(findings),'review':pin(out)}))
