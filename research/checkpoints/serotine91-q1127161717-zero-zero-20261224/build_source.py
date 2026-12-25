from pathlib import Path
import json, hashlib, re
HERE = Path(__file__).resolve().parent
MODULE = 'P196.Direct196Nongrowth.Q1127161717ZeroZeroObstruction'
NAME = 'growth_two_nongrowths_zero_zero_force_large'
qvals = [11,2,7,16,17,17,0,0]
qlows = [0,1,0,0,1,1,1,0,0]
svals = [2,4,9,14,15,16,8,0]
slows = [0,0,0,0,1,1,1,0,0]
tvals = [4,9,9,9,12,13,17]
tlows = [0,0,0,0,0,1,1,1]
src = '''import P196.Foundations.LychrelDigitSums

/-!
SAME-row finite obstruction for prefix [11,2,7,16,17,17,0,0].
An actual growth followed by two nongrowths forces outer coefficient9
and coefficient6=15 in the third successor. The fourth numeric successor
cannot be palindromic. Source only until original strict verification.
-/
namespace P196.Direct196Nongrowth.Q1127161717ZeroZeroObstruction
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem small_back_zero (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hv : q i ≤ 8) :
    carry q (L-i) = 0 := by
  have hb := carry_bounded q L hq.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have he := back_equation q L i hq hi
  omega

private theorem large_back_one (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hv : 10 ≤ q i) :
    carry q (L-i) = 1 := by
  have hvhi := hq.2.2.1 i hi
  have hb := carry_bounded q L hq.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have he := back_equation q L i hq hi
  omega

private theorem nine_back_one (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hv : q i = 9)
    (hb : carry q (L-(i+1)) = 1) : carry q (L-i) = 1 := by
  have he := back_equation q L i hq hi
  simpa only [hv,hb] using he

private theorem growth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hg : carry q L = 1) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-(i-1))) =
      q i+q (i-1)+carry q i+carry q (L-i) := by
  have he := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hg
  have hind : L-i+1 = L-(i-1) := by omega
  simpa only [hind] using he

private theorem nongrowth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hg : carry q L = 0) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-i)) =
      2*q i+carry q i+carry q (L-(i+1)) := by
  have he := next_column_no_overflow q L i hi hq.2.2.2.1 hg
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

theorem growth_two_nongrowths_zero_zero_force_large
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 8 ≤ L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7] = [11,2,7,16,17,17,0,0]) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    r 0 = 9 ∧ r 6 = 15 := by
  let M := L+1
  let s := nextColumns q L
  let t := nextColumns s M
  let r := nextColumns t M
  have hM : 9 ≤ M := by dsimp [M]; omega
  change carry s M = 0 at hs0
  change carry t M = 0 at ht0
  change r 0 = 9 ∧ r 6 = 15
  have wq : nextWidth q L = M := by simp [nextWidth,hg,M]
  have ads : Admissible M s := by
    simpa only [wq] using NormalizationBridge.admissible_next q L hq
  have ws : nextWidth s M = M := by simp [nextWidth,hs0]
  have adt : Admissible M t := by
    simpa only [ws] using NormalizationBridge.admissible_next s M ads
'''
def add(text):
    global src
    src += text
for i,v in enumerate(qvals):
    add(f'''  have qv{i} : q {i} = {v} := by
    have hx := congrArg (fun w : List Nat => w.getD {i} 0) hp
    change q {i} = {v} at hx
    exact hx
''')
def low_carries(row, values):
    add(f'  have {row}l0 : carry {row} 0 = 0 := rfl\n')
    for i in range(1,len(values)):
        add(f'''  have {row}l{i} : carry {row} {i} = {values[i]} := by
    change ({row} {i-1} + carry {row} {i-1}) / 10 = {values[i]}
    simp [{row}v{i-1},{row}l{i-1}]
''')
low_carries('q',qlows)
for i in [1,2,3,4,5,6,7]:
    bit = 0 if qvals[i] <= 8 else 1
    lemma = 'small_back_zero' if bit == 0 else 'large_back_one'
    add(f'''  have qb{i} : carry q (L-{i}) = {bit} :=
    {lemma} q L {i} hq (by omega) (by rw [qv{i}]; decide)
''')
add('''  have se0 := next_column_overflow_outer q L (by omega) hg
  change s 0 + 10*carry q 1 = q 0+1 at se0
  rw [ql1,qv0] at se0
  have sv0 : s 0 = 2 := by omega
''')
for i in range(1,8):
    bp = 'hg' if i == 1 else f'qb{i-1}'
    add(f'''  have se{i} := growth_equation q L {i} hq (by decide) (by omega) hg
  change s {i} + 10*(carry q {i+1}+carry q (L-{i-1})) =
    q {i}+q {i-1}+carry q {i}+carry q (L-{i}) at se{i}
  simp only [Nat.sub_zero] at se{i}
  rw [ql{i+1},{bp},qv{i},qv{i-1},ql{i},qb{i}] at se{i}
  have sv{i} : s {i} = {svals[i]} := by omega
''')
low_carries('s',slows)
for i in [1,3,4,5,6,7]:
    bit = 0 if svals[i] <= 8 else 1
    lemma = 'small_back_zero' if bit == 0 else 'large_back_one'
    add(f'''  have sb{i} : carry s (M-{i}) = {bit} :=
    {lemma} s M {i} ads (by omega) (by rw [sv{i}]; decide)
''')
add('''  have sb2 : carry s (M-2) = 1 :=
    nine_back_one s M 2 ads (by omega) sv2 sb3
  have sb8le := carry_bounded s M ads.2.2.1 (M-8) (Nat.sub_le M 8)
''')
for i in range(8):
    current = 'hs0' if i == 0 else f'sb{i}'
    subs = [f'sl{i+1}',current,f'sv{i}',f'sl{i}']
    if i < 7:
        subs.append(f'sb{i+1}')
    add(f'''  have te{i} := nongrowth_equation s M {i} ads (by omega) hs0
  change t {i} + 10*(carry s {i+1}+carry s (M-{i})) =
    2*s {i}+carry s {i}+carry s (M-{i+1}) at te{i}
  simp only [Nat.sub_zero] at te{i}
  rw [{','.join(subs)}] at te{i}
''')
    if i < 7:
        add(f'  have tv{i} : t {i} = {tvals[i]} := by omega\n')
    else:
        add('  have tv7le : t 7 ≤ 1 := by omega\n')
low_carries('t',tlows)
add('''  have tb7 : carry t (M-7) = 0 :=
    small_back_zero t M 7 adt (by omega) (by omega)
  have tb6 : carry t (M-6) = 1 :=
    large_back_one t M 6 adt (by omega) (by rw [tv6]; decide)
  have tb4 : carry t (M-4) = 1 :=
    large_back_one t M 4 adt (by omega) (by rw [tv4]; decide)
  have tb3 : carry t (M-3) = 1 :=
    nine_back_one t M 3 adt (by omega) tv3 tb4
  have tb2 : carry t (M-2) = 1 :=
    nine_back_one t M 2 adt (by omega) tv2 tb3
  have tb1 : carry t (M-1) = 1 :=
    nine_back_one t M 1 adt (by omega) tv1 tb2
  have re0 := nongrowth_equation t M 0 adt (by omega) ht0
  change r 0 + 10*(carry t 1+carry t (M-0)) =
    2*t 0+carry t 0+carry t (M-1) at re0
  simp only [Nat.sub_zero] at re0
  rw [tl1,ht0,tv0,tl0,tb1] at re0
  have rv0 : r 0 = 9 := by omega
  have re6 := nongrowth_equation t M 6 adt (by omega) ht0
  change r 6 + 10*(carry t 7+carry t (M-6)) =
    2*t 6+carry t 6+carry t (M-7) at re6
  rw [tl7,tb6,tv6,tl6,tb7] at re6
  exact ⟨rv0,by omega⟩

''')
prior = (HERE.parent/'q1127161714_r2/Q1127161714FourStepObstruction.r2.lean.txt').read_text()
numeric = 'theorem numeric_fourth_not_palindrome'+prior.split('theorem numeric_fourth_not_palindrome',1)[1]
numeric = numeric.replace('6 ≤ L','8 ≤ L').replace('growth_two_nongrowths_force_late_large',NAME)
numeric = numeric.replace('columnSum d L 3,columnSum d L 4,columnSum d L 5] = [11,2,7,16,17,14]',
    'columnSum d L 3,columnSum d L 4,columnSum d L 5,\n      columnSum d L 6,columnSum d L 7] = [11,2,7,16,17,17,0,0]')
start = numeric.index('  change [r 0,')
end = numeric.index('  have wq :',start)
numeric = numeric[:start]+'''  change r 0 = 9 ∧ r 6 = 15 at hphysical
  have rz : r 0 = 9 := hphysical.1
'''+numeric[end:]
numeric = numeric.replace('hsmall5','hsmall6').replace('hsmall 5','hsmall 6').replace('hr 5','hr 6').replace('hphysical.2.1','hphysical.2')
numeric = numeric.replace('Q1127161714FourStepObstruction','Q1127161717ZeroZeroObstruction')
src += numeric
endpoints = [MODULE+'.'+NAME,MODULE+'.numeric_fourth_not_palindrome']
examples = []
for name in [NAME,'numeric_fourth_not_palindrome']:
    header = src.split('theorem '+name,1)[1].split(' := by',1)[0]
    args = 'q L hq hL hg hs0 ht0 hp' if name == NAME else 'n d L hd hL hg hs0 ht0 hp'
    examples.append('example'+header+' :=\n  '+MODULE+'.'+name+' '+args+'\n')
audit_header = 'import '+MODULE+'\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
audit = audit_header+'\n\n'.join(x.rstrip() for x in examples)+'\n\n'+'\n'.join('#print axioms '+e for e in endpoints)+'\n'
meta = {'module':MODULE,'endpoints':endpoints,'type_examples':examples,'audit_header':audit_header,'audit_layout':'batched'}
files = {'Q1127161717ZeroZeroObstruction.lean.txt':src,'ImportedAudit.lean.txt':audit,'ENDPOINTS.json':json.dumps(meta,indent=2,ensure_ascii=False)+'\n'}
for name,body in files.items():
    (HERE/name).write_text(body)
pins = {name:{'bytes':len(body.encode()),'sha256':hashlib.sha256(body.encode()).hexdigest()} for name,body in files.items()}
checks = {
 'sole_foundation_import':re.findall(r'^import (.+)$',src,re.M)==['P196.Foundations.LychrelDigitSums'],
 'full_two_public_endpoints':len(re.findall(r'^theorem ',src,re.M))==2,
 'no_holes_or_unjustified_axioms':not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b',src),
 'exact_prefix_eight':src.count('[11,2,7,16,17,17,0,0]')>=2,
 'exact_both_outputs':'r 0 = 9 ∧ r 6 = 15' in src,
 'same_original_numeric_representation':'iterPairs_representation n d q L 3 hd (fun _ _ => rfl)' in src,
 'same_accepted_palindrome_criterion':'step_palindrome_iff e (L+1)' in src,
 'all_full_types_in_audit':all(x.strip() in audit for x in examples),
 'only_three_clock_hypotheses':src.count('(hg : carry (columnSum d L) L = 1)')==1,
}
assert all(checks.values()), checks
provenance = {'status':'SOURCE_ONLY_UNCOMPILED','module':MODULE,'coordination':{'issue':481,'comment':8045185534,'serotine':7962},'scope':'SAME admissible prefix[11,2,7,16,17,17,0,0], width>=8 and actual G/NG/NG implies third paired successor outer9 and coefficient6=15; SAME canonical numeric fourth successor is not a palindrome.','accepted_foundation':{'carrier':'14af1030b46be34fa35823937e2e884699071665','sha256':'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'},'numeric_adapter_basis':{'accepted_q14_carrier':'203eae5422314b8267bc4c6931d6b1b6d7dec462','only_changes':'prefix8, physical output pair, contradiction index6; SAME representation and palindrome criterion reused'},'pins':pins,'native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'actual196_attachment_owner':'support_witness_lean','actual196_attachment_status':'SOURCE_PENDING'}
(HERE/'PROVENANCE.json').write_text(json.dumps(provenance,indent=2,ensure_ascii=False)+'\n')
(HERE/'STATIC_CHECKS.json').write_text(json.dumps({'status':'PASS_AUTHOR_SOURCE_ONLY','checks':checks,'pins':pins},indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'pins':pins,'checks':checks},indent=2))
