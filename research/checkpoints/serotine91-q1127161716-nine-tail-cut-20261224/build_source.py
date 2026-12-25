from pathlib import Path
import json, hashlib, re
HERE=Path(__file__).resolve().parent
MODULE='P196.Direct196Nongrowth.Q1127161716NineTailCut'
PHYSICAL='growth_two_nongrowths_nine_tail_cut'
NUMERIC='numeric_fourth_palindrome_tail_cut'
prior=(HERE.parent/'q17_zero_zero/revisions/r1/Q1127161717ZeroZeroObstruction.r1.lean.txt').read_text()
src=prior.split('theorem growth_two_nongrowths_zero_zero_force_large',1)[0]
src=src.replace('Q1127161717ZeroZeroObstruction','Q1127161716NineTailCut')
a=src.index('/-!');b=src.index('-/',a)+2
src=src[:a]+'''/-!
Exact SAME-row nine-tail restriction for prefix[11,2,7,16,17,16,9,9,9,9].
The outer coefficient after G/NG/NG is9. If its whole row is small,
actual reflected cuts force coefficient10 into{0,1,2,4,9} with correlated
next carries. No native acceptance is claimed by this source.
-/'''+src[b:]
src+='''private theorem nine_back_same (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hv : q i = 9) :
    carry q (L-i) = carry q (L-(i+1)) := by
  have hb := carry_bounded q L hq.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have he := back_equation q L i hq hi
  rw [hv] at he
  by_cases hz : carry q (L-(i+1)) = 0
  · omega
  · have ho : carry q (L-(i+1)) = 1 := by omega
    omega

'''
src+=(HERE/'parts/tail_scalar.lean.txt').read_text()+'\n'
profile='''carry q (L-6) = 0 ∧ carry s (L+1-7) = 1 ∧ carry t (L+1-7) = 0 ∧
      carry q (L-10) = 0 ∧ carry s (L+1-10) = 1 ∧ carry t (L+1-10) = 0 ∧
      (q 10 = 0 ∨ q 10 = 1 ∨ q 10 = 2 ∨ q 10 = 4 ∨ q 10 = 9) ∧
      (q 10 = 2 → carry s (L+1-11) = 0 ∧ carry t (L+1-11) = 0) ∧
      (q 10 = 4 → carry s (L+1-11) = 1 ∧ carry t (L+1-11) = 0) ∧
      (q 10 = 9 → carry q (L-11) = 0 ∧ carry s (L+1-11) = 1 ∧
        carry t (L+1-11) = 0 ∧ s 10 = 9 ∧ t 10 = 9 ∧ r 10 = 9 ∧
        carry q 11 = 1 ∧ carry s 11 = 0 ∧ carry t 11 = 1)'''
src+='''theorem growth_two_nongrowths_nine_tail_cut
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 11 ≤ L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8,q 9] =
      [11,2,7,16,17,16,9,9,9,9]) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    r 0 = 9 ∧ ((∀ i, i < L+1 → r i ≤ 9) →
      '''+profile+''') := by
  let M := L+1
  let s := nextColumns q L
  let t := nextColumns s M
  let r := nextColumns t M
  have hM : 12 ≤ M := by dsimp [M]; omega
  change carry s M = 0 at hs0
  change carry t M = 0 at ht0
  have wq : nextWidth q L = M := by simp [nextWidth,hg,M]
  have ads : Admissible M s := by
    simpa only [wq] using NormalizationBridge.admissible_next q L hq
  have ws : nextWidth s M = M := by simp [nextWidth,hs0]
  have adt : Admissible M t := by
    simpa only [ws] using NormalizationBridge.admissible_next s M ads
'''
def add(text):
 global src
 src+=text
qvals=[11,2,7,16,17,16,9,9,9,9]
for i,v in enumerate(qvals):
 add(f'''  have qv{i} : q {i} = {v} := by
    have hx := congrArg (fun w : List Nat => w.getD {i} 0) hp
    change q {i} = {v} at hx
    exact hx
''')
def lows(row,vals,start=0):
 if start==0:add(f'  have {row}l0 : carry {row} 0 = 0 := rfl\n')
 for i in range(max(start,1),len(vals)):
  add(f'''  have {row}l{i} : carry {row} {i} = {vals[i]} := by
    change ({row} {i-1} + carry {row} {i-1}) / 10 = {vals[i]}
    simp [{row}v{i-1},{row}l{i-1}]
''')
lows('q',[0,1,0,0,1,1,1,1,1,1,1])
for i in range(1,6):
 bit=0 if qvals[i]<=8 else 1;lemma='small_back_zero' if bit==0 else 'large_back_one'
 add(f'''  have qb{i} : carry q (L-{i}) = {bit} :=
    {lemma} q L {i} hq (by omega) (by rw [qv{i}]; decide)
''')
for i in range(6,10):
 add(f'''  have qb{i}{i+1} : carry q (L-{i}) = carry q (L-{i+1}) :=
    nine_back_same q L {i} hq (by omega) qv{i}
''')
add('''  have qb6le := carry_bounded q L hq.2.2.1 (L-6) (Nat.sub_le L 6)
  have se0 := next_column_overflow_outer q L (by omega) hg
  change s 0 + 10*carry q 1 = q 0+1 at se0
  rw [ql1,qv0] at se0
  have sv0 : s 0 = 2 := by omega
''')
svals=[2,4,9,14,15,15]
for i in range(1,6):
 bp='hg' if i==1 else f'qb{i-1}'
 add(f'''  have se{i} := growth_equation q L {i} hq (by decide) (by omega) hg
  change s {i} + 10*(carry q {i+1}+carry q (L-{i-1})) =
    q {i}+q {i-1}+carry q {i}+carry q (L-{i}) at se{i}
''')
 if i==1:add('  simp only [Nat.sub_zero] at se1\n')
 add(f'''  rw [ql{i+1},{bp},qv{i},qv{i-1},ql{i},qb{i}] at se{i}
  have sv{i} : s {i} = {svals[i]} := by omega
''')
add('''  have se6 := growth_equation q L 6 hq (by decide) (by omega) hg
  change s 6 + 10*(carry q 7+carry q (L-5)) =
    q 6+q 5+carry q 6+carry q (L-6) at se6
  rw [ql7,qb5,qv6,qv5,ql6] at se6
  have sv6Eq : s 6 = 6+carry q (L-6) := by omega
  have sv6le : s 6 ≤ 7 := by omega
  have se7 := growth_equation q L 7 hq (by decide) (by omega) hg
  change s 7 + 10*(carry q 8+carry q (L-6)) =
    q 7+q 6+carry q 7+carry q (L-7) at se7
  rw [ql8,qv7,qv6,ql7,← qb67] at se7
  have sv7Eq : s 7 + 9*carry q (L-6) = 9 := by omega
  have sv7le : s 7 ≤ 9 := by omega
''')
lows('s',[0,0,0,0,1,1,1])
add('''  have sl7 : carry s 7 = 0 := by
    change (s 6+carry s 6)/10 = 0
    rw [sl6]
    omega
  have sl8 : carry s 8 = 0 := by
    change (s 7+carry s 7)/10 = 0
    rw [sl7]
    omega
''')
for i in [1,3,4,5]:
 bit=0 if svals[i]<=8 else 1;lemma='small_back_zero' if bit==0 else 'large_back_one'
 add(f'''  have sb{i} : carry s (M-{i}) = {bit} :=
    {lemma} s M {i} ads (by omega) (by rw [sv{i}]; decide)
''')
add('''  have sb2 : carry s (M-2) = 1 :=
    nine_back_one s M 2 ads (by omega) sv2 sb3
  have sb6 : carry s (M-6) = 0 :=
    small_back_zero s M 6 ads (by omega) (by omega)
''')
tvals=[4,9,9,9,12,11]
for i in range(6):
 cur='hs0' if i==0 else f'sb{i}'
 add(f'''  have te{i} := nongrowth_equation s M {i} ads (by omega) hs0
  change t {i} + 10*(carry s {i+1}+carry s (M-{i})) =
    2*s {i}+carry s {i}+carry s (M-{i+1}) at te{i}
''')
 if i==0:add('  simp only [Nat.sub_zero] at te0\n')
 add(f'''  rw [sl{i+1},{cur},sv{i},sl{i},sb{i+1}] at te{i}
  have tv{i} : t {i} = {tvals[i]} := by omega
''')
lows('t',[0,0,0,0,0,1,1])
add('''  have tb4 : carry t (M-4) = 1 :=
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
  refine ⟨rv0,?_⟩
  intro hsmall
  have small6 : r 6 ≤ 9 := hsmall 6 (by omega)
  have small7 : r 7 ≤ 9 := hsmall 7 (by omega)
  have qb6 : carry q (L-6) = 0 := by
    by_cases hz : carry q (L-6) = 0
    · exact hz
    · have ho : carry q (L-6) = 1 := by omega
      have hs6 : s 6 = 7 := by omega
      have hs7 : s 7 = 0 := by omega
      have hsB7 : carry s (M-7) = 0 :=
        small_back_zero s M 7 ads (by omega) (by rw [hs7]; decide)
      have hsB8le := carry_bounded s M ads.2.2.1 (M-8) (Nat.sub_le M 8)
      have he6 := nongrowth_equation s M 6 ads (by omega) hs0
      change t 6 + 10*(carry s 7+carry s (M-6)) =
        2*s 6+carry s 6+carry s (M-7) at he6
      rw [sl7,sb6,hs6,sl6,hsB7] at he6
      have ht6 : t 6 = 15 := by omega
      have he7 := nongrowth_equation s M 7 ads (by omega) hs0
      change t 7 + 10*(carry s 8+carry s (M-7)) =
        2*s 7+carry s 7+carry s (M-8) at he7
      rw [sl8,hsB7,hs7,sl7] at he7
      have ht7le : t 7 ≤ 1 := by omega
      have htB7 : carry t (M-7) = 0 :=
        small_back_zero t M 7 adt (by omega) (by omega)
      have htB6 : carry t (M-6) = 1 :=
        large_back_one t M 6 adt (by omega) (by rw [ht6]; decide)
      have htL7 : carry t 7 = 1 := by
        change (t 6+carry t 6)/10 = 1
        rw [ht6,tl6]
      have hr6 := nongrowth_equation t M 6 adt (by omega) ht0
      change r 6 + 10*(carry t 7+carry t (M-6)) =
        2*t 6+carry t 6+carry t (M-7) at hr6
      rw [htL7,htB6,ht6,tl6,htB7] at hr6
      omega
  have qb7 : carry q (L-7) = 0 := by omega
  have qb8 : carry q (L-8) = 0 := by omega
  have qb9 : carry q (L-9) = 0 := by omega
  have qb10 : carry q (L-10) = 0 := by omega
  have sv6 : s 6 = 6 := by omega
  have sv7 : s 7 = 9 := by omega
''')
for i in [8,9]:
 add(f'''  have se{i} := growth_equation q L {i} hq (by decide) (by omega) hg
  change s {i} + 10*(carry q {i+1}+carry q (L-{i-1})) =
    q {i}+q {i-1}+carry q {i}+carry q (L-{i}) at se{i}
  rw [ql{i+1},qb{i-1},qv{i},qv{i-1},ql{i},qb{i}] at se{i}
  have sv{i} : s {i} = 9 := by omega
''')
lows('s',[0,0,0,0,1,1,1,0,0,0,0],start=9)
for i in [7,8,9]:
 add(f'''  have sb{i}{i+1} : carry s (M-{i}) = carry s (M-{i+1}) :=
    nine_back_same s M {i} ads (by omega) sv{i}
''')
add('''  have sb7le := carry_bounded s M ads.2.2.1 (M-7) (Nat.sub_le M 7)
  have te6 := nongrowth_equation s M 6 ads (by omega) hs0
  change t 6 + 10*(carry s 7+carry s (M-6)) =
    2*s 6+carry s 6+carry s (M-7) at te6
  rw [sl7,sb6,sv6,sl6] at te6
  have tv6Eq : t 6 = 13+carry s (M-7) := by omega
  have te7 := nongrowth_equation s M 7 ads (by omega) hs0
  change t 7 + 10*(carry s 8+carry s (M-7)) =
    2*s 7+carry s 7+carry s (M-8) at te7
  rw [sl8,sv7,sl7,← sb78] at te7
  have tv7Eq : t 7 + 9*carry s (M-7) = 18 := by omega
  have sb7 : carry s (M-7) = 1 := by
    by_cases ho : carry s (M-7) = 1
    · exact ho
    · have hz : carry s (M-7) = 0 := by omega
      have ht6 : t 6 = 13 := by omega
      have ht7 : t 7 = 18 := by omega
      have htL7 : carry t 7 = 1 := by
        change (t 6+carry t 6)/10 = 1
        rw [ht6,tl6]
      have htL8 : carry t 8 = 1 := by
        change (t 7+carry t 7)/10 = 1
        rw [ht7,htL7]
      have htB7 : carry t (M-7) = 1 :=
        large_back_one t M 7 adt (by omega) (by rw [ht7]; decide)
      have hr7 := nongrowth_equation t M 7 adt (by omega) ht0
      change r 7 + 10*(carry t 8+carry t (M-7)) =
        2*t 7+carry t 7+carry t (M-8) at hr7
      rw [htL8,htB7,ht7,htL7] at hr7
      omega
  have sb8 : carry s (M-8) = 1 := by omega
  have sb9 : carry s (M-9) = 1 := by omega
  have sb10 : carry s (M-10) = 1 := by omega
  have tv6 : t 6 = 14 := by omega
  have tv7 : t 7 = 9 := by omega
  have tl7 : carry t 7 = 1 := by
    change (t 6+carry t 6)/10 = 1
    rw [tv6,tl6]
  have tb6 : carry t (M-6) = 1 :=
    large_back_one t M 6 adt (by omega) (by rw [tv6]; decide)
  have re6 := nongrowth_equation t M 6 adt (by omega) ht0
  change r 6 + 10*(carry t 7+carry t (M-6)) =
    2*t 6+carry t 6+carry t (M-7) at re6
  rw [tl7,tb6,tv6,tl6] at re6
  have tb7 : carry t (M-7) = 0 := by omega
''')
for i in [8,9]:
 add(f'''  have te{i} := nongrowth_equation s M {i} ads (by omega) hs0
  change t {i} + 10*(carry s {i+1}+carry s (M-{i})) =
    2*s {i}+carry s {i}+carry s (M-{i+1}) at te{i}
  rw [sl{i+1},sb{i},sv{i},sl{i},sb{i+1}] at te{i}
  have tv{i} : t {i} = 9 := by omega
''')
for i in [7,8,9]:
 add(f'''  have tb{i}{i+1} : carry t (M-{i}) = carry t (M-{i+1}) :=
    nine_back_same t M {i} adt (by omega) tv{i}
  have tb{i+1} : carry t (M-{i+1}) = 0 := by omega
''')
lows('t',[0,0,0,0,0,1,1,1,1,1,1],start=8)
add('''  have etaBound := carry_bounded q L hq.2.2.1 (L-11) (Nat.sub_le L 11)
  have betaBound := carry_bounded s M ads.2.2.1 (M-11) (Nat.sub_le M 11)
  have gammaBound := carry_bounded t M adt.2.2.1 (M-11) (Nat.sub_le M 11)
  have qBound := hq.2.2.1 10 (by omega)
  have sBound := ads.2.2.1 10 (by omega)
  have tBound := adt.2.2.1 10 (by omega)
  have qBack10 := back_equation q L 10 hq (by omega)
  change carry q (L-10) = (q 10+carry q (L-11))/10 at qBack10
  rw [qb10] at qBack10
  have qLow11 : carry q 11 = (q 10+1)/10 := by
    change (q 10+carry q 10)/10 = (q 10+1)/10
    rw [ql10]
  have se10 := growth_equation q L 10 hq (by decide) (by omega) hg
  change s 10 + 10*(carry q 11+carry q (L-9)) =
    q 10+q 9+carry q 10+carry q (L-10) at se10
  rw [qb9,qv9,ql10,qb10] at se10
  have sBalance : s 10+10*carry q 11 = q 10+10 := by omega
  have sBack10 := back_equation s M 10 ads (by omega)
  change carry s (M-10) = (s 10+carry s (M-11))/10 at sBack10
  rw [sb10] at sBack10
  have sLow11 : carry s 11 = s 10/10 := by
    change (s 10+carry s 10)/10 = s 10/10
    rw [sl10,Nat.add_zero]
  have te10 := nongrowth_equation s M 10 ads (by omega) hs0
  change t 10+10*(carry s 11+carry s (M-10)) =
    2*s 10+carry s 10+carry s (M-11) at te10
  rw [sb10,sl10] at te10
  have tBalance : t 10+10*(carry s 11+1) =
      2*s 10+carry s (M-11) := by omega
  have tBack10 := back_equation t M 10 adt (by omega)
  change carry t (M-10) = (t 10+carry t (M-11))/10 at tBack10
  rw [tb10] at tBack10
  have tLow11 : carry t 11 = (t 10+1)/10 := by
    change (t 10+carry t 10)/10 = (t 10+1)/10
    rw [tl10]
  have re10 := nongrowth_equation t M 10 adt (by omega) ht0
  change r 10+10*(carry t 11+carry t (M-10)) =
    2*t 10+carry t 10+carry t (M-11) at re10
  rw [tb10,tl10] at re10
  have rBalance : r 10+10*carry t 11 =
      2*t 10+1+carry t (M-11) := by omega
  have cut := tail_scalar (q 10) (carry q (L-11)) (carry s (M-11))
    (carry t (M-11)) (carry q 11) (s 10) (carry s 11)
    (t 10) (carry t 11) (r 10) etaBound betaBound gammaBound
    qBound sBound tBound qBack10 qLow11 sBalance sBack10 sLow11
    tBalance tBack10 tLow11 rBalance (hsmall 10 (by omega))
  exact ⟨qb6,sb7,tb7,qb10,sb10,tb10,cut.1,cut.2.1,cut.2.2.1,cut.2.2.2⟩

''')
add('''theorem numeric_fourth_palindrome_tail_cut
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (hL : 11 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (hs0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5,
      columnSum d L 6,columnSum d L 7,columnSum d L 8,columnSum d L 9] =
      [11,2,7,16,17,16,9,9,9,9])
    (hpal : Palindrome (orbit n 4)) :
    let q := columnSum d L
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    r 0 = 9 ∧ (∀ i, i < L+1 → r i ≤ 9) ∧
      '''+profile+''' := by
  let q := columnSum d L
  let s := nextColumns q L
  let t := nextColumns s (L+1)
  let r := nextColumns t (L+1)
  change carry q L = 1 at hg
  change carry s (L+1) = 0 at hs0
  change carry t (L+1) = 0 at ht0
  have hq : Admissible L q := NormalizationBridge.canonical_admissible n d L hd
  have hphysical := growth_two_nongrowths_nine_tail_cut q L hq hL hg hs0 ht0 hp
''')
accepted=(HERE.parent/'q1127161714_r2/Q1127161714FourStepObstruction.r2.lean.txt').read_text()
adapter=accepted.split('theorem numeric_fourth_not_palindrome',1)[1]
add(adapter[adapter.index('  have wq :'):adapter.index('  intro hpal')])
add('''  change Palindrome (step (orbit n 3)) at hpal
  have hpalValue : Palindrome (step (value e (L+1))) := by
    rw [he.2.2.2]
    exact hpal
  have hcriterion :=
    (step_palindrome_iff e (L+1) he.1 he.2.1 he.2.2.1).mp hpalValue
  have hsmall : ∀ i, i < L+1 → r i ≤ 9 := by
    rcases hcriterion with hordinary | hexceptional
    · intro i hi
      have hb := hordinary i hi
      rw [hr i hi] at hb
      exact hb
    · have houter := hexceptional.1
      rw [hr 0 (by omega),hphysical.1] at houter
      omega
  exact ⟨hphysical.1,hsmall,hphysical.2 hsmall⟩

#print axioms growth_two_nongrowths_nine_tail_cut
#print axioms numeric_fourth_palindrome_tail_cut
end P196.Direct196Nongrowth.Q1127161716NineTailCut
''')
endpoints=[MODULE+'.'+PHYSICAL,MODULE+'.'+NUMERIC]
examples=[]
for name in [PHYSICAL,NUMERIC]:
 header=src.split('theorem '+name,1)[1].split(' := by',1)[0]
 args='q L hq hL hg hs0 ht0 hp' if name==PHYSICAL else 'n d L hd hL hg hs0 ht0 hp hpal'
 examples.append('example'+header+' :=\n  '+MODULE+'.'+name+' '+args+'\n')
audit_header='import '+MODULE+'\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
audit=audit_header+'\n\n'.join(x.rstrip() for x in examples)+'\n\n'+'\n'.join('#print axioms '+e for e in endpoints)+'\n'
meta={'module':MODULE,'endpoints':endpoints,'type_examples':examples,'audit_header':audit_header,'audit_layout':'batched'}
files={'Q1127161716NineTailCut.lean.txt':src,'ImportedAudit.lean.txt':audit,'ENDPOINTS.json':json.dumps(meta,indent=2,ensure_ascii=False)+'\n'}
for name,body in files.items():(HERE/name).write_text(body)
pins={n:{'bytes':len(b.encode()),'sha256':hashlib.sha256(b.encode()).hexdigest()} for n,b in files.items()}
checks={'sole_foundation_import':re.findall(r'^import (.+)$',src,re.M)==['P196.Foundations.LychrelDigitSums'],'two_public_endpoints':len(re.findall(r'^theorem ',src,re.M))==2,'no_holes_or_unjustified_axioms':not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b',src),'exact_prefix_ten':'[11,2,7,16,17,16,9,9,9,9]' in src,'full_types':all(e.strip() in audit for e in examples),'exact_scalar_source':(HERE/'parts/tail_scalar.lean.txt').read_text() in src,'same_accepted_numeric_adapter':adapter[adapter.index('  have wq :'):adapter.index('  intro hpal')] in src,'no_new_orbit_evaluation':'native_decide' not in src}
assert all(checks.values()),checks
prov={'status':'SOURCE_ONLY_UNCOMPILED','module':MODULE,'coordination':{'issue':481,'comment':8045185534,'serotine_query':8013,'fresh_issue_windows':[9,13],'exact_default_branch_search':'Q1127161716: no match'},'scope':'SAME prefix10 with actual G/NG/NG: outer9; all-small implies actual reflected cuts and coefficient10 in{0,1,2,4,9}, including complete next-cut correlations. SAME canonical fourth palindrome supplies all-small via accepted criterion.','accepted_foundation':{'carrier':'14af1030b46be34fa35823937e2e884699071665','sha256':'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'},'pins':pins,'native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'actual_u10_five_attachment':'Separate pending source obligation; no actual196 claim from generic premises alone.'}
(HERE/'PROVENANCE.json').write_text(json.dumps(prov,indent=2,ensure_ascii=False)+'\n')
(HERE/'STATIC_CHECKS.json').write_text(json.dumps({'status':'PASS_AUTHOR_SOURCE_ONLY','checks':checks,'pins':pins},indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'pins':pins,'checks':checks},indent=2))
