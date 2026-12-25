from pathlib import Path
import hashlib
import itertools
import json
import re

BASE=Path('/workspace/scratch/f86b97150128/root_eight_ninth42_review_0001/packet')
OUT=Path('/home/agent/uniform_eight49_next_source_0001/packet')
old=(BASE/'prior/OuterElevenTenNinthEightEighthContinuation.lean.txt').read_text()
ten=(BASE/'draft/OuterElevenTenEighthNinthCompatibility.lean.txt').read_text()
MODULE='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext'
ENDPOINT='actual196_0001000_ten_eight_four_nine_next'

def ident(v):
 if isinstance(v,str):v=v.encode()
 return {'bytes':len(v),'sha256':hashlib.sha256(v).hexdigest(),
         'git_blob':hashlib.sha1(b'blob '+str(len(v)).encode()+b'\0'+v).hexdigest(),'mode':'100644'}
def save(name,text):
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text)
def jsave(name,obj):save(name,json.dumps(obj,ensure_ascii=False,indent=2)+'\n')
def decl(text,name):
 m=re.search(r'^private (?:structure|theorem|def|abbrev) '+re.escape(name)+r'\b',text,re.M)
 assert m,name
 e=re.search(r'^(?:private )?(?:structure|theorem|def|abbrev) ',text[m.end():],re.M)
 return text[m.start():m.end()+e.start() if e else len(text)].rstrip()+'\n\n'

reused=[]
def use(text,name,origin):
 s=decl(text,name);reused.append({'name':name,'origin':origin,**ident(s)});return s

head=f'''import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

/-! SOURCE_ONLY_UNCOMPILED.
Only the SAME original actual196 Ten branch U4=9,U5=8,U7=4,U8=9.
The accepted EightContinuation supplies the SAME growing A -> P -> U history.
This module derives P8=8, A8 in {{6,15}}, and 5<=P9<=16 from those actual edges.
The SAME P -> U edge also couples every surviving U9 value to P9 and its cut bit.
The original six future transitions and t+7 palindrome then constrain U9 and
Q9 jointly. No finite-prefix realization or new public premise is asserted.
The prior31 and Eight42 packets remain preserved, source-only, and unimported.
-/
namespace {MODULE}

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

'''
model=''.join(use(ten,n,'e38454022a8ffc08819593ca56689a5f80ebeb09') for n in
 ['Ten','ten_ext','readTen','seedTen','lowTen','highTen','ngTen','gTen','SmallTen'])
# seedTen's declaration is followed by grandSeed in the original; only selected
# declarations are copied, never the original finite tables.
support='''private abbrev FourNineNext (z : Nat) (q : Ten) : Prop :=
  (q.c6 = 9 ∧ q.c7 = 9 ∧ q.c8 = 9 ∧
    (((z = 9 ∨ z = 14 ∨ z = 17) ∧ q.c9 = 9) ∨
     (z = 16 ∧ (q.c9 = 9 ∨ q.c9 = 10 ∨ q.c9 = 11 ∨ q.c9 = 14 ∨ q.c9 = 15 ∨ q.c9 = 16)))) ∨
  (q.c6 = 10 ∧ q.c7 = 0 ∧ q.c8 = 0 ∧
    (((z = 9 ∨ z = 14) ∧ q.c9 = 0) ∨
     (z = 17 ∧ (q.c9 = 0 ∨ q.c9 = 1 ∨ q.c9 = 2 ∨ q.c9 = 4)) ∨
     (z = 18 ∧ (q.c9 = 5 ∨ q.c9 = 6 ∨ q.c9 = 7 ∨ q.c9 = 9 ∨ q.c9 = 10 ∨ q.c9 = 11))))

private def fourNineTest (z : Nat) (q : Ten) : Bool :=
  (decide (q.c6 = 9) && decide (q.c7 = 9) && decide (q.c8 = 9) &&
    (((decide (z = 9) || decide (z = 14) || decide (z = 17)) && decide (q.c9 = 9)) ||
     (decide (z = 16) && (decide (q.c9 = 9) || decide (q.c9 = 10) || decide (q.c9 = 11) ||
       decide (q.c9 = 14) || decide (q.c9 = 15) || decide (q.c9 = 16))))) ||
  (decide (q.c6 = 10) && decide (q.c7 = 0) && decide (q.c8 = 0) &&
    (((decide (z = 9) || decide (z = 14)) && decide (q.c9 = 0)) ||
     (decide (z = 17) && (decide (q.c9 = 0) || decide (q.c9 = 1) || decide (q.c9 = 2) || decide (q.c9 = 4))) ||
     (decide (z = 18) && (decide (q.c9 = 5) || decide (q.c9 = 6) || decide (q.c9 = 7) ||
       decide (q.c9 = 9) || decide (q.c9 = 10) || decide (q.c9 = 11)))))

private def smallTenTest (p : Ten) : Bool :=
  decide (p.c0 ≤ 9) && decide (p.c1 ≤ 9) && decide (p.c2 ≤ 9) &&
  decide (p.c3 ≤ 9) && decide (p.c4 ≤ 9) && decide (p.c5 ≤ 9) &&
  decide (p.c6 ≤ 9) && decide (p.c7 ≤ 9) && decide (p.c8 ≤ 9) && decide (p.c9 ≤ 9)

private theorem smallTenTest_iff (p : Ten) :
    smallTenTest p = true ↔ SmallTen p := by
  simp only [smallTenTest, SmallTen, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem fourNineTest_iff (z : Nat) (q : Ten) :
    fourNineTest z q = true ↔ FourNineNext z q := by
  simp only [fourNineTest, FourNineNext, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, and_assoc, or_assoc]

private def qModel (z a b c : Nat) : Ten :=
  ngTen (ngTen (ngTen (seedTen 4 9 z) a) b) c

private def terminalModel (z a b c d e f : Nat) : Ten :=
  ngTen (ngTen (gTen (qModel z a b c) d) e) f

private def nextCheck (z : Nat) (q terminal : Ten) : Bool :=
  !smallTenTest terminal || fourNineTest z q

private theorem nextCheck_sound (z : Nat) (q terminal : Ten)
    (h : nextCheck z q terminal = true) (hs : SmallTen terminal) :
    FourNineNext z q := by
  have hb : smallTenTest terminal = true := (smallTenTest_iff terminal).mpr hs
  apply (fourNineTest_iff z q).mp
  simpa only [nextCheck, hb, Bool.not_true, Bool.false_or] using h

'''
def checkexpr(z):
 return f'nextCheck ({z}) (qModel ({z}) a.val b.val c.val)\n        (terminalModel ({z}) a.val b.val c.val d.val e.val f.val) = true'
rows=[]
for z in range(19):
 rows.append(f'''private theorem next_row_{z} :
    ∀ (a b c d e f : Fin 2),
      {checkexpr(str(z))} := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

''')
assembly=f'''private theorem finite_next_checked :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      {checkexpr('z.val')} := by
  exact '''
for z in range(19):
 assembly+=f'''(Fin.cases (motive := fun i : Fin {19-z} => ∀ (a b c d e f : Fin 2),
      {checkexpr(f'i.val + {z}')})
    next_row_{z}
    '''
assembly+='(fun i : Fin 0 => Fin.elim0 i)'+')'*19+'\n\n'
finite='''private theorem finite_next (z : Fin 19) (a b c d e f : Fin 2)
    (hs : SmallTen (terminalModel z.val a.val b.val c.val d.val e.val f.val)) :
    FourNineNext z.val (qModel z.val a.val b.val c.val) := by
  exact nextCheck_sound z.val _ _ (finite_next_checked z a b c d e f) hs

'''
physical=''.join(use(ten,n,'e38454022a8ffc08819593ca56689a5f80ebeb09') for n in
 ['lowTen_actual','highTen_actual','ngTen_actual','gTen_actual'])
physical+=''.join(use(old,n,'57d61d9d688d08fa6fc237f01ba82e4919822b03') for n in
 ['first_eight_coordinates','grand_width_fifteen'])

incoming='''private theorem delayed_eleven_bound (b : Nat) (hb : b ≤ 1) :
    (11 + b) % 10 ≤ 2 := by
  omega

private theorem incoming_nine_from_one (p b : Nat) (hp : p ≤ 11) (hb : b ≤ 1)
    (he : 9 = p % 10 + (1 + (p + b) / 10) % 10) : p = 8 := by
  have hl : p / 10 = 0 ∨ p / 10 = 1 := by omega
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh <;> omega

private theorem incoming_eight_from_eleven (a b : Nat) (ha : a ≤ 18) (hb : b ≤ 1)
    (he : 8 = (a + 1) % 10 + (11 + (a + b) / 10) % 10) :
    a = 6 ∨ a = 15 := by
  have hl : (a + 1) / 10 = 0 ∨ (a + 1) / 10 = 1 := by omega
  have hh : (a + b) / 10 = 0 ∨ (a + b) / 10 = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh <;> omega

private theorem delayed_six_fifteen (a b : Nat) (ha : a = 6 ∨ a = 15) (hb : b ≤ 1) :
    5 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 7 := by
  rcases ha with rfl | rfl <;> omega

private theorem incoming_ninth_coupling (p b z : Nat)
    (hp0 : 5 ≤ p) (hp1 : p ≤ 16) (hb : b ≤ 1)
    (he : z = p % 10 + (8 + (p + b) / 10) % 10) :
    (z = 9 → p = 10) ∧ (z = 14 → p = 6 ∨ p = 15) ∧
    (z = 16 → p = 8) ∧ (z = 17 → p = 9 ∧ b = 0) ∧
    (z = 18 → p = 9 ∧ b = 1) := by
  have hl : p / 10 = 0 ∨ p / 10 = 1 := by omega
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro hz
  all_goals rcases hl with hl | hl
  all_goals rcases hh with hh | hh
  all_goals omega

/-- Only the supplied SAME canonical A -> P -> U growing edges are used. -/
private theorem incoming_four_nine
    (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 15 ≤ V) (hWV : W = V + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hA0 : A 0 = 9) (hA1 : A 1 = 16) (hA2 : A 2 = 11) (hA3 : A 3 = 9)
    (hA4 : A 4 = 7) (hA5 : A 5 = 2) (hA6 : A 6 = 9) (hA7 : A 7 = 11)
    (hP0 : P 0 = 10) (hP1 : P 1 = 6) (hP2 : P 2 = 9) (hP3 : P 3 = 1)
    (hP4 : P 4 = 17) (hP5 : P 5 = 9) (hP6 : P 6 = 12) (hP7 : P 7 = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hU8 : U 8 = 9) :
    (A 8 = 6 ∨ A 8 = 15) ∧ P 8 = 8 ∧ 5 ≤ P 9 ∧ P 9 ≤ 16 ∧
    (U 9 = 9 → P 9 = 10) ∧ (U 9 = 14 → P 9 = 6 ∨ P 9 = 15) ∧
    (U 9 = 16 → P 9 = 8) ∧ (U 9 = 17 → P 9 = 9 ∧ carry P (W - 10) = 0) ∧
    (U 9 = 18 → P 9 = 9 ∧ carry P (W - 10) = 1) := by
  have hi7A : 7 < V := by omega
  have hi8A : 8 < V := by omega
  have hi9A : 9 < V := by omega
  have hi7P : 7 < W := by omega
  have hi8P : 8 < W := by omega
  have hi9P : 9 < W := by omega
  have hALow8 : carry A 8 = 1 := by
    simpa only [carry, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7]
  have hPLow8 : carry P 8 = 0 := by
    simpa only [carry, hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7]
  have hABit8 : carry A (V - 8) ≤ 1 :=
    carry_bounded A V hA.2.2.1 (V - 8) (Nat.sub_le V 8)
  have hABit9 : carry A (V - 9) ≤ 1 :=
    carry_bounded A V hA.2.2.1 (V - 9) (Nat.sub_le V 9)
  have hPBit9 : carry P (W - 9) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 9) (Nat.sub_le W 9)
  have hADelay7 : extended A V (V - 8) = (11 + carry A (V - 8)) % 10 := by
    simpa only [Nat.sub_sub, hA7] using folded_delay_update A V 7 hi7A hA.2.2.2.1
  have hPEmit8 := folded_emission_overflow A V 8 hi8A hGrowA
  rw [hAP 8 (by omega), hALow8, hADelay7] at hPEmit8
  have hDigit8 : (A 8 + 1) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hDelayBound := delayed_eleven_bound (carry A (V - 8)) hABit8
  have hP8Bound : P 8 ≤ 11 := by omega
  have hPHigh8 : carry P (W - 8) = (P 8 + carry P (W - 9)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition P W 8 hi8P hP.2.2.2.1).2
  have hPDelay7 : extended P W (W - 8) = (1 + carry P (W - 8)) % 10 := by
    simpa only [Nat.sub_sub, hP7] using folded_delay_update P W 7 hi7P hP.2.2.2.1
  have hUEmit8 := folded_emission_overflow P W 8 hi8P hGrowP
  rw [hPU 8 (by omega), hU8, hPLow8, Nat.add_zero, hPDelay7, hPHigh8] at hUEmit8
  have hP8 : P 8 = 8 := incoming_nine_from_one (P 8) (carry P (W - 9)) hP8Bound hPBit9 hUEmit8
  have hAHigh8 : carry A (V - 8) = (A 8 + carry A (V - 9)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition A V 8 hi8A hA.2.2.2.1).2
  have hA8 : A 8 = 6 ∨ A 8 = 15 := by
    apply incoming_eight_from_eleven (A 8) (carry A (V - 9)) (hA.2.2.1 8 hi8A) hABit9
    simpa only [hP8, hAHigh8] using hPEmit8
  have hADelay8 : extended A V (V - 9) = (A 8 + carry A (V - 9)) % 10 := by
    simpa only [Nat.sub_sub] using folded_delay_update A V 8 hi8A hA.2.2.2.1
  have hPEmit9 := folded_emission_overflow A V 9 hi9A hGrowA
  rw [hAP 9 (by omega), hADelay8] at hPEmit9
  have hDigit9 : (A 9 + carry A 9) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hDelay9 := delayed_six_fifteen (A 8) (carry A (V - 9)) hA8 hABit9
  have hP9lo : 5 ≤ P 9 := by omega
  have hP9hi : P 9 ≤ 16 := by omega
  have hPLow9 : carry P 9 = 0 := by
    change (P 8 + carry P 8) / 10 = 0
    rw [hP8, hPLow8]
  have hPBit10 : carry P (W - 10) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 10) (Nat.sub_le W 10)
  have hPHigh9 : carry P (W - 9) = (P 9 + carry P (W - 10)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition P W 9 hi9P hP.2.2.2.1).2
  have hPDelay8 : extended P W (W - 9) = (8 + carry P (W - 9)) % 10 := by
    simpa only [Nat.sub_sub, hP8] using folded_delay_update P W 8 hi8P hP.2.2.2.1
  have hUEmit9 := folded_emission_overflow P W 9 hi9P hGrowP
  rw [hPU 9 (by omega), hPLow9, Nat.add_zero, hPDelay8, hPHigh9] at hUEmit9
  have hCoupling := incoming_ninth_coupling (P 9) (carry P (W - 10)) (U 9)
    hP9lo hP9hi hPBit10 hUEmit9
  exact ⟨hA8, hP8, hP9lo, hP9hi, hCoupling⟩

'''

phys_old=decl(old,'physical_eighth_support')
phys_header='''private theorem physical_next_support
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 10 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hg : carry (Q U L) L = 1)
    (h0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) i ≤ 9)
    (hUzero : U 0 = 1) (hUone : U 1 = 7) (hUtwo : U 2 = 15)
    (hUthree : U 3 = 10) (hUfour : U 4 = 9)
    (hUfive : U 5 = 8) (hUsix : U 6 = 3) (hUseven : U 7 = 4) (hUeight : U 8 = 9) :
    FourNineNext (U 9) (readTen (Q U L)) := by
'''
phys_body=phys_old[phys_old.index('  have hT :'):]
phys_body=phys_body[:phys_body.index('\n\nprivate theorem') if '\n\nprivate theorem' in phys_body else len(phys_body)]
phys_body=phys_body.replace('Nine','Ten').replace('9 ≤ L + 1','10 ≤ L + 1')
start=phys_body.index('  let z : Fin 10')
end=phys_body.index('  let a : Fin 2')
phys_body=phys_body[:start]+'''  let z : Fin 19 := ⟨U 9, Nat.lt_succ_of_le (hU.2.2.1 9 (by omega))⟩
'''+phys_body[end:]
phys_body=phys_body.replace('(L - 9)','(L - 10)').replace('((L + 1) - 9)','((L + 1) - 10)')
phys_body=phys_body.replace('Nat.sub_le L 9','Nat.sub_le L 10').replace('Nat.sub_le (L + 1) 9','Nat.sub_le (L + 1) 10')
start=phys_body.index('  have hseed :')
end=phys_body.index('  have hTread :=')
phys_body=phys_body[:start]+'''  have hseed : readTen U = seedTen 4 9 z.val := by
    apply ten_ext
    · exact hUzero
    · exact hUone
    · exact hUtwo
    · exact hUthree
    · exact hUfour
    · exact hUfive
    · exact hUsix
    · exact hUseven
    · exact hUeight
    · rfl
'''+phys_body[end:]
phys_body=phys_body.replace(' : 0 < 9',' : 0 < 10').replace(' : 1 < 9',' : 1 < 10').replace(' : 2 < 9',' : 2 < 10').replace(' : 3 < 9',' : 3 < 10').replace(' : 4 < 9',' : 4 < 10').replace(' : 5 < 9',' : 5 < 10').replace(' : 6 < 9',' : 6 < 10').replace(' : 7 < 9',' : 7 < 10').replace(' : 8 < 9',' : 8 < 10')
phys_body=phys_body.replace('hsmall 8 (Nat.lt_of_lt_of_le (by decide : 8 < 10) hLg)⟩',
 '''hsmall 8 (Nat.lt_of_lt_of_le (by decide : 8 < 10) hLg),
      hsmall 9 (Nat.lt_of_lt_of_le (by decide : 9 < 10) hLg)⟩''')
phys_body=phys_body[:phys_body.index('  have hresult :=')]+'''  have hresult := finite_next z a b c d e f hDsmall
  rw [hQread]
  exact hresult

'''
physical_next=phys_header+phys_body
transport=''.join(use(old,n,'57d61d9d688d08fa6fc237f01ba82e4919822b03') for n in ['canonical_growth_three_small','seven_index'])

old_endpoint_start=old.index('theorem actual196_0001000_ten_ninth_eight_eighth_continuation')
tel_start=old.index('\n    (t : Nat)',old_endpoint_start)
tel_end=old.index(' :\n',tel_start)+2
telescope=old[tel_start:tel_end]
literal='''
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 →
      ((Q (columnSum d L) L 6 = 9 ∧ Q (columnSum d L) L 7 = 9 ∧ Q (columnSum d L) L 8 = 9 ∧
        (((columnSum d L 9 = 9 ∨ columnSum d L 9 = 14 ∨ columnSum d L 9 = 17) ∧ Q (columnSum d L) L 9 = 9) ∨
         (columnSum d L 9 = 16 ∧ (Q (columnSum d L) L 9 = 9 ∨ Q (columnSum d L) L 9 = 10 ∨
          Q (columnSum d L) L 9 = 11 ∨ Q (columnSum d L) L 9 = 14 ∨ Q (columnSum d L) L 9 = 15 ∨ Q (columnSum d L) L 9 = 16)))) ∨
       (Q (columnSum d L) L 6 = 10 ∧ Q (columnSum d L) L 7 = 0 ∧ Q (columnSum d L) L 8 = 0 ∧
        (((columnSum d L 9 = 9 ∨ columnSum d L 9 = 14) ∧ Q (columnSum d L) L 9 = 0) ∨
         (columnSum d L 9 = 17 ∧ (Q (columnSum d L) L 9 = 0 ∨ Q (columnSum d L) L 9 = 1 ∨ Q (columnSum d L) L 9 = 2 ∨ Q (columnSum d L) L 9 = 4)) ∨
         (columnSum d L 9 = 18 ∧ (Q (columnSum d L) L 9 = 5 ∨ Q (columnSum d L) L 9 = 6 ∨ Q (columnSum d L) L 9 = 7 ∨
          Q (columnSum d L) L 9 = 9 ∨ Q (columnSum d L) L 9 = 10 ∨ Q (columnSum d L) L 9 = 11))))) ∧
      (∃ (a p : Nat → Nat) (V W : Nat),
        Canonical (orbit 196 (t - 2)) a V ∧ Canonical (orbit 196 (t - 1)) p W ∧
        15 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        (columnSum a V 8 = 6 ∨ columnSum a V 8 = 15) ∧ columnSum p W 8 = 8 ∧
        5 ≤ columnSum p W 9 ∧ columnSum p W 9 ≤ 16 ∧
        (columnSum d L 9 = 9 → columnSum p W 9 = 10) ∧
        (columnSum d L 9 = 14 → columnSum p W 9 = 6 ∨ columnSum p W 9 = 15) ∧
        (columnSum d L 9 = 16 → columnSum p W 9 = 8) ∧
        (columnSum d L 9 = 17 → columnSum p W 9 = 9 ∧ carry (columnSum p W) (W - 10) = 0) ∧
        (columnSum d L 9 = 18 → columnSum p W 9 = 9 ∧ carry (columnSum p W) (W - 10) = 1))'''
wrapper='''  intro hUfour hUfive hUseven hUeight
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
      (by simpa only [hUfour] using hsmall))
  · rcases hCases with hEight | hNine
    · obtain ⟨_hUfive, hUsix, _hAzero, _hBzero, _hCone, _hDone,
        _hQthree, _hQfour, _hQfive, _hQlarge, hLten, _hNextCases,
        a, p, V, W, ha, hp, hVeight, hWV, hLW, hGrowA, hGrowP,
        hAP, hPU, hGrand, hPred, _hPcut⟩ := hEight
      have hAad : Admissible V (columnSum a V) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
      have hPad : Admissible W (columnSum p W) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
      have hGrand' : [columnSum a V 0, columnSum a V 1, columnSum a V 2, columnSum a V 3,
          columnSum a V 4, columnSum a V 5, columnSum a V 6, columnSum a V 7] = [9,16,11,9,7,2,9,11] := by
        simpa only [hUseven] using hGrand
      have hPred' : [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3,
          columnSum p W 4, columnSum p W 5, columnSum p W 6, columnSum p W 7] = [10,6,9,1,17,9,12,1] := by
        simpa only [hUseven] using hPred
      obtain ⟨hA0,hA1,hA2,hA3,hA4,hA5,hA6,hA7⟩ :=
        first_eight_coordinates (columnSum a V) 9 16 11 9 7 2 9 11 hGrand'
      obtain ⟨hP0,hP1,hP2,hP3,hP4,hP5,hP6,hP7⟩ :=
        first_eight_coordinates (columnSum p W) 10 6 9 1 17 9 12 1 hPred'
      have hVfifteen : 15 ≤ V := grand_width_fifteen (columnSum a V) V 4 hAad hVeight
        (by decide) hA1 hA2 hA4 hA5 hA6 hA7
      have hIncoming := incoming_four_nine (columnSum a V) (columnSum p W) (columnSum d L) V W
        hAad hPad hVfifteen hWV hGrowA hGrowP
        hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7 hAP hPU hUeight
'''
# Canonical U/T/R/Q transport is copied byte-for-byte from the old35 wrapper.
transport_start=old.index('      have hres :=',old_endpoint_start)
transport_end=old.index('      have hSupport :=',transport_start)
wrapper+=old[transport_start:transport_end]
wrapper+='''      have hSupport := physical_next_support (columnSum d L) L hU hLten
        hcU hcT hcR hg h0 h1 hsmall hUzero hUone hUtwo hUthree hUfour hUfive hUsix hUseven hUeight
      constructor
      · simpa only [FourNineNext, readTen] using hSupport
      · exact ⟨a,p,V,W,ha,hp,hVfifteen,hWV,hLW,hGrowA,hGrowP,hAP,hPU,
          hIncoming.1,hIncoming.2.1,hIncoming.2.2.1,hIncoming.2.2.2⟩
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)
'''
source=head+model+support+''.join(rows)+assembly+finite+physical+incoming+physical_next+transport
source+=f'/-- One further actual column, with the SAME two growing predecessors retained. -/\ntheorem {ENDPOINT}\n'+telescope+literal+' := by\n'+wrapper+f'\n#print axioms {ENDPOINT}\n\nend {MODULE}\n'
audit=f'''import {MODULE}

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option pp.universes false
set_option pp.explicit false

example{telescope}{literal} := by
  exact {MODULE}.{ENDPOINT}
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree

#check {MODULE}.{ENDPOINT}
#print axioms {MODULE}.{ENDPOINT}
'''
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',source)
assert source.count('all_goals rfl')==19
assert 'physical_eighth_support' not in source
assert not any(x in physical_next for x in ['readNine','ngNine','gNine','SmallNine','seedNine'])
assert 'hY' not in physical_next
save('draft/OuterElevenTenEightFourNineNext.lean.txt',source)
save('FullTypeAudit.lean.txt',audit)
jsave('ENDPOINTS.json',{'schema':1,'module':MODULE,'endpoint':MODULE+'.'+ENDPOINT,'binders':17,'premises':14,
 'literal_type':telescope+literal,'new_modules':1,'endpoints':1,'accepted_inputs':42,
 'source':ident(source),'audit':ident(audit),'new_public_premises':0})
jsave('EXACT_REUSED_SPANS.json',{'schema':1,'spans':reused,
 'canonical_wrapper_transport':{'origin':'57d61d9d688d08fa6fc237f01ba82e4919822b03',**ident(old[transport_start:transport_end])},
 'physical_bridge_adaptation':{'original':phys_old,'replacement':physical_next,'original_identity':ident(phys_old),'replacement_identity':ident(physical_next),
 'description':'Nine to Ten; old x and bounded-offset y become fixed U7=4,U8=9 and actual U9:Fin19; all six actual cuts move from width-9 to width-10; all ten terminal coordinates used.'},
 'copied_pending_source_is_new_code_not_an_accepted_import':True})

def step(p,b,g=False):
 n=len(p);lo=[0]*(n+1);hi=[0]*(n+1);hi[n]=b
 for i in range(n):lo[i+1]=(p[i]+lo[i])//10
 for i in range(n-1,-1,-1):hi[i]=(p[i]+hi[i+1])//10
 if g:return [(p[i]+lo[i])%10+(1 if i==0 else (p[i-1]+hi[i])%10) for i in range(n)]
 return [(p[i]+lo[i])%10+(p[i]+hi[i+1])%10 for i in range(n)]
def future_support(z,q):
 if tuple(q[6:9])==(9,9,9):return (z in [9,14,17] and q[9]==9) or (z==16 and q[9] in [9,10,11,14,15,16])
 if tuple(q[6:9])==(10,0,0):return (z in [9,14] and q[9]==0) or (z==17 and q[9] in [0,1,2,4]) or (z==18 and q[9] in [5,6,7,9,10,11])
 return False
survivors=[]
for z in range(19):
 for bits in itertools.product(range(2),repeat=6):
  a,b,c,d,e,f=bits;q=step(step(step([1,7,15,10,9,8,3,4,9,z],a),b),c);terminal=step(step(step(q,d,True),e),f)
  hs=max(terminal)<=9
  assert not hs or future_support(z,q),(z,bits,q,terminal)
  if hs:survivors.append({'z':z,'bits':list(bits),'q':q,'terminal':terminal})
inc=[]
for a in range(19):
 for b,c in itertools.product(range(2),repeat=2):
  p=(a+1)%10+(11+(a+b)//10)%10
  u=p%10+(1+(p+c)//10)%10
  if u==9:
   assert p==8 and a in [6,15]
   inc.append({'A8':a,'a_cut':b,'P8':p,'p_cut':c,'U8':u})
triples=sorted(set((r['q'][6],r['z'],r['q'][9]) for r in survivors))
assert len(survivors)==119 and len(triples)==21
couplings=[]
for p in range(5,17):
 for b in range(2):
  z=p%10+(8+(p+b)//10)%10
  assert z!=9 or p==10
  assert z!=14 or p in [6,15]
  assert z!=16 or p==8
  assert z!=17 or (p,b)==(9,0)
  assert z!=18 or (p,b)==(9,1)
  if z in [9,14,16,17,18]:couplings.append({'U9':z,'P9':p,'P_cut_W_minus_10':b})
jsave('FINITE_DATA_CHECK.json',{'schema':1,'status':'AUTHOR_STATIC_DATA_CHECK_ONLY','future_assignments':1216,
 'future_survivors':survivors,'joint_Q6_U9_Q9':triples,'future_survivor_rows':119,'joint_count':21,
 'incoming_assignments':76,'incoming_survivors':inc,'U9_support':sorted(set(r['z'] for r in survivors)),
 'next_incoming_assignments':24,'next_incoming_survivors':couplings,
 'actual_word_realizability_asserted':False,'native_processes':0})
print(json.dumps({'source':ident(source),'audit':ident(audit),'reused_spans':len(reused),'finite_assignments':1216,
 'survivors':119,'joint_count':21,'incoming_assignments':76},indent=2))
