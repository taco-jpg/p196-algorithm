"""Author the new source-only SAME-history compatibility consumer.

This generator writes Lean text; it does not invoke Lean or a checker.
"""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
PACKET = ROOT / "packet"
(PACKET / "draft").mkdir(parents=True, exist_ok=True)
prior = (ROOT / "prior_EightEighth.lean.txt").read_text()
accepted_path = Path("/home/agent/eight_carry_gate_0001/guarded_packet/sources/OuterElevenTenNinthEightContinuation.lean.txt")
accepted = accepted_path.read_text()
assert hashlib.sha256(accepted.encode()).hexdigest() == "e33b2d7d4cdda96b29498a681d1adcdbc92109eb3e8e51d712e18037ada71081"
MOD = "P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility"
NAME = "actual196_0001000_ten_eighth_ninth_compatibility"
parts = []
def add(s):
    parts.append(s.strip("\n") + "\n\n")

add('''import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

/-! SOURCE_ONLY_UNCOMPILED.
Necessary restrictions on the U4=9,U5=8 branch of the SAME actual196 history.
The accepted EightContinuation supplies the SAME two growing predecessors.
Two incoming and six future ten-coordinate models are joined at the SAME U9.
Four (U7,U8) pairs are excluded; two other pairs force U9=9.
No finite prefix is asserted to be a full word or a reachable orbit witness.
Only the accepted EightContinuation module is imported. The earlier uncompiled
35-pair EightEighth draft is a source-composition reference, not a dependency.
-/
namespace ''' + MOD + '''

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000''')

add("private structure Ten where\n" + "\n".join(f"  c{i} : Nat" for i in range(10)))
add("private theorem ten_ext (p q : Ten)\n" + "\n".join(f"    (h{i} : p.c{i} = q.c{i})" for i in range(10)) +
    " : p = q := by\n  cases p\n  cases q\n" + "\n".join(f"  cases h{i}" for i in range(10)) + "\n  rfl")
add("private def readTen (q : Nat → Nat) : Ten :=\n  ⟨" + ", ".join(f"q {i}" for i in range(10)) + "⟩")
add("private theorem readTen_congr (p q : Nat → Nat)\n    (h : ∀ i, i < 10 → p i = q i) : readTen p = readTen q := by\n  apply ten_ext\n" +
    "\n".join(f"  · exact h {i} (by decide)" for i in range(10)))
add("private def seedTen (x y z : Nat) : Ten := ⟨1, 7, 15, 10, 9, 8, 3, x, y, z⟩\n\nprivate def grandSeed (x a8 a9 : Nat) : Ten := ⟨9, 16, 11, 9, 7, 2, 9, x + 7, a8, a9⟩")
add("private def lowTen (p : Ten) : Ten :=\n  let l0 := 0\n" +
    "\n".join(f"  let l{i} := (p.c{i-1} + l{i-1}) / 10" for i in range(1,10)) +
    "\n  ⟨" + ", ".join(f"l{i}" for i in range(10)) + "⟩")
add("private def highTen (p : Ten) (a : Nat) : Ten :=\n  let h9 := (p.c9 + a) / 10\n" +
    "\n".join(f"  let h{i} := (p.c{i} + h{i+1}) / 10" for i in reversed(range(9))) +
    "\n  ⟨" + ", ".join(f"h{i}" for i in range(10)) + "⟩")
add("private def ngTen (p : Ten) (a : Nat) : Ten :=\n  let l := lowTen p\n  let h := highTen p a\n  ⟨" +
    ",\n    ".join(f"(p.c{i} + l.c{i}) % 10 + (p.c{i} + " + (f"h.c{i+1}" if i<9 else "a") + ") % 10" for i in range(10)) + "⟩")
add("private def gTen (p : Ten) (a : Nat) : Ten :=\n  let l := lowTen p\n  let h := highTen p a\n  ⟨(p.c0 + l.c0) % 10 + 1,\n    " +
    ",\n    ".join(f"(p.c{i} + l.c{i}) % 10 + (p.c{i-1} + h.c{i}) % 10" for i in range(1,10)) + "⟩")
add("private abbrev SmallTen (p : Ten) : Prop :=\n  " + " ∧ ".join(f"p.c{i} ≤ 9" for i in range(10)))

incoming = [
    (6,7,"3 ≤ z", "decide (3 ≤ z)"),
    (7,5,"z ≤ 9", "decide (z ≤ 9)"),
    (10,10,"z ≤ 11", "decide (z ≤ 11)"),
    (11,9,"z ≤ 9", "decide (z ≤ 9)"),
    (9,9,"z ≤ 11", "decide (z ≤ 11)"),
    (10,17,"z ≤ 1 ∨ z = 9", "(decide (z ≤ 1) || decide (z = 9))"),
]
future = [
    (6,7,"z ≤ 1", "decide (z ≤ 1)"),
    (7,5,"15 ≤ z", "decide (15 ≤ z)"),
    (10,10,"14 ≤ z", "decide (14 ≤ z)"),
    (11,9,"10 ≤ z", "decide (10 ≤ z)"),
    (9,9,"z = 9 ∨ 14 ≤ z", "(decide (z = 9) || decide (14 ≤ z))"),
    (10,17,"2 ≤ z", "decide (2 ≤ z)"),
]
for name, items in [("IncomingSupport",incoming),("FutureSupport",future)]:
    add(f"private abbrev {name} (x y z : Nat) : Prop :=\n  " +
        " ∧\n  ".join(f"(x = {x} → y = {y} → {bound})" for x,y,bound,_ in items))
for name, items in [("incomingTest",incoming),("futureTest",future)]:
    add(f"private def {name} (x y z : Nat) : Bool :=\n  " +
        " &&\n  ".join(f"(!decide (x = {x}) || (!decide (y = {y}) || {test}))" for x,y,_,test in items))
add("private def smallTenTest (p : Ten) : Bool :=\n  " + " && ".join(f"decide (p.c{i} ≤ 9)" for i in range(10)))
add('''private theorem smallTenTest_iff (p : Ten) :
    smallTenTest p = true ↔ SmallTen p := by
  simp only [smallTenTest, SmallTen, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem incomingTest_iff (x y z : Nat) :
    incomingTest x y z = true ↔ IncomingSupport x y z := by
  simp only [incomingTest, IncomingSupport, Bool.and_eq_true, Bool.or_eq_true,
    not_decide_eq_true, decide_eq_true_eq, Decidable.imp_iff_not_or, and_assoc, or_assoc]

private theorem futureTest_iff (x y z : Nat) :
    futureTest x y z = true ↔ FutureSupport x y z := by
  simp only [futureTest, FutureSupport, Bool.and_eq_true, Bool.or_eq_true,
    not_decide_eq_true, decide_eq_true_eq, Decidable.imp_iff_not_or, and_assoc, or_assoc]

private def incomingModel (x a8 a9 a b : Nat) : Ten :=
  gTen (gTen (grandSeed x a8 a9) a) b

private def incomingCheck (x a8 a9 a b : Nat) : Bool :=
  let u := incomingModel x a8 a9 a b
  incomingTest x u.c8 u.c9

private def futureModel (x y z a b c d e f : Nat) : Ten :=
  let q := ngTen (ngTen (ngTen (seedTen x y z) a) b) c
  ngTen (ngTen (gTen q d) e) f

private def futureCheck (x y z : Nat) (p : Ten) : Bool :=
  !smallTenTest p || futureTest x y z

private theorem futureCheck_sound (x y z : Nat) (p : Ten)
    (h : futureCheck x y z p = true) (hs : SmallTen p) :
    FutureSupport x y z := by
  have hb : smallTenTest p = true := (smallTenTest_iff p).mpr hs
  apply (futureTest_iff x y z).mp
  simpa only [futureCheck, hb, Bool.not_true, Bool.false_or] using h''')

def closed_proof():
    return '''  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl'''

def fin_cases(motive, row, n=19):
    lines=[]
    for i in range(n):
        lines.append(("  exact " if i==0 else "    ") + f"(Fin.cases (motive := fun i : Fin {n-i} => {motive(i)})")
        lines.append("    " + row(i))
    lines.append("    (fun i : Fin 0 => Fin.elim0 i)" + ")"*n)
    return "\n".join(lines)

for x in [6,7,9,10,11]:
    for a8 in range(19):
        add(f"private theorem incoming_row_{x}_{a8} :\n    ∀ (a9 : Fin 19) (a b : Fin 2),\n      incomingCheck {x} {a8} a9.val a.val b.val = true := by\n" + closed_proof())
    add(f"private theorem finite_incoming_{x} :\n    ∀ (a8 a9 : Fin 19) (a b : Fin 2),\n      incomingCheck {x} a8.val a9.val a.val b.val = true := by\n" +
        fin_cases(lambda i:f"∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck {x} (i.val + {i}) a9.val a.val b.val = true",
                  lambda i:f"incoming_row_{x}_{i}"))
add('''private theorem finite_incoming (x : Nat)
    (hx : x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11)
    (a8 a9 : Fin 19) (a b : Fin 2) :
    IncomingSupport x (incomingModel x a8.val a9.val a.val b.val).c8
      (incomingModel x a8.val a9.val a.val b.val).c9 := by
  apply (incomingTest_iff x _ _).mp
  change incomingCheck x a8.val a9.val a.val b.val = true
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact finite_incoming_6 a8 a9 a b
  · exact finite_incoming_7 a8 a9 a b
  · rfl
  · exact finite_incoming_9 a8 a9 a b
  · exact finite_incoming_10 a8 a9 a b
  · exact finite_incoming_11 a8 a9 a b''')

for x,y,_,_ in future:
    for z in range(19):
        add(f"private theorem future_row_{x}_{y}_{z} :\n    ∀ (a b c d e f : Fin 2),\n      futureCheck {x} {y} {z} (futureModel {x} {y} {z} a.val b.val c.val d.val e.val f.val) = true := by\n" + closed_proof())
    add(f"private theorem finite_future_{x}_{y} :\n    ∀ (z : Fin 19) (a b c d e f : Fin 2),\n      futureCheck {x} {y} z.val (futureModel {x} {y} z.val a.val b.val c.val d.val e.val f.val) = true := by\n" +
        fin_cases(lambda i:f"∀ (a b c d e f : Fin 2), futureCheck {x} {y} (i.val + {i}) (futureModel {x} {y} (i.val + {i}) a.val b.val c.val d.val e.val f.val) = true",
                  lambda i:f"future_row_{x}_{y}_{i}"))
add('''private theorem finite_future (x y : Nat) (z : Fin 19)
    (a b c d e f : Fin 2)
    (hs : SmallTen (futureModel x y z.val a.val b.val c.val d.val e.val f.val)) :
    FutureSupport x y z.val := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩'''+"\n"+"\n".join(
    f'''  · intro hx hy
    subst x
    subst y
    have h := futureCheck_sound {x} {y} z.val _
      (finite_future_{x}_{y} z a b c d e f) hs
    exact h{'.2'*i + ('.1' if i<5 else '')} rfl rfl'''
    for i,(x,y,_,_) in enumerate(future)))

add("private theorem lowTen_actual (q : Nat → Nat) :\n    lowTen (readTen q) =\n      ⟨" + ", ".join(f"carry q {i}" for i in range(10)) + "⟩ := by\n  rfl")
add("private theorem highTen_actual (q : Nat → Nat) (L : Nat)\n    (hL : 10 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :\n    highTen (readTen q) (carry q (L - 10)) =\n      ⟨carry q L, " + ", ".join(f"carry q (L - {i})" for i in range(1,10)) + "⟩ := by\n" +
    "\n".join(f'''  have h{i} : carry q {('L' if i==0 else f'(L - {i})')} =
      (q {i} + carry q (L - {i+1})) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L {i}
        (Nat.lt_of_lt_of_le (by decide : {i} < 10) hL) hs).2''' for i in range(10)) +
    "\n  apply ten_ext <;> simp only [highTen, readTen, " + ", ".join(f"h{i}" for i in range(10)) + "]")

nghead='''private theorem ngTen_actual (q : Nat → Nat) (L : Nat)
    (hL : 10 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 0) :
    readTen (nextColumns q L) = ngTen (readTen q) (carry q (L - 10)) := by
  have hl := lowTen_actual q
  have hh := highTen_actual q L hL hs
  apply ten_ext'''
ng=[]
for i in range(10):
    high=f"(highTen (readTen q) (carry q (L - 10))).c{i+1}" if i<9 else "carry q (L - 10)"
    ng.append(f'''  · change nextColumns q L {i} =
      (q {i} + (lowTen (readTen q)).c{i}) % 10 +
      (q {i} + {high}) % 10
    rw [{"hl, hh" if i<9 else "hl"}]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L {i}
        (Nat.lt_of_lt_of_le (by decide : {i} < 10) hL) hs hc''')
add(nghead+"\n"+"\n".join(ng))
ghead='''private theorem gTen_actual (q : Nat → Nat) (L : Nat)
    (hL : 10 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 1) :
    readTen (nextColumns q L) = gTen (readTen q) (carry q (L - 10)) := by
  have hl := lowTen_actual q
  have hh := highTen_actual q L hL hs
  apply ten_ext
  · change nextColumns q L 0 = (q 0 + (lowTen (readTen q)).c0) % 10 + 1
    rw [hl]
    simpa only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false, hc] using
      folded_emission_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 10) hL) hc'''
grow=[]
for i in range(1,10):
    grow.append(f'''  · change nextColumns q L {i} =
      (q {i} + (lowTen (readTen q)).c{i}) % 10 +
      (q {i-1} + (highTen (readTen q) (carry q (L - 10))).c{i}) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L {i-1}
      (Nat.lt_of_lt_of_le (by decide : {i-1} < 10) hL) hs
    have he := folded_emission_overflow q L {i}
      (Nat.lt_of_lt_of_le (by decide : {i} < 10) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he''')
add(ghead+"\n"+"\n".join(grow))

copy_start=prior.index("private theorem next_coordinate_bounds")
copy_end=prior.index("private theorem scalar_incoming_eighth")
add(prior[copy_start:copy_end])

add('''/-- Both ten-coordinate growing joins use the actual SAME A and P. -/
private theorem physical_incoming
    (A P U : Nat → Nat) (V W x : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 15 ≤ V) (hWV : W = V + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hx : x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11)
    (hA0 : A 0 = 9) (hA1 : A 1 = 16) (hA2 : A 2 = 11)
    (hA3 : A 3 = 9) (hA4 : A 4 = 7) (hA5 : A 5 = 2)
    (hA6 : A 6 = 9) (hA7 : A 7 = x + 7)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) :
    IncomingSupport x (U 8) (U 9) := by
  have hVten : 10 ≤ V := Nat.le_trans (by decide : 10 ≤ 15) hV
  have hWten : 10 ≤ W := by omega
  let a8 : Fin 19 := ⟨A 8, Nat.lt_succ_of_le (hA.2.2.1 8 (by omega))⟩
  let a9 : Fin 19 := ⟨A 9, Nat.lt_succ_of_le (hA.2.2.1 9 (by omega))⟩
  let a : Fin 2 := ⟨carry A (V - 10), Nat.lt_succ_of_le
    (carry_bounded A V hA.2.2.1 (V - 10) (Nat.sub_le V 10))⟩
  let b : Fin 2 := ⟨carry P (W - 10), Nat.lt_succ_of_le
    (carry_bounded P W hP.2.2.1 (W - 10) (Nat.sub_le W 10))⟩
  have hseed : readTen A = grandSeed x a8.val a9.val := by
    apply ten_ext
    · exact hA0
    · exact hA1
    · exact hA2
    · exact hA3
    · exact hA4
    · exact hA5
    · exact hA6
    · exact hA7
    · rfl
    · rfl
  have hAPread : readTen (nextColumns A V) = readTen P :=
    readTen_congr _ _ (fun i hi => hAP i (by omega))
  have hPUread : readTen (nextColumns P W) = readTen U :=
    readTen_congr _ _ (fun i hi => hPU i (by omega))
  have hPread := gTen_actual A V hVten hA.2.2.2.1 hGrowA
  rw [hAPread, hseed] at hPread
  change readTen P = gTen (grandSeed x a8.val a9.val) a.val at hPread
  have hUread := gTen_actual P W hWten hP.2.2.2.1 hGrowP
  rw [hPUread, hPread] at hUread
  change readTen U = incomingModel x a8.val a9.val a.val b.val at hUread
  have h := finite_incoming x hx a8 a9 a b
  rw [← hUread] at h
  exact h''')

phys=prior[prior.index("private theorem physical_eighth_support"):prior.index("private theorem canonical_growth_three_small")]
phys=phys.replace("physical_eighth_support","physical_future").replace("Nine","Ten").replace("nine_ext","ten_ext").replace("9 ≤ L", "10 ≤ L").replace("L - 9", "L - 10").replace("(L + 1) - 9", "(L + 1) - 10").replace("Nat.sub_le L 9", "Nat.sub_le L 10").replace("Nat.sub_le (L + 1) 9", "Nat.sub_le (L + 1) 10")
start=phys.index("    (hx0 : 4 ≤ x)")
end=phys.index("  have hT :")
phys=phys[:start]+"    : FutureSupport x (U 8) (U 9) := by\n"+phys[end:]
start=phys.index("  let z : Fin 10")
end=phys.index("  let a : Fin 2")
phys=phys[:start]+"  let z : Fin 19 := ⟨U 9, Nat.lt_succ_of_le (hU.2.2.1 9 (by omega))⟩\n"+phys[end:]
phys=phys.replace("seedTen x (x - 2 + z.val)", "seedTen x (U 8) z.val")
phys=phys.replace("    · exact hY\n", "    · rfl\n    · rfl\n")
start=phys.index("  have hDsmall :")
phys=phys[:start]+"  have hDsmall : SmallTen (readTen D) := by\n    exact ⟨"+",\n      ".join(f"hsmall {i} (Nat.lt_of_lt_of_le (by decide : {i} < 10) hLg)" for i in range(10))+"⟩\n  rw [hDread] at hDsmall\n  change SmallTen (futureModel x (U 8) z.val a.val b.val c.val d.val e.val f.val) at hDsmall\n  exact finite_future x (U 8) z a b c d e f hDsmall\n"
add(phys)

copy_start=prior.index("private theorem canonical_growth_three_small")
copy_end=prior.index("/-- SAME-history necessary U8 restriction")
add(prior[copy_start:copy_end])

add('''private theorem join_ninth_bounds (x y z : Nat)
    (hi : IncomingSupport x y z) (hf : FutureSupport x y z) :
    (x = 6 → y ≠ 7) ∧
    (x = 7 → y ≠ 5) ∧
    (x = 10 → y ≠ 10) ∧
    (x = 11 → y ≠ 9) ∧
    (x = 9 → y = 9 → z = 9) ∧
    (x = 10 → y = 17 → z = 9) := by
  obtain ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩ := hi
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5⟩ := hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx hy
    have hlow := hi0 hx hy
    have hhigh := hf0 hx hy
    omega
  · intro hx hy
    have hlow := hi1 hx hy
    have hhigh := hf1 hx hy
    omega
  · intro hx hy
    have hlow := hi2 hx hy
    have hhigh := hf2 hx hy
    omega
  · intro hx hy
    have hlow := hi3 hx hy
    have hhigh := hf3 hx hy
    omega
  · intro hx hy
    have hlow := hi4 hx hy
    have hhigh := hf4 hx hy
    omega
  · intro hx hy
    have hlow := hi5 hx hy
    have hhigh := hf5 hx hy
    omega''')

header=prior[prior.index("    (t : Nat)",prior.index("theorem actual196_")):prior.index("    columnSum d L 4 = 9 →",prior.index("theorem actual196_"))]
CONCLUSION='''    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
      (columnSum d L 7 = 6 → columnSum d L 8 ≠ 7) ∧
      (columnSum d L 7 = 7 → columnSum d L 8 ≠ 5) ∧
      (columnSum d L 7 = 10 → columnSum d L 8 ≠ 10) ∧
      (columnSum d L 7 = 11 → columnSum d L 8 ≠ 9) ∧
      (columnSum d L 7 = 9 → columnSum d L 8 = 9 → columnSum d L 9 = 9) ∧
      (columnSum d L 7 = 10 → columnSum d L 8 = 17 → columnSum d L 9 = 9)'''
wrapper=prior[prior.index("  intro hUfour hUfive",prior.index("theorem actual196_")):prior.index("#print axioms actual196_",prior.index("theorem actual196_"))]
wrapper=wrapper.replace("⟨_hA0, hA1, hA2, _hA3, hA4, hA5, hA6, hA7⟩", "⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩")
start=wrapper.index("      obtain ⟨hP0,")
end=wrapper.index("      have hVfifteen")
wrapper=wrapper[:start]+wrapper[end:]
start=wrapper.index("      have hRange :=")
end=wrapper.index("      have hres :=")
wrapper=wrapper[:start]+'''      have hIncoming := physical_incoming
        (columnSum a V) (columnSum p W) (columnSum d L) V W (columnSum d L 7)
        hGrandAd hPredAd hVfifteen hWV hGrowA hGrowP hXcases
        hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hAP hPU
'''+wrapper[end:]
start=wrapper.index("      have hSupport :=")
end=wrapper.index("    · have hcontr")
wrapper=wrapper[:start]+'''      have hFuture := physical_future
        (columnSum d L) L (columnSum d L 7) hU
        (Nat.le_trans (by decide : 10 ≤ 17) hLseventeen)
        hcU hcT hcR hg h0 h1 hsmall hUzero hUone hUtwo hUthree
        hUfour hUfive hUsix rfl
      exact join_ninth_bounds (columnSum d L 7) (columnSum d L 8)
        (columnSum d L 9) hIncoming hFuture
'''+wrapper[end:]
add("/-- Four SAME-history pair exclusions and two forced ninth-column values. -/\ntheorem "+NAME+"\n"+header+CONCLUSION+" := by\n"+wrapper)
add("#print axioms "+NAME+"\n\nend "+MOD)
source="".join(parts).rstrip()+"\n"
sourcefile=PACKET/"draft/OuterElevenTenEighthNinthCompatibility.lean.txt"
sourcefile.write_text(source)
audit="import "+MOD+"\n\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Actual196NongrowthAdjacency.OuterElevenSupport\n\nset_option autoImplicit false\n\nexample\n"+header+CONCLUSION+" :=\n  "+MOD+"."+NAME+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n\n#print axioms "+MOD+"."+NAME+"\n"
(PACKET/"FullTypeAudit.lean.txt").write_text(audit)
endpoint={"module":MOD,"name":MOD+"."+NAME,"binders":17,"premises":14,"literal_type":header+CONCLUSION,"new_modules":1,"endpoints":1}
(PACKET/"ENDPOINTS.json").write_text(json.dumps(endpoint,indent=2)+"\n")
print(json.dumps({"source_bytes":len(source.encode()),"source_sha256":hashlib.sha256(source.encode()).hexdigest(),"audit_bytes":len(audit.encode()),"audit_sha256":hashlib.sha256(audit.encode()).hexdigest(),"source_lines":len(source.splitlines()),"endpoint":endpoint["name"]},indent=2))
