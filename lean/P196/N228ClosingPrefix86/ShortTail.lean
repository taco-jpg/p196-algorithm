import P196.N228ClosingPrefix86.Core

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix
open N228ClosingPrefix844.Finite
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem three_formula (a b d k : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hk : k≤1) :
    prefixFrame closingEven [a,b,d] k =
      [a%10+(5+(a+(b+(d+k)/10)/10)/10),
       (b+a/10)%10+(a+(b+(d+k)/10)/10)%10,
       (d+(b+a/10)/10)%10+(b+(d+k)/10)%10] := by
  have h1 : (d+k)/10≤1 := by omega
  have h2 : (b+(d+k)/10)/10≤1 := by omega
  have h3 : (a+(b+(d+k)/10)/10)/10≤1 := by omega
  have ht : (a+(b+(d+k)/10)/10)/10=0 ∨ (a+(b+(d+k)/10)/10)/10=1 := by omega
  rcases ht with hz | hz <;> simp [prefixFrame,closingEven,digits,exitCarry,hz]

/-- The complete phase74 word 6,4,3 is impossible: its actual right border
must also be2. The checked prefix alternatives all fail that full equality. -/
theorem phase74_no_exact643 (P : List Nat)
    (h : Accept closingEven P [6,4,3]) : False := by
  obtain ⟨a,b,d,A,rfl,hdcase⟩ :=
    N228ClosingPrefix87.phase74_prefix643_structure P [] h
  have hlen := accepted_length closingEven (a::b::d::A) [6,4,3] (by decide) h
  have hA : A=[] := by
    cases A with
    | nil => rfl
    | cons e E =>
      simp only [List.length_cons,List.length_nil] at hlen
      omega
  subst A
  have ha : a≤18 := h.1 a (by simp)
  have hb : b≤18 := h.1 b (by simp)
  have hd : d≤18 := h.1 d (by simp)
  have h1 : (d+1)/10≤1 := by omega
  have h2 : (b+(d+1)/10)/10≤1 := by omega
  have hp := take_window_prefix closingEven [a,b,d] ([] : List Nat)
  have hw := h.2.2.1
  change frameWindow closingEven ([a,b,d]++[]) = []++[6,4,3]++[2] at hw
  rw [hw] at hp
  have hp' : prefixFrame closingEven [a,b,d] 1=[6,4,3] := by
    simpa [closingEven,exitCarry] using hp.symm
  rw [three_formula a b d 1 ha hb hd (by decide)] at hp'
  simp only [List.cons.injEq] at hp'
  have haa : a=1 ∨ a=10 := head_checked ⟨a,by omega⟩
    ⟨(b+(d+1)/10)/10,by omega⟩ hp'.1
  rcases haa with rfl | rfl
  · have hbb : b=3 ∨ b=12 := second_checked ⟨0,by decide⟩
      ⟨b,by omega⟩ ⟨(d+1)/10,by omega⟩ hp'.2.1
    rcases hbb with rfl | rfl <;>
      rcases hdcase with rfl | ⟨rfl,_⟩ <;>
      simp [frameWindow,closingEven,N152CarrySeparation.window,digits,exitCarry] at hw
  · have hbb : b=3 ∨ b=12 := second_checked ⟨1,by decide⟩
      ⟨b,by omega⟩ ⟨(d+1)/10,by omega⟩ hp'.2.1
    rcases hbb with rfl | rfl <;>
      rcases hdcase with rfl | ⟨rfl,_⟩ <;>
      simp [frameWindow,closingEven,N152CarrySeparation.window,digits,exitCarry] at hw

/-- Every actual 8,6 root has at least two further physical coefficients.
The exact terminal case is excluded by the unchanged phase74 right border. -/
theorem first228_prefix86_tail_length (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val) = [8,6]++T) : 2≤T.length := by
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hindex : s+1=(76*k.val+227)%228 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he0 := hl s hs
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  obtain ⟨C,hZ,_,_,hT,_⟩ := first228_prefix86_closing_cut Q h k T hroot
  cases C with
  | nil =>
    have hz : Q (s+1)=[6,4,3] := by
      simpa only [hindex] using hZ
    rw [hz] at h74
    exact False.elim (phase74_no_exact643 (Q s) h74)
  | cons d D =>
    have hlen := congrArg List.length hT
    simp [NeutralRunInverse.aligned,digits_length] at hlen
    omega

#print axioms phase74_no_exact643
#print axioms first228_prefix86_tail_length
end N228ClosingPrefix86
