import P53InteriorContactAliasShape
import FoldedAliasHitTime
namespace Fusion196.P53InteriorContactAliasHit
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallCutMacro Fusion196.FoldedAliasHitTime Lychrel196
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev C:=Fusion196.P53InteriorContactAlias.row
abbrev A:=Fusion196.P53PureDoubleSplit.row

theorem prefix_mem (p:Fusion196.MultiwallRecharge.Phase)(n:Nat→Nat)(i:Nat)(cs:List Nat)(x:Nat)
    (h:x∈segment p 0 i):x∈(word p n (i::cs)).pairs:=by
  unfold word stretch
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))

def width (w:Word):Nat:=2*w.pairs.length+w.center.toList.length

theorem oddC (t u v w z k:Nat)(ht:t<19):∃x∈(C t u v w z k).pairs,x%2=1:=by
  have h:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8∨t=9∨t=10∨t=11∨t=12∨t=13∨t=14∨t=15∨t=16∨t=17∨t=18:=by omega
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18
  · subst t
    have hp:5∈segment (Fusion196.P53InteriorContactAlias.phase 0) 0 63:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:15∈segment (Fusion196.P53InteriorContactAlias.phase 1) 0 63:=by decide +kernel
    exact ⟨15,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (Fusion196.P53InteriorContactAlias.phase 2) 0 63:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:11∈segment (Fusion196.P53InteriorContactAlias.phase 3) 0 63:=by decide +kernel
    exact ⟨11,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:5∈segment (Fusion196.P53InteriorContactAlias.phase 4) 0 63:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:7∈segment (Fusion196.P53InteriorContactAlias.phase 5) 0 63:=by decide +kernel
    exact ⟨7,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (Fusion196.P53InteriorContactAlias.phase 6) 0 63:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:11∈segment (Fusion196.P53InteriorContactAlias.phase 7) 0 63:=by decide +kernel
    exact ⟨11,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:5∈segment (Fusion196.P53InteriorContactAlias.phase 8) 0 63:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:7∈segment (Fusion196.P53InteriorContactAlias.phase 9) 0 63:=by decide +kernel
    exact ⟨7,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (Fusion196.P53InteriorContactAlias.phase 10) 0 63:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:11∈segment (Fusion196.P53InteriorContactAlias.phase 11) 0 63:=by decide +kernel
    exact ⟨11,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:5∈segment (Fusion196.P53InteriorContactAlias.phase 12) 0 63:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:15∈segment (Fusion196.P53InteriorContactAlias.phase 13) 0 63:=by decide +kernel
    exact ⟨15,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (Fusion196.P53InteriorContactAlias.phase 14) 0 63:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:11∈segment (Fusion196.P53InteriorContactAlias.phase 15) 0 63:=by decide +kernel
    exact ⟨11,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:5∈segment (Fusion196.P53InteriorContactAlias.phase 16) 0 63:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:7∈segment (Fusion196.P53InteriorContactAlias.phase 17) 0 63:=by decide +kernel
    exact ⟨7,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (Fusion196.P53InteriorContactAlias.phase 18) 0 63:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
theorem widthC (u v w z k:Nat):width (C 0 u v w z k)=888+2*(u+v+w+z+k):=by
  change 2*((segment (Fusion196.P53InteriorContactAlias.phase 0) 0 63++List.replicate u (qAt (Fusion196.P53InteriorContactAlias.phase 0) 63)++((segment (Fusion196.P53InteriorContactAlias.phase 0) 63 141++List.replicate v (qAt (Fusion196.P53InteriorContactAlias.phase 0) 141)++((segment (Fusion196.P53InteriorContactAlias.phase 0) 141 275++List.replicate w (qAt (Fusion196.P53InteriorContactAlias.phase 0) 275)++((segment (Fusion196.P53InteriorContactAlias.phase 0) 275 352++List.replicate z (qAt (Fusion196.P53InteriorContactAlias.phase 0) 352)++((segment (Fusion196.P53InteriorContactAlias.phase 0) 352 429++List.replicate k (qAt (Fusion196.P53InteriorContactAlias.phase 0) 429)++((raw (Fusion196.P53InteriorContactAlias.phase 0)).drop 429))))))))))).length+(Fusion196.P53InteriorContactAlias.phase 0).center.toList.length=_
  simp only [List.length_append,List.length_replicate]
  have h0:(segment (Fusion196.P53InteriorContactAlias.phase 0) 0 63).length=63:=by decide +kernel
  have h1:(segment (Fusion196.P53InteriorContactAlias.phase 0) 63 141).length=78:=by decide +kernel
  have h2:(segment (Fusion196.P53InteriorContactAlias.phase 0) 141 275).length=134:=by decide +kernel
  have h3:(segment (Fusion196.P53InteriorContactAlias.phase 0) 275 352).length=77:=by decide +kernel
  have h4:(segment (Fusion196.P53InteriorContactAlias.phase 0) 352 429).length=77:=by decide +kernel
  have hTail:((raw (Fusion196.P53InteriorContactAlias.phase 0)).drop 429).length=15:=by decide +kernel
  have hC:(Fusion196.P53InteriorContactAlias.phase 0).center.toList.length=0:=by decide +kernel
  rw [h0,h1,h2,h3,h4,hTail,hC]
  omega

theorem oddA (t u v y w z k:Nat)(ht:t<4):∃x∈(A t u v y w z k).pairs,x%2=1:=by
  have h:t=0∨t=1∨t=2∨t=3:=by omega
  rcases h with h0|h1|h2|h3
  · subst t
    have hp:11∈segment (Fusion196.P53PureDoubleSplit.phase 0) 0 54:=by decide +kernel
    exact ⟨11,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:5∈segment (Fusion196.P53PureDoubleSplit.phase 1) 0 54:=by decide +kernel
    exact ⟨5,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:7∈segment (Fusion196.P53PureDoubleSplit.phase 2) 0 54:=by decide +kernel
    exact ⟨7,prefix_mem _ _ _ _ _ hp,by decide⟩
  · subst t
    have hp:1∈segment (Fusion196.P53PureDoubleSplit.phase 3) 0 54:=by decide +kernel
    exact ⟨1,prefix_mem _ _ _ _ _ hp,by decide⟩
theorem widthA (u v y w z k:Nat):width (A 0 u v y w z k)=692+2*(u+v+y+w+z+k):=by
  change 2*((segment (Fusion196.P53PureDoubleSplit.phase 0) 0 54++List.replicate u (qAt (Fusion196.P53PureDoubleSplit.phase 0) 54)++((segment (Fusion196.P53PureDoubleSplit.phase 0) 54 112++List.replicate v (qAt (Fusion196.P53PureDoubleSplit.phase 0) 112)++((segment (Fusion196.P53PureDoubleSplit.phase 0) 112 169++List.replicate y (qAt (Fusion196.P53PureDoubleSplit.phase 0) 169)++((segment (Fusion196.P53PureDoubleSplit.phase 0) 169 226++List.replicate w (qAt (Fusion196.P53PureDoubleSplit.phase 0) 226)++((segment (Fusion196.P53PureDoubleSplit.phase 0) 226 283++List.replicate z (qAt (Fusion196.P53PureDoubleSplit.phase 0) 283)++((segment (Fusion196.P53PureDoubleSplit.phase 0) 283 340++List.replicate k (qAt (Fusion196.P53PureDoubleSplit.phase 0) 340)++((raw (Fusion196.P53PureDoubleSplit.phase 0)).drop 340))))))))))))).length+(Fusion196.P53PureDoubleSplit.phase 0).center.toList.length=_
  simp only [List.length_append,List.length_replicate]
  have h0:(segment (Fusion196.P53PureDoubleSplit.phase 0) 0 54).length=54:=by decide +kernel
  have h1:(segment (Fusion196.P53PureDoubleSplit.phase 0) 54 112).length=58:=by decide +kernel
  have h2:(segment (Fusion196.P53PureDoubleSplit.phase 0) 112 169).length=57:=by decide +kernel
  have h3:(segment (Fusion196.P53PureDoubleSplit.phase 0) 169 226).length=57:=by decide +kernel
  have h4:(segment (Fusion196.P53PureDoubleSplit.phase 0) 226 283).length=57:=by decide +kernel
  have h5:(segment (Fusion196.P53PureDoubleSplit.phase 0) 283 340).length=57:=by decide +kernel
  have hTail:((raw (Fusion196.P53PureDoubleSplit.phase 0)).drop 340).length=6:=by decide +kernel
  have hC:(Fusion196.P53PureDoubleSplit.phase 0).center.toList.length=0:=by decide +kernel
  rw [h0,h1,h2,h3,h4,h5,hTail,hC]
  omega

theorem realC (u v w z k n:Nat)(h0:Realizes n (C 0 u v w z k)):
    ∀t,t≤18→Realizes (orbit n t) (C t u v w z k):=by
  intro t;induction t with
  |zero=>intro _;exact h0
  |succ t ih=>
    intro ht
    exact complete_numeric_step (Fusion196.P53InteriorContactAlias.all_steps t u v w z k (by omega)) _ (ih (by omega))

theorem realA (u v y w z k n:Nat)(h0:Realizes n (A 0 u v y w z k)):
    ∀t,t≤3→Realizes (orbit n t) (A t u v y w z k):=by
  have h1:=complete_numeric_step (Fusion196.P53PureDoubleSplit.step0 u v y w z k) _ h0
  have h2:=complete_numeric_step (Fusion196.P53PureDoubleSplit.step1 u v y w z k) _ h1
  have h3:=complete_numeric_step (Fusion196.P53PureDoubleSplit.step2 u v y w z k) _ h2
  intro t ht
  have hh:t=0∨t=1∨t=2∨t=3:=by omega
  rcases hh with rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Every member of the five-dimensional boundary target family has a
    strictly narrower original source, with an exact hit-time increase by 15.
    The source is a different schema, so this is not recursive closure. -/
theorem boundary_descent (u v w z k m:Nat)
    (hm:Realizes m (A 0 (20+u) (20+v) 0 (20+w) (20+z) (20+k))):
    ∃ n,0<n∧Realizes n (C 0 u v w z k)∧
      width (C 0 u v w z k)+4=width (A 0 (20+u) (20+v) 0 (20+w) (20+z) (20+k))∧
      orbit n 19=orbit m 4∧∀h,FirstHit m h→FirstHit n (h+15):=by
  obtain ⟨n,hn,h0⟩:=complete_numeric_realization (Fusion196.P53InteriorContactAlias.all_steps 0 u v w z k (by decide))
  have hC:=realC u v w z k n h0
  have hA:=realA (20+u) (20+v) 0 (20+w) (20+z) (20+k) m hm
  have hR:=hC 18 (by decide)
  have hS:=hA 3 (by decide)
  change Realizes (orbit n 18) (Fusion196.P53InteriorContactAlias.row 18 u v w z k) at hR
  rw [Fusion196.P53InteriorContactAliasShape.same_target] at hR
  have hEq:orbit n 19=orbit m 4:=same_next hR hS
  refine ⟨n,hn,h0,?_,hEq,?_⟩
  · rw [widthC,widthA];omega
  · intro h hh
    have hb:4≤h:=by
      by_cases hlt:h<4
      · have hp:=real_odd_not_palindrome _ _ (hA h (by omega)) (oddA h (20+u) (20+v) 0 (20+w) (20+z) (20+k) (by omega))
        exact False.elim (hp hh.1)
      · omega
    have hN:∀i,i<19→¬Palindrome (orbit n i):=fun i hi=>real_odd_not_palindrome _ _ (hC i (by omega)) (oddC i u v w z k hi)
    have hK:=common_future_hit hEq hN hh hb
    rw [show 19+(h-4)=h+15 by omega] at hK
    exact hK

#print axioms boundary_descent
end Fusion196.P53InteriorContactAliasHit
