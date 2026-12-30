import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail

/-! Original37 sixth-one/zero-high-carry exclusions.
Structural helpers are credited exact copies from8cea; no pending
mathematical theorem is imported. SOURCE ONLY, canonical verification pending. -/
namespace W20ScalarT240.Terminal37LowOneCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem six_prefix (Q : List Nat) (hQ : 6≤Q.length) :
    Q.take 6=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0,Q.getD 5 0] := by
  rw [take_succ_getD Q 5 (by omega),five_prefix Q (by omega)] <;> rfl

private theorem seven_prefix (Q : List Nat) (hQ : 7≤Q.length) :
    Q.take 7=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,
      Q.getD 4 0,Q.getD 5 0,Q.getD 6 0] := by
  rw [take_succ_getD Q 6 (by omega),six_prefix Q (by omega)] <;> rfl

private theorem phase36_low_one_last (a b d e f g c U V X Y : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (heval : e≤18)
    (hf : f≤18) (hg : g≤18) (hc : c≤1)
    (hmode : (U=11 ∧ V=8 ∧ X=6 ∧ Y=3) ∨
      (U=15 ∧ V=13 ∧ X=11 ∧ Y=7))
    (he : partialEdgeB 36 [13,a,b,d,e,f,g] [12,U,V,X,Y,1] c=true) :
    f=11 ∧ g=9 ∧ c=0 := by
  let j := (g+c)/10
  let k := (f+j)/10
  let m := (e+k)/10
  let n := (d+m)/10
  let p := (b+n)/10
  let q := (a+p)/10
  let l1 := (a+1)/10
  let l2 := (b+l1)/10
  let l3 := (d+l2)/10
  let l4 := (e+l3)/10
  let l5 := (f+l4)/10
  have ej : j=(g+c)/10 := rfl
  have hj : j≤1 := by omega
  have ek : k=(f+j)/10 := rfl
  have hk : k≤1 := by omega
  have em : m=(e+k)/10 := rfl
  have hm : m≤1 := by omega
  have en : n=(d+m)/10 := rfl
  have hn : n≤1 := by omega
  have ep : p=(b+n)/10 := rfl
  have hp : p≤1 := by omega
  have eq : q=(a+p)/10 := rfl
  have hq : q≤1 := by omega
  have el1 : l1=(a+1)/10 := rfl
  have hl1 : l1≤1 := by omega
  have el2 : l2=(b+l1)/10 := rfl
  have hl2 : l2≤1 := by omega
  have el3 : l3=(d+l2)/10 := rfl
  have hl3 : l3≤1 := by omega
  have el4 : l4=(e+l3)/10 := rfl
  have hl4 : l4≤1 := by omega
  have el5 : l5=(f+l4)/10 := rfl
  have hl5 : l5≤1 := by omega
  have out := moving_output 36 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change (a+1)%10+(13+q)%10=12 at e0
  change (b+l1)%10+(a+p)%10=U at e1
  change (d+l2)%10+(b+n)%10=V at e2
  change (e+l3)%10+(d+m)%10=X at e3
  change (f+l4)%10+(e+k)%10=Y at e4
  change (g+l5)%10+(f+j)%10=1 at e5
  have ac : a=8 ∨ a=17 := by
    have bits : q=0 ∨ q=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e0 <;> omega
  have ech : (Y=3 ∧ (e=1 ∨ e=10)) ∨ (Y=7 ∧ (e=5 ∨ e=14)) := by
    rcases hmode with ⟨hU,hV,hX,hY⟩ | ⟨hU,hV,hX,hY⟩
    · have bc : b=3 ∨ b=12 := by
        have bits : p=0 ∨ p=1 := by omega
        rcases ac with rfl | rfl <;> rcases bits with bit | bit <;>
          simp [hU,bit,l1] at e1 <;> omega
      have dc : d=5 ∨ d=14 := by
        have bits : n=0 ∨ n=1 := by omega
        rcases bc with hb3 | hb12
        · have hl : l2=0 := by change (b+l1)/10=0; omega
          rcases bits with bit | bit <;> simp [hV,hb3,hl,bit] at e2 <;> omega
        · have hl : l2=1 := by change (b+l1)/10=1; omega
          rcases bits with bit | bit <;> simp [hV,hb12,hl,bit] at e2 <;> omega
      refine Or.inl ⟨hY,?_⟩
      have bits : m=0 ∨ m=1 := by omega
      rcases dc with hd5 | hd14
      · have hl : l3=0 := by change (d+l2)/10=0; omega
        rcases bits with bit | bit <;> simp [hX,hd5,hl,bit] at e3 <;> omega
      · have hl : l3=1 := by change (d+l2)/10=1; omega
        rcases bits with bit | bit <;> simp [hX,hd14,hl,bit] at e3 <;> omega
    · have bc : b=7 ∨ b=16 := by
        have bits : p=0 ∨ p=1 := by omega
        rcases ac with rfl | rfl <;> rcases bits with bit | bit <;>
          simp [hU,bit,l1] at e1 <;> omega
      have dc : d=6 ∨ d=15 := by
        have bits : n=0 ∨ n=1 := by omega
        rcases bc with hb7 | hb16
        · have hl : l2=0 := by change (b+l1)/10=0; omega
          rcases bits with bit | bit <;> simp [hV,hb7,hl,bit] at e2 <;> omega
        · have hl : l2=1 := by change (b+l1)/10=1; omega
          rcases bits with bit | bit <;> simp [hV,hb16,hl,bit] at e2 <;> omega
      refine Or.inr ⟨hY,?_⟩
      have bits : m=0 ∨ m=1 := by omega
      rcases dc with hd6 | hd15
      · have hl : l3=0 := by change (d+l2)/10=0; omega
        rcases bits with bit | bit <;> simp [hX,hd6,hl,bit] at e3 <;> omega
      · have hl : l3=1 := by change (d+l2)/10=1; omega
        rcases bits with bit | bit <;> simp [hX,hd15,hl,bit] at e3 <;> omega
  have fc : f=2 ∨ f=11 := by
    have bits : k=0 ∨ k=1 := by omega
    rcases ech with ⟨hY,hec⟩ | ⟨hY,hec⟩
    · rcases hec with he1 | he10
      · have hl : l4=0 := by change (e+l3)/10=0; omega
        rcases bits with bit | bit <;> simp [hY,he1,hl,bit] at e4 <;> omega
      · have hl : l4=1 := by change (e+l3)/10=1; omega
        rcases bits with bit | bit <;> simp [hY,he10,hl,bit] at e4 <;> omega
    · rcases hec with he5 | he14
      · have hl : l4=0 := by change (e+l3)/10=0; omega
        rcases bits with bit | bit <;> simp [hY,he5,hl,bit] at e4 <;> omega
      · have hl : l4=1 := by change (e+l3)/10=1; omega
        rcases bits with bit | bit <;> simp [hY,he14,hl,bit] at e4 <;> omega
  have jbits : j=0 ∨ j=1 := by omega
  rcases fc with hf2 | hf11
  · have hl : l5=0 := by change (f+l4)/10=0; omega
    rcases jbits with bit | bit <;> simp [hf2,hl,bit] at e5 <;> omega
  · have hl : l5=1 := by change (f+l4)/10=1; omega
    rcases jbits with hj0 | hj1
    · simp [hf11,hl,hj0] at e5
      have hg9 : g=9 := by omega
      exact ⟨hf11,hg9,by omega⟩
    · simp [hf11,hl,hj1] at e5

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (List.all_eq_true.mp hc.2) t (List.mem_range.mpr ht)

/-- Neither of these two actual37 six-prefixes can have zero high carry.
Their common moving36 predecessor has the forbidden nine tail at depth7. -/
theorem caps_phase37_low_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h37 : (rows.getD (b+37) []).take 6=[12,11,8,6,3,1] ∨
      (rows.getD (b+37) []).take 6=[12,15,13,11,7,1])
    (htarget : highCarry (b+37) (rows.getD (b+37) []) 6=0) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let A := (Q 36).getD 1 0
  let B := (Q 36).getD 2 0
  let D := (Q 36).getD 3 0
  let E := (Q 36).getD 4 0
  let F := (Q 36).getD 5 0
  let G := (Q 36).getD 6 0
  let c := highCarry (b+36) (Q 36) 7
  obtain ⟨U,V,X,Y,hmode,p37six⟩ :
      ∃ U V X Y : Nat,
        ((U=11 ∧ V=8 ∧ X=6 ∧ Y=3) ∨ (U=15 ∧ V=13 ∧ X=11 ∧ Y=7)) ∧
        (Q 37).take 6=[12,U,V,X,Y,1] := by
    rcases h37 with hA | hB
    · exact ⟨11,8,6,3,Or.inl ⟨rfl,rfl,rfl,rfl⟩,hA⟩
    · exact ⟨15,13,11,7,Or.inr ⟨rfl,rfl,rfl,rfl⟩,hB⟩
  have hw6 := caps_width_six width rows hc
  have hw7 : 7≤width := by
    by_contra h
    have hw : width=6 := by omega
    have tail := caps_scalar_tail width rows hc (b+37) (by omega)
    rw [hw] at tail
    change (Q 37).getD 5 0=scalar (b+37) at tail
    have observed := congrArg (fun P : List Nat => P.getD 5 0) p37six
    have hone : (Q 37).getD 5 0=1 := by
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (show 5<6 by decide)] using observed
    have scalars : scalar (b+37)=16 ∨ scalar (b+37)=10 ∨ scalar (b+37)=4 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    omega
  have len36 : (Q 36).length=width :=
    (caps_head_data width rows hc (b+36) (by omega)).source_length
  have head36 := caps_head_eq_bulk_outside_exceptions width rows hc (b+36)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+36)).getD (cut (b+36)%20) 0=13 ∧
      leftLow (b+36) (cut (b+36))=0 ∧
      clock (b+36)=1 ∧ advance (b+36)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head36
  rw [ports.1] at head36
  change (Q 36).getD 0 0=13 at head36
  have p36seven : (Q 36).take 7=[13,A,B,D,E,F,G] := by
    have h := seven_prefix (Q 36) (by omega)
    change (Q 36).take 7=[(Q 36).getD 0 0,A,B,D,E,F,G] at h
    rw [head36] at h
    exact h
  have edge36 := caps_window_partial_edge width rows hc b hb
    36 (by decide) 7 (by decide) hw7
  change partialEdgeB 36 ((Q 36).take 7) ((Q 37).take 6) c=true at edge36
  rw [p36seven,p37six] at edge36
  have bounds := partial_bounds 36 _ _ _ edge36
  have hA : A≤18 := bounds.1 _ (by simp)
  have hB : B≤18 := bounds.1 _ (by simp)
  have hD : D≤18 := bounds.1 _ (by simp)
  have hE : E≤18 := bounds.1 _ (by simp)
  obtain ⟨hF,hG,hc0⟩ := phase36_low_one_last A B D E F G c U V X Y
    hA hB hD hE (bounds.1 _ (by simp)) (bounds.1 _ (by simp))
    bounds.2 hmode edge36
  have lowone : lowCarry (b+36) (Q 36) 7=1 := by
    change (norm ((Q 36).take 7) (leftLow (b+36) (cut (b+36)))).2=1
    rw [p36seven,hF,hG,ports.2.1]
    change (9+(11+(E+(D+(B+(A+1)/10)/10)/10)/10)/10)/10=1
    have h1 : (A+1)/10≤1 := by omega
    have h2 : (B+(A+1)/10)/10≤1 := by omega
    have h3 : (D+(B+(A+1)/10)/10)/10≤1 := by omega
    have h4 : (E+(D+(B+(A+1)/10)/10)/10)/10≤1 := by omega
    have carry : (11+(E+(D+(B+(A+1)/10)/10)/10)/10)/10=1 := by omega
    rw [carry]
  have actualEdge := caps_edge_at width rows hc (b+36) (by omega)
  have next : (b+36+1)%240=b+37 := by omega
  rw [next] at actualEdge
  exact MovingNineTail.moving_nine_tail_impossible
    width (b+36) (b+37) (Q 36) (Q 37) 7 actualEdge
    ports.2.2.1 ports.2.2.2 (by decide) hw7 hG lowone hc0 htarget

#print axioms caps_phase37_low_one_excluded
end W20ScalarT240.Terminal37LowOneCut
