import P196.Actual196FullBCentreFinite
import P196.Actual196BSourceHistory

/-!
The complete B word cannot retain its five genuine predecessor rows.
All row functions are kept together through every ordinary column and
through the two different centre parities. The finite closure supplies
an invariant, with no bound on the number of stationary columns.
-/
namespace Actual196FullBExclusion

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open OverflowNormalizationCertificate NormalizationBridge
open SevenColumnProjection Direct196Overflow
open Actual196FullBCentreFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure CentreRows (k : Nat) (j h g f e d : Nat → Nat) : Prop where
  j_admissible : Admissible (2*k) j
  h_admissible : Admissible (2*k+1) h
  g_admissible : Admissible (2*k+2) g
  f_admissible : Admissible (2*k+2) f
  e_admissible : Admissible (2*k+2) e
  j_exit : carry j (2*k) = 1
  h_exit : carry h (2*k+1) = 1
  g_exit : carry g (2*k+2) = 0
  f_exit : carry f (2*k+2) = 0
  e_exit : carry e (2*k+2) = 0
  j_first : j 0=9 ∧ j 1=17 ∧ (j 2=1 ∨ j 2=10)
  h_first : h 0=10 ∧ h 1=7 ∧ h 2=9
  g_first : g 0=1 ∧ g 1=8 ∧ g 2=17
  f_first : f 0=2 ∧ f 1=17 ∧ f 2=14
  e_first : e 0=5 ∧ e 1=15 ∧ e 2=9
  d_first : d 0=11 ∧ d 1=11
  d_zero : ∀ i, 2≤i → i≤k → d i=0
  jh : ∀ i, i<2*k+1 → nextColumns j (2*k) i = h i
  hg : ∀ i, i<2*k+2 → nextColumns h (2*k+1) i = g i
  gf : ∀ i, i<2*k+2 → nextColumns g (2*k+2) i = f i
  fe : ∀ i, i<2*k+2 → nextColumns f (2*k+2) i = e i
  ed : ∀ i, i<2*k+2 → nextColumns e (2*k+2) i = d i

def vector (k : Nat) (j h g f e : Nat → Nat) (i : Nat) : List Nat :=
  [traceState j (2*k) 1 i, traceState h (2*k+1) 1 i,
   traceState g (2*k+2) 0 i, traceState f (2*k+2) 0 i,
   traceState e (2*k+2) 0 i]

private theorem row_edge (q r : Nat → Nat) (N M b i : Nat)
    (ha : Admissible N q) (hb : b=0 ∨ b=1) (hc : carry q N=b)
    (hi : i<N) (hiM : i<M)
    (hlink : ∀ x, x<M → nextColumns q N x=r x) :
    (traceState q N b (i+1),r i) ∈ edge (traceState q N b i) (q i) b := by
  have he := edge_trace q N b i ha.2.2.1 ha.2.2.2.1 hi hb hc
  rw [hlink i hiM] at he
  exact he

private theorem five_edges
    (s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 a0 a1 a2 a3 a4 a5 : Nat)
    (h0 : (t0,a1) ∈ edge s0 a0 1)
    (h1 : (t1,a2) ∈ edge s1 a1 1)
    (h2 : (t2,a3) ∈ edge s2 a2 0)
    (h3 : (t3,a4) ∈ edge s3 a3 0)
    (h4 : (t4,a5) ∈ edge s4 a4 0) :
    [t0,t1,t2,t3,t4] ∈ scan [s0,s1,s2,s3,s4]
      [a0,a1,a2,a3,a4,a5] growth ∧
    ([t0,t1,t2,t3,t4],a5) ∈ feed [s0,s1,s2,s3,s4] a0 growth := by
  constructor
  · exact scan_cons_mem _ _ _ _ _ _ _ _ _ h0
      (scan_cons_mem _ _ _ _ _ _ _ _ _ h1
      (scan_cons_mem _ _ _ _ _ _ _ _ _ h2
      (scan_cons_mem _ _ _ _ _ _ _ _ _ h3
      (scan_cons_mem _ _ _ _ _ _ _ _ _ h4
      (by simp only [scan,List.mem_singleton])))))
  · exact feed_cons_mem _ _ _ _ _ _ _ _ _ h0
      (feed_cons_mem _ _ _ _ _ _ _ _ _ h1
      (feed_cons_mem _ _ _ _ _ _ _ _ _ h2
      (feed_cons_mem _ _ _ _ _ _ _ _ _ h3
      (feed_cons_mem _ _ _ _ _ _ _ _ _ h4
      (by simp only [feed,List.mem_singleton])))))

private theorem ordinary_step (k : Nat) (j h g f e d : Nat → Nat)
    (hr : CentreRows k j h g f e d) (i : Nat) (hi : i<k) :
    vector k j h g f e (i+1) ∈ scan (vector k j h g f e i)
      [j i,h i,g i,f i,e i,d i] growth ∧
    (vector k j h g f e (i+1),d i) ∈
      feed (vector k j h g f e i) (j i) growth := by
  have hj := row_edge j h (2*k) (2*k+1) 1 i hr.j_admissible
    (Or.inr rfl) hr.j_exit (by omega) (by omega) hr.jh
  have hh := row_edge h g (2*k+1) (2*k+2) 1 i hr.h_admissible
    (Or.inr rfl) hr.h_exit (by omega) (by omega) hr.hg
  have hg := row_edge g f (2*k+2) (2*k+2) 0 i hr.g_admissible
    (Or.inl rfl) hr.g_exit (by omega) (by omega) hr.gf
  have hf := row_edge f e (2*k+2) (2*k+2) 0 i hr.f_admissible
    (Or.inl rfl) hr.f_exit (by omega) (by omega) hr.fe
  have he := row_edge e d (2*k+2) (2*k+2) 0 i hr.e_admissible
    (Or.inl rfl) hr.e_exit (by omega) (by omega) hr.ed
  exact five_edges _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj hh hg hf he

private theorem vector_initial (k : Nat) (j h g f e d : Nat → Nat)
    (hr : CentreRows k j h g f e d) :
    vector k j h g f e 0 = initial := by
  unfold vector
  rw [traceState_initial j (2*k) 1 hr.j_exit,
      traceState_initial h (2*k+1) 1 hr.h_exit,
      traceState_initial g (2*k+2) 0 hr.g_exit,
      traceState_initial f (2*k+2) 0 hr.f_exit,
      traceState_initial e (2*k+2) 0 hr.e_exit]
  rfl

private theorem state_at_centre (k : Nat) (j h g f e d : Nat → Nat)
    (hk : 3≤k) (hr : CentreRows k j h g f e d) :
    vector k j h g f e k ∈ states := by
  have h0 := (ordinary_step k j h g f e d hr 0 (by omega)).1
  rw [vector_initial k j h g f e d hr,hr.j_first.1,hr.h_first.1,
      hr.g_first.1,hr.f_first.1,hr.e_first.1,hr.d_first.1] at h0
  have h1 := (ordinary_step k j h g f e d hr 1 (by omega)).1
  rw [hr.j_first.2.1,hr.h_first.2.1,hr.g_first.2.1,
      hr.f_first.2.1,hr.e_first.2.1,hr.d_first.2] at h1
  have h2 := (ordinary_step k j h g f e d hr 2 (by omega)).1
  rw [hr.h_first.2.2,hr.g_first.2.2,hr.f_first.2.2,
      hr.e_first.2.2,hr.d_zero 2 (by decide) (by omega)] at h2
  have hbase := initial_three (vector k j h g f e 1)
    (vector k j h g f e 2) (vector k j h g f e 3)
    (j 2) hr.j_first.2.2 h0 h1 h2
  have reach : ∀ n, n+3≤k → vector k j h g f e (n+3) ∈ states := by
    intro n
    induction n with
    | zero =>
        intro _hn
        exact hbase
    | succ n ih =>
        intro hn
        have hi : n+3<k := by omega
        have hf := (ordinary_step k j h g f e d hr (n+3) hi).2
        rw [hr.d_zero (n+3) (by omega) (by omega)] at hf
        have hq : j (n+3)<19 := by
          have hb := hr.j_admissible.2.2.1 (n+3) (by omega)
          omega
        have ht := zero_step (vector k j h g f e (n+3))
          (vector k j h g f e (n+3+1)) (j (n+3))
          (ih (by omega)) hq hf
        rw [show n+3+1=Nat.succ n+3 by omega] at ht
        exact ht
  have he := reach (k-3) (by omega)
  rw [show k-3+3=k by omega] at he
  exact he

private theorem balanced_mid (q : Nat → Nat) (N b i : Nat)
    (ha : Admissible N q) (hN : N=2*i) :
    traceState q N b i % 2 = traceState q N b i / 2 % 2 := by
  have hf := traceState_fields q N b i ha.2.2.1 (by omega)
  rw [show N-i=i by omega] at hf
  exact hf.1.trans hf.2.1.symm

theorem five_rows_centre_impossible (k : Nat) (j h g f e d : Nat → Nat)
    (hk : 3≤k) (hr : CentreRows k j h g f e d) : False := by
  let sj := traceState j (2*k) 1 k
  let sh := traceState h (2*k+1) 1 k
  let sg := traceState g (2*k+2) 0 k
  let sf := traceState f (2*k+2) 0 k
  let se := traceState e (2*k+2) 0 k
  let tg := traceState g (2*k+2) 0 (k+1)
  let tf := traceState f (2*k+2) 0 (k+1)
  let te := traceState e (2*k+2) 0 (k+1)
  have hs : [sj,sh,sg,sf,se] ∈ states :=
    state_at_centre k j h g f e d hk hr
  have hj : sj%2=sj/2%2 :=
    balanced_mid j (2*k) 1 k hr.j_admissible rfl
  have jfields := traceState_fields j (2*k) 1 k
    hr.j_admissible.2.2.1 (by omega)
  have jdelay : sj/4=extended j (2*k) k := by
    simpa only [show 2*k-k=k by omega,if_pos rfl] using jfields.2.2
  have hcentre : h k=2*(sj/4) := by
    calc
      h k = nextColumns j (2*k) k := (hr.jh k (by omega)).symm
      _ = 2*extended j (2*k) k := even_center_overflow j k hr.j_exit
      _ = 2*(sj/4) := by rw [jdelay]
  have hfields := traceState_fields h (2*k+1) 1 k
    hr.h_admissible.2.2.1 (by omega)
  have hlow : sh%2=carry h k := hfields.1
  have hhigh : sh/2%2=carry h (2*k+1-k) := hfields.2.1
  have hdelay : sh/4=extended h (2*k+1) (k+1) := by
    simpa only [show 2*k+1-k=k+1 by omega,if_pos rfl] using hfields.2.2
  have hh : (2*(sj/4)+sh%2)/10=sh/2%2 := by
    rw [hlow,hhigh,odd_center_carry h k,hcentre]
  have hout : (2*(sj/4)+sh%2)%10+sh/4=g k := by
    calc
      (2*(sj/4)+sh%2)%10+sh/4 =
          (h k+carry h k)%10+extended h (2*k+1) (k+1) := by
            rw [hlow,hdelay,hcentre]
      _ = nextColumns h (2*k+1) k := (odd_center_overflow h k hr.h_exit).symm
      _ = g k := hr.hg k (by omega)
  have heg := row_edge g f (2*k+2) (2*k+2) 0 k hr.g_admissible
    (Or.inl rfl) hr.g_exit (by omega) (by omega) hr.gf
  have hef := row_edge f e (2*k+2) (2*k+2) 0 k hr.f_admissible
    (Or.inl rfl) hr.f_exit (by omega) (by omega) hr.fe
  have hee := row_edge e d (2*k+2) (2*k+2) 0 k hr.e_admissible
    (Or.inl rfl) hr.e_exit (by omega) (by omega) hr.ed
  have ht : ([tg,tf,te],d k) ∈ feed [sg,sf,se] (g k) [0,0,0] :=
    feed_cons_mem _ _ _ _ _ _ _ _ _ heg
      (feed_cons_mem _ _ _ _ _ _ _ _ _ hef
      (feed_cons_mem _ _ _ _ _ _ _ _ _ hee
      (by simp only [feed,List.mem_singleton])))
  rw [hr.d_zero k (by omega) (Nat.le_refl k),←hout] at ht
  have hbalanced : ∀ s, s ∈ [tg,tf,te] → s%2=s/2%2 := by
    intro s hm
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact balanced_mid g (2*k+2) 0 (k+1) hr.g_admissible (by omega)
    · exact balanced_mid f (2*k+2) 0 (k+1) hr.f_admissible (by omega)
    · exact balanced_mid e (2*k+2) 0 (k+1) hr.e_admissible (by omega)
  exact terminal_impossible sj sh sg sf se [tg,tf,te] hs hj hh ht hbalanced

private theorem three_values (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3=[a,b,c]) :
    q 0=a ∧ q 1=b ∧ q 2=c := by
  refine ⟨?_,?_,?_⟩
  · simpa using ZeroGapBWhole.prefix_value q 3 _ hp 0 (by decide)
  · simpa using ZeroGapBWhole.prefix_value q 3 _ hp 1 (by decide)
  · simpa using ZeroGapBWhole.prefix_value q 3 _ hp 2 (by decide)

private theorem source_three (q : Nat → Nat) (m : Nat) (hm : 1 ≤ m)
    (hp : wordPrefix q (m+4)=ZeroGapB.source m) :
    wordPrefix q 3=[5,15,9] := by
  cases m with
  | zero => omega
  | succ n =>
      have h0 : q 0=5 := by
        simpa [ZeroGapB.source] using ZeroGapBWhole.prefix_value q (n+1+4) _ hp 0 (by omega)
      have h1 : q 1=15 := by
        simpa [ZeroGapB.source] using ZeroGapBWhole.prefix_value q (n+1+4) _ hp 1 (by omega)
      have h2 : q 2=9 := by
        simpa [ZeroGapB.source,List.replicate_succ] using
          ZeroGapBWhole.prefix_value q (n+1+4) _ hp 2 (by omega)
      change [q 0,q 1,q 2]=[5,15,9]
      rw [h0,h1,h2]

private theorem target_values (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m+4)=ZeroGapB.target m 11) :
    q 0=11 ∧ q 1=11 ∧
      (∀ i, 2≤i → i<m+2 → q i=0) ∧ q (m+2)=11 ∧ q (m+3)=11 := by
  have h0 : q 0=11 := by
    simpa [ZeroGapB.target] using ZeroGapBWhole.prefix_value q (m+4) _ hp 0 (by omega)
  have h1 : q 1=11 := by
    simpa [ZeroGapB.target] using ZeroGapBWhole.prefix_value q (m+4) _ hp 1 (by omega)
  have hz : ∀ i, 2≤i → i<m+2 → q i=0 := by
    intro i hi hlo
    have hv := ZeroGapBWhole.prefix_value q (m+4) _ hp i (by omega)
    have he : (ZeroGapB.target m 11).getD i 0=0 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
      have hij : i=j+1+1 := by omega
      rw [hij]
      change (List.replicate m 0 ++ [11,11]).getD j 0=0
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp only [List.length_replicate]; omega)]
      simp [List.getElem?_replicate,show j<m by omega]
    exact hv.trans he
  have hr0 := ZeroGapBWhole.prefix_value q (m+4) _ hp (m+2) (by omega)
  have hr1 := ZeroGapBWhole.prefix_value q (m+4) _ hp (m+3) (by omega)
  have he0 : (ZeroGapB.target m 11).getD (m+2) 0=11 := by
    change (List.replicate m 0 ++ [11,11]).getD m 0=11
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
    simp
  have he1 : (ZeroGapB.target m 11).getD (m+3) 0=11 := by
    change (List.replicate m 0 ++ [11,11]).getD (m+1) 0=11
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
    simp [show m + 1 - m = 1 by omega]
  exact ⟨h0,h1,hz,hr0.trans he0,hr1.trans he1⟩

/-- This excludes the complete-width B word on the supplied actual row,
using its own five predecessors and their true centre identities. -/
theorem actual_full_B_impossible (t L m : Nat) (d : Nat → Nat)
    (ht : 105≤t) (hm : 4≤m) (hL : L=m+4)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11) : False := by
  subst L
  obtain ⟨e,f,g,h,j,hr,hed,hwidth⟩ :=
    Actual196BSourceHistory.actual_B_five_rows t (m+4) m d
      ht hm (Nat.le_refl _) hd hp
  have heven : m%2=0 := by
    rcases hwidth with hfull | hnonfull
    · exact hfull.2
    · omega
  let k := m/2+1
  have hk : 3≤k := by dsimp [k]; omega
  have hW : m+4=2*k+2 := by dsimp [k]; omega
  have hJ : m+4-2=2*k := by omega
  have hH : m+4-1=2*k+1 := by omega
  let qj := columnSum j (m+4-2)
  let qh := columnSum h (m+4-1)
  let qg := columnSum g (m+4)
  let qf := columnSum f (m+4)
  let qe := columnSum e (m+4)
  let qd := columnSum d (m+4)
  have hjp : qj 0=9 ∧ qj 1=17 ∧ (qj 2=1 ∨ qj 2=10) := by
    rcases hr.j_prefix with hone | hten
    · obtain ⟨h0,h1,h2⟩ := three_values qj 9 17 1 hone
      exact ⟨h0,h1,Or.inl h2⟩
    · obtain ⟨h0,h1,h2⟩ := three_values qj 9 17 10 hten
      exact ⟨h0,h1,Or.inr h2⟩
  have hep := three_values qe 5 15 9
    (source_three qe m (by omega) hr.e_prefix)
  have hdp := target_values qd m hp
  have rows : CentreRows k qj qh qg qf qe qd := by
    refine {
      j_admissible := ?_
      h_admissible := ?_
      g_admissible := ?_
      f_admissible := ?_
      e_admissible := ?_
      j_exit := ?_
      h_exit := ?_
      g_exit := ?_
      f_exit := ?_
      e_exit := ?_
      j_first := hjp
      h_first := three_values qh 10 7 9 hr.h_prefix
      g_first := three_values qg 1 8 17 hr.g_prefix
      f_first := three_values qf 2 17 14 hr.f_prefix
      e_first := hep
      d_first := ⟨hdp.1,hdp.2.1⟩
      d_zero := ?_
      jh := ?_
      hg := ?_
      gf := ?_
      fe := ?_
      ed := ?_
    }
    · rw [←hJ]
      exact canonical_admissible _ _ _ hr.j_can
    · rw [←hH]
      exact canonical_admissible _ _ _ hr.h_can
    · rw [←hW]
      exact canonical_admissible _ _ _ hr.g_can
    · rw [←hW]
      exact canonical_admissible _ _ _ hr.f_can
    · rw [←hW]
      exact canonical_admissible _ _ _ hr.e_can
    · rw [←hJ]
      exact hr.j_carry
    · rw [←hH]
      exact hr.h_carry
    · rw [←hW]
      exact hr.g_carry
    · rw [←hW]
      exact hr.f_carry
    · rw [←hW]
      exact hr.e_carry
    · intro i hi hik
      exact hdp.2.2.1 i hi (by omega)
    · intro i hi
      rw [←hJ]
      exact hr.jh.2 i (by omega)
    · intro i hi
      rw [←hH]
      exact hr.hg.2 i (by omega)
    · intro i hi
      rw [←hW]
      exact hr.gf.2 i (by omega)
    · intro i hi
      rw [←hW]
      exact hr.fe.2 i (by omega)
    · intro i hi
      rw [←hW]
      exact hed.2 i (by omega)
  exact five_rows_centre_impossible k qj qh qg qf qe qd hk rows

#print axioms five_rows_centre_impossible
#print axioms actual_full_B_impossible

end Actual196FullBExclusion
