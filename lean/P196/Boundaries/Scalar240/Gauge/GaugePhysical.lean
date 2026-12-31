import P196.Boundaries.Scalar240.Gauge.GaugeLists
import P196.Boundaries.Scalar240.Gauge.GaugeFrame

/-! The full arbitrary-width physical edge transport. Every original
normalizer inlet, exit, crop equation and coefficient bound is retained. -/
namespace W20ScalarGauge
open W20ScalarT240
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem prefix_normalization (P : List Nat) (lo hi co ln hn cn w : Nat)
    (hP : ∀x∈P,x≤18) (hlo : lo≤1) (hco : co≤1)
    (hL : (norm P lo).2=co) (hH : (norm P.reverse co).2=hi)
    (hc : cn=1-co)
    (hql : (w+ln)/10=1-lo) (hqh : (w+(1-hi))/10=hn) :
    norm (w::complement P) ln=((w+ln)%10::digitComplement (norm P lo).1,cn) ∧
    norm (w::complement P).reverse cn=
      (digitComplement (norm P.reverse co).1++[(w+(1-hi))%10],hn) := by
  have hPr : ∀x∈P.reverse,x≤18 := by simpa only [List.mem_reverse] using hP
  have hnl := norm_complement P lo hP hlo
  have hnh := norm_complement P.reverse co hPr hco
  have hrev : (complement P).reverse=complement P.reverse := by simp [complement]
  constructor
  · simp only [norm,hql,hnl,hL,←hc]
  · rw [List.reverse_cons,hrev,norm_append,hc,hnh]
    simp only [hH,norm,hqh]

theorem suffix_normalization (P : List Nat) (lo hi co ln hn cn s : Nat)
    (hP : ∀x∈P,x≤18) (hlo : lo≤1) (hco : co≤1)
    (hL : (norm P lo).2=co) (hH : (norm P.reverse co).2=hi)
    (hc : cn=1-co) (hl : ln=1-lo) (hh : hn=1-hi)
    (hs : (s+cn)/10=cn) :
    norm (complement P++[s]) ln=
      (digitComplement (norm P lo).1++[(s+cn)%10],cn) ∧
    norm (complement P++[s]).reverse cn=
      ((s+cn)%10::digitComplement (norm P.reverse co).1,hn) := by
  have hPr : ∀x∈P.reverse,x≤18 := by simpa only [List.mem_reverse] using hP
  have hnl := norm_complement P lo hP hlo
  have hnh := norm_complement P.reverse co hPr hco
  have hrev : (complement P).reverse=complement P.reverse := by simp [complement]
  constructor
  · rw [norm_append,hl,hnl]
    simp only [hL,←hc,norm,hs]
  · simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,hrev,norm,hs]
    rw [hc,hnh,hH,←hh]

theorem gaugeRow_bound (r t : Nat) (P : List Nat)
    (hl : leftCell t≤18) (hs : scalarR r t≤18) :
    ∀x∈gaugeRow r t P,x≤18 := by
  have hb : ∀x∈complement P,x≤18 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    omega
  unfold gaugeRow
  split
  · simpa only [List.forall_mem_cons] using And.intro hl hb
  · simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro hb hs

theorem edgeR_of_raw_eq (r width t : Nat) (src dst : List Nat)
    (hw : 0<width) (hs : src.length=width) (hd : dst.length=width)
    (hb : ∀x∈src,x≤18) (hbd : ∀x∈dst,x≤18)
    (hl : (norm src (leftLow t (cut t))).2=carryR r t)
    (hh : (norm src.reverse (carryR r t)).2=leftHigh t (cut t))
    (hr : rawR r width t src=
      if advance t=1 then borderCell t::dst else dst++[scalarR r ((t+1)%240)]) :
    edgeR r width t src dst=true := by
  simp only [edgeR,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨hw,hs⟩,hd⟩,?_⟩,?_⟩,hl⟩,hh⟩,?_⟩
  · simpa only [List.all_eq_true,decide_eq_true_eq] using hb
  · simpa only [List.all_eq_true,decide_eq_true_eq] using hbd
  · split
    · rename_i ha
      simp only [ha,↓reduceIte] at hr
      simp [hr,borderCell]
    · rename_i ha
      simp only [ha,↓reduceIte] at hr
      simp [hr,List.take_append,hd,List.getElem?_append_right]

theorem edge_transport_from_facts (shift delta : Nat) (hshift : shift%4=2)
    (r : Fin 6) (width t : Nat) (src dst : List Nat) :
    (ht : t<240) →
    (hf : FrameFacts shift t) →
    (hsc : ScalarFacts shift delta r.val t) →
    (he : edgeR r.val width ((t+shift)%240) src dst=true) →
    (edgeR ((r.val+delta)%6) (width+1) t
      (gaugeRow ((r.val+delta)%6) t src)
      (gaugeRow ((r.val+delta)%6) ((t+1)%240) dst)=true) := fun _ht hf hsc he => by
  let u := (t+shift)%240
  let R := (r.val+delta)%6
  let nt := (t+1)%240
  change edgeR R (width+1) t (gaugeRow R t src) (gaugeRow R nt dst)=true
  change edgeR r.val width u src dst=true at he
  have holdraw := edge_raw_eq r.val width u src dst he
  have he' := he
  simp only [edgeR,Bool.and_eq_true,decide_eq_true_eq] at he'
  rcases he' with ⟨⟨⟨⟨⟨⟨⟨hw,hs⟩,hd⟩,hb⟩,hbd⟩,hL⟩,hH⟩,hout⟩
  have hP : ∀x∈src,x≤18 := by simpa only [List.all_eq_true,decide_eq_true_eq] using hb
  rcases hf with ⟨hlo,hhi,hwc,hwnc,hports,hcase0,hcase3,hcase2⟩
  rcases hsc with ⟨hscb,hscnb,hc,hz,hstable,hsnext,hdouble⟩
  change carryR R t=1-carryR r.val u at hc
  change digitR R t=9-digitR r.val u at hz
  change (scalarR R t+carryR R t)/10=carryR R t at hstable
  change scalarR R ((t+1)%240)=18-scalarR r.val ((u+1)%240) at hsnext
  change scalarR R nt=2*digitR R t at hdouble
  have hco : carryR r.val u≤1 := by unfold carryR;split <;> omega
  have hu2 : u%2=t%2 := by dsimp [u];omega
  have hclock : clock u=clock t := by simp only [clock,hu2]
  have hy : leftHighDigit u (cut u+19)≤9 := by unfold leftHighDigit;omega
  have hzold : digitR r.val u≤9 := by unfold digitR;omega
  let U := (norm src (leftLow u (cut u))).1
  let H := (norm src.reverse (carryR r.val u)).1.reverse
  have hUb : ∀x∈U,x≤9 := norm_digit_bound src _
  have hHb : ∀x∈H,x≤9 := by
    simpa only [H,List.mem_reverse] using norm_digit_bound src.reverse (carryR r.val u)
  have hLen : U.length=H.length := by simp only [U,H,List.length_reverse,norm_length]
  have holdwin := rawR_window r.val width u src hw hs
  rw [hclock] at holdwin
  have hslen : (gaugeRow R t src).length=width+1 := by rw [gaugeRow_length,hs]
  have hdlen : (gaugeRow R nt dst).length=width+1 := by rw [gaugeRow_length,hd]
  have hsbound := gaugeRow_bound R t src hwc hscb
  have hdbound := gaugeRow_bound R nt dst hwnc hscnb
  by_cases hp : leftPad t=true
  · simp only [hp,↓reduceIte] at hports
    rcases hports with ⟨hql,hqh,hh⟩
    change (clock t≠0 → prefixHigh shift t=9-leftHighDigit u (cut u+19)) at hh
    have hnorm := prefix_normalization src (leftLow u (cut u)) (leftHigh u (cut u))
      (carryR r.val u) (leftLow t (cut t)) (leftHigh t (cut t)) (carryR R t)
      (leftCell t) hP hlo hco hL hH hc hql hqh
    have hnL : norm (gaugeRow R t src) (leftLow t (cut t))=
        (prefixLow t::digitComplement U,carryR R t) := by
      simpa only [gaugeRow,hp,↓reduceIte,leftCell,prefixLow,U] using hnorm.1
    have hnH : norm (gaugeRow R t src).reverse (carryR R t)=
        (digitComplement (norm src.reverse (carryR r.val u)).1++[prefixHigh shift t],
          leftHigh t (cut t)) := by
      simpa only [gaugeRow,hp,↓reduceIte,leftCell,prefixHigh,u] using hnorm.2
    have hrawnew : rawR R (width+1) t (gaugeRow R t src)=
        (prefixLow t+(if clock t=0 then prefixHigh shift t else leftHighDigit t (cut t+19)))::
          complement (rawR r.val width u src) := by
      rw [rawR_window R (width+1) t _ (by omega) hslen,hnL,hnH]
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.singleton_append,digitComplement,←List.map_reverse]
      change window (clock t) _ (digitR R t) (prefixLow t::digitComplement U)
        (prefixHigh shift t::digitComplement H)=_
      rw [hz,window_prefix _ _ _ _ _ _ U H hUb hHb hy hzold hh,←holdwin]
    apply edgeR_of_raw_eq R (width+1) t _ _ (by omega) hslen hdlen hsbound hdbound
      (by rw [hnL]) (by rw [hnH])
    have hcases : t%4=0 ∨ t%4=3 := by
      simpa only [leftPad,decide_eq_true_eq] using hp
    rcases hcases with h0 | h3
    · have hg : clock t=1 := by simp [clock,show t%2=0 by omega]
      have ha : advance t=1 := by simp [advance,h0]
      have hau : advance u=0 := by simp [advance,show u%4≠0 by dsimp [u];omega]
      have hpn : leftPad nt=false := by
        simp [leftPad,show nt%4=1 by dsimp [nt];omega]
      rw [hrawnew,holdraw]
      simp only [hg,Nat.one_ne_zero,Nat.zero_ne_one,↓reduceIte,hcase0 h0,ha,hau,gaugeRow,hpn,
        Bool.false_eq_true,↓reduceIte,complement,List.map_append,List.map_cons,List.map_nil,
        hsnext,nt,borderCell]
    · have hg : clock t=0 := by simp [clock,show t%2≠0 by omega]
      have ha : advance t=0 := by simp [advance,show t%4≠0 by omega]
      have hau : advance u=0 := by simp [advance,show u%4≠0 by dsimp [u];omega]
      have hpn : leftPad nt=true := by
        simp [leftPad,show nt%4=0 by dsimp [nt];omega]
      rw [hrawnew,holdraw]
      simp only [hg,↓reduceIte,hcase3 h3,ha,hau,Nat.zero_ne_one,gaugeRow,hpn,
        ↓reduceIte,complement,List.map_append,List.map_cons,List.map_nil,
        hsnext,nt,leftCell,List.cons_append]
  · have hpf : leftPad t=false := Bool.eq_false_iff.mpr hp
    simp only [hpf,Bool.false_eq_true,↓reduceIte] at hports
    rcases hports with ⟨hlp,hhp,hyp⟩
    change leftHighDigit t (cut t+19)=9-leftHighDigit u (cut u+19) at hyp
    have hnorm := suffix_normalization src (leftLow u (cut u)) (leftHigh u (cut u))
      (carryR r.val u) (leftLow t (cut t)) (leftHigh t (cut t)) (carryR R t)
      (scalarR R t) hP hlo hco hL hH hc hlp hhp hstable
    have hnL : norm (gaugeRow R t src) (leftLow t (cut t))=
        (digitComplement U++[digitR R t],carryR R t) := by
      simpa only [gaugeRow,hpf,Bool.false_eq_true,↓reduceIte,U,digitR] using hnorm.1
    have hnH : norm (gaugeRow R t src).reverse (carryR R t)=
        (digitR R t::digitComplement (norm src.reverse (carryR r.val u)).1,
          leftHigh t (cut t)) := by
      simpa only [gaugeRow,hpf,Bool.false_eq_true,↓reduceIte,digitR] using hnorm.2
    have hrawnew : rawR R (width+1) t (gaugeRow R t src)=
        complement (rawR r.val width u src)++[scalarR R nt] := by
      rw [rawR_window R (width+1) t _ (by omega) hslen,hnL,hnH]
      simp only [List.reverse_cons,digitComplement,←List.map_reverse]
      change window (clock t) _ (digitR R t) (digitComplement U++[digitR R t])
        (digitComplement H++[digitR R t])=_
      rw [hyp,hz,window_suffix _ _ _ U H hLen hUb hHb hy hzold,←holdwin]
      rw [hdouble,hz]
    apply edgeR_of_raw_eq R (width+1) t _ _ (by omega) hslen hdlen hsbound hdbound
      (by rw [hnL]) (by rw [hnH])
    have hcases : t%4=1 ∨ t%4=2 := by
      have hn : ¬(t%4=0 ∨ t%4=3) := by
        simpa only [leftPad,decide_eq_true_eq] using hp
      omega
    rcases hcases with h1 | h2
    · have ha : advance t=0 := by simp [advance,show t%4≠0 by omega]
      have hau : advance u=0 := by simp [advance,show u%4≠0 by dsimp [u];omega]
      have hpn : leftPad nt=false := by
        simp [leftPad,show nt%4=2 by dsimp [nt];omega]
      rw [hrawnew,holdraw]
      simp only [ha,hau,Nat.zero_ne_one,↓reduceIte,gaugeRow,hpn,Bool.false_eq_true,
        ↓reduceIte,complement,List.map_append,List.map_cons,List.map_nil,hsnext,nt]
    · have ha : advance t=0 := by simp [advance,show t%4≠0 by omega]
      have hau : advance u=1 := by simp [advance,show u%4=0 by dsimp [u];omega]
      have hpn : leftPad nt=true := by
        simp [leftPad,show nt%4=3 by dsimp [nt];omega]
      rw [hrawnew,holdraw]
      simp only [ha,hau,Nat.zero_ne_one,↓reduceIte,gaugeRow,hpn,↓reduceIte,
        complement,List.map_cons,List.cons_append]
      change (18-borderCell u)::(complement dst++[scalarR R nt])=
        leftCell nt::(complement dst++[scalarR R nt])
      rw [hcase2 h2]

theorem physical_transport (k : Fin 2) : EdgeTransport (shiftOf k) (deltaOf k) := by
  intro r width t src dst ht he
  exact edge_transport_from_facts (shiftOf k) (deltaOf k)
    (by unfold shiftOf;split <;> decide) r width t src dst ht
    (frame_checked k ⟨t,ht⟩) (scalar_checked k r ⟨t,ht⟩) he

theorem forward_physical : ForwardPhysicalObligation := physical_transport ⟨0,by decide⟩
theorem reverse_physical : ReversePhysicalObligation := physical_transport ⟨1,by decide⟩

#print axioms forward_physical
#print axioms reverse_physical
end W20ScalarGauge
