import StableStockSingleton
import LiteralLimitAnchor
import CofinalCounterModes
namespace Native610.StableStockResize
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.CofinalCounterModes
open Fusion196.PrefixHorizon Fusion196.PhysicalLanguage Fusion196.OrbitCuts Fusion196.ActualTailTrack
open Fusion196.LiteralDeterministicLimit Fusion196.LiteralLimitAnchor Fusion196.UnaryExponentPeriod
open Fusion196.CompactLinearSafe Fusion196.LiteralGrowthReject Fusion196.LiteralGrowthCheck Fusion196.LiteralFixedDepthCheck
open Native610.TargetLocalization Native610.StableAlphabetLocalization Native610.StableDomainBound
open Native610.RunLengthAncestry Native610.RunLengthWindow Native610.RunLengthDrift
open Native610.RunLengthSignedWindow Native610.RunLengthSignedEquivariance Native610.RunLengthStrip
open Native610.RunLengthSignedRelocation Native610.RunLengthMultiplicity Native610.RunLengthMarkRelocation
open Native610.SixUniformAlternative Native610.SixAlternative Native610.NonExtremeSupply
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- Zero signed offsets reproduce the original ACTUAL entire word,
not a separately shortened code. -/
theorem zero_signed_actual {K : Nat} (t : Nat) (f : Fin K→Nat) :
    runSignedWord t f (fun _=>0)=(orbit t).word := by
  classical
  unfold runSignedWord runEditWord weightedWord
  have hw (j : Nat) : editWeights (fun i=>f i+1) (fun _=>((- (0:Int)).toNat))
      (fun _=>(0:Int).toNat) j=1 := by
    have h : ¬∃ i:Fin K,f i+1≤j ∧ j<f i+1+0 := by omega
    simp only [Int.neg_zero,Int.toNat_zero,editWeights,h,if_false]
    unfold marksOf
    split <;> simp
  rw [weighted_one _ _ _ _ (fun j _ _=>hw j)]
  simp [Row.word,foldPrefix,half]

theorem anchor_from_one_actual {N : Nat} (M : DFA N) (hc : Closed M)
    (C : LimitCap) (hp : Physical (C.word 1)) (hs : StableSix C)
    (m : Nat) (hm : N≤m) (ha : M.accepts (C.word m)) :
    AnchorAccept M C (offsetResidue N m) := by
  intro d k hk hr
  have hN : 0<N := by have hh := M.start.isLt; omega
  have hsource : M.accepts (C.word (k+2*d)) :=
    (band_accept_same_residue M C.left C.symbol C.right m (k+2*d) hm (by omega) hr.symm).mp ha
  have hphys := (band_legal_one C.left C.symbol C.right (k+2*d) (by omega) hp).1
  have hword := Fusion196.LiteralFixedDepthCheck.wordAt_accepted M hc (C.word (k+2*d))
    (ready_of_physical _ hphys) hsource d
  rwa [capAt_exact_lift C hp hs d k] at hword

/-- A finite accepted catalogue of SAME initial caps is filtered
by anchored acceptance. Its stocks and anchor are therefore for
one and the SAME cap, not two unrelated choices. -/
theorem singleton_accepted_virtual_stock {N : Nat} (M : DFA N) (hc : Closed M)
    (ha : M.accepts ⟨[7],some 18⟩) (B T B0 L0 : Nat)
    (ht : ∀ t,B≤t→(targetSites t).length≤T)
    (hd : ∀ t,B≤t→(defectSites t).length≤T)
    (hOne : ∀ t,B0≤t→¬∃ f : Fin 2→Nat, FamilyAt t L0 f) :
    ∃ C,Physical (C.word 1)∧StableSix C∧
      (∀ d k,2≤k→StockBound T (24*(13*T+1)+25) (24*(13*T+1)+25) ((capAt C d).word k))∧
      ∃ r<commonPeriod N,AnchorAccept M C r ∧
        ∀ H,∃ t m,H≤t ∧ N≤m ∧ 2*H+2≤m ∧ (orbit t).word=C.word m ∧ offsetResidue N m=r := by
  classical
  have hSix : LongSix := by
    rcases actual_target_or_defect_or_six with hT|hD|hS
    · obtain ⟨t,hB,hn⟩ := hT B T
      exact False.elim ((Nat.not_lt_of_ge (ht t hB)) hn)
    · obtain ⟨t,hB,hn⟩ := hD B T
      exact False.elim ((Nat.not_lt_of_ge (hd t hB)) hn)
    · exact cofinal_uniform_six_of_bounded B T ht hd (fun B M=>actual_many_six_pairs_cofinal hS B M)
  let S := 24*(13*T+1)+25
  let U := (S+1)*L0
  let cs := (catalogue U).flatMap (fun C=>(List.range (commonPeriod N)).map (fun r=>(C,r)))
  let P : (LimitCap×Nat)→Nat→Prop := fun q H=>
    (∀ d,d≤H→DepthBound q.1 T S S d) ∧
    ∃ t m,H≤t ∧ N≤m ∧ 2*H+2≤m ∧ (orbit t).word=q.1.word m ∧ offsetResidue N m=q.2
  have hsync : ∀ D,∃ q∈cs,P q D := by
    intro D
    have ht' : ∀ t,max B D≤t→(targetSites t).length≤T := fun t h=>ht t (by omega)
    have hd' : ∀ t,max B D≤t→(defectSites t).length≤T := fun t h=>hd t (by omega)
    have hwin := singleton_floor_windows (max B D) T B0 L0 ht' hd' hOne hSix
    obtain ⟨t,L,f,ds,j,hB',hL,hf,hm,hshort,hcore,hx,_,hstep⟩ := hwin (D+N+1)
    have hB : B+6≤t := by omega
    have htD : D≤t := by omega
    have hbase : ∀ d,d≤D+N+1→∀ i,3≤ds d i := by
      intro d hd i
      have hh := maximal_length_ge (t+d) (f d i) (ds d i) L (hm d hd i) ((hf d hd).2 i)
      dsimp [S] at *
      omega
    have hGuard : ∀ d,d≤D+N+1→∀ i,3≤(ds d i:Int)+(0:Int) := by
      intro d hd i
      have hh := hbase d hd i
      omega
    have hAdj := bounded_targets_defects_force_adjacent_bound B T ht hd t hB
    obtain ⟨p,s,he,hcap⟩ := compact_initial_cap_bound t L S L0 0 (f 0) (ds 0) (fun _=>0) j
        (by simpa using hf 0 (by omega)) (by simpa using hm 0 (by omega))
        (fun i=>by simpa using hbase 0 (by omega) i) rfl
        (fun i hi=>False.elim (hi (Subsingleton.elim _ _))) hAdj hshort
    let C : LimitCap := ⟨p,(orbit t).col (f 0 j),s⟩
    have hraw : (orbit t).word=C.word (ds 0 j) := by
      change runSignedWord t (f 0) (fun i=>-(0:Int))=C.word (ds 0 j) at he
      simp only [Int.neg_zero,zero_signed_actual] at he
      exact he
    have hsrc : Physical ((orbit t).word) := by
      change Physical (foldPrefix (orbit t).size (orbit t).col)
      exact physical_of_fold (orbit t).ok
    have hphys : Physical (C.word 1) := by
      apply physical_one_of_positive_band _ _ _ (ds 0 j) (by omega)
      rw [hraw] at hsrc
      exact hsrc
    have hstable : StableSix C := hx
    have hU : C.left.length+C.right.pairs.length≤U := by simpa [U,C] using hcap
    have hmem := bounded_cap_mem U C hU hphys hstable
    let r := offsetResidue N (ds 0 j)
    have hmem' : (C,r)∈cs :=
      List.mem_flatMap.mpr ⟨C,hmem,List.mem_map.mpr ⟨r,List.mem_range.mpr (offset_residue_bound N _),rfl⟩⟩
    let k:=ds 0 j-2*D
    have hk : 2≤k := by dsimp [k]; omega
    have hstart : runSignedWord (t+0) (f 0) (fun _=>0)=C.word (k+2*D) := by
      rw [Nat.add_zero,zero_signed_actual,show k+2*D=ds 0 j by dsimp [k]; omega]
      exact hraw
    have hsteps := hstep (fun _=>0) hGuard
    have hs := synchronized_signed_actual C B T t L D k f ds (fun _=>0) ht hd hB hL hk
      (fun d hd=>hf d (by omega)) (fun d hd=>hm d (by omega))
      (fun d hd=>hGuard d (by omega)) (fun d hd=>hsteps d (by omega)) hstart
    refine ⟨(C,r),hmem',?_,t,ds 0 j,htD,by omega,by omega,hraw,rfl⟩
    intro d hd j hj
    exact synchronized_depth C hphys hstable D T S S hs d hd j hj
  have hmono (q : LimitCap×Nat) (A D : Nat) (hAD : A≤D) (h : P q D) : P q A := by
    obtain ⟨hh,t,m,ht,hm,hw,he,hr⟩ := h
    exact ⟨fun d hd=>hh d (by omega),t,m,by omega,hm,by omega,he,hr⟩
  obtain ⟨⟨C,r⟩,hC,hco⟩ := finite_cofinal cs P hmono hsync
  obtain ⟨C',hC',hr'⟩ := List.mem_flatMap.mp hC
  obtain ⟨r',hr',he⟩ := List.mem_map.mp hr'
  have hCr : C'=C := congrArg Prod.fst he
  have hrr : r'=r := congrArg Prod.snd he
  have hp := catalogue_legal U C (hCr ▸ hC')
  have hr : r<commonPeriod N := hrr ▸ List.mem_range.mp hr'
  obtain ⟨_,t,m,_,hm,_,hraw,hres⟩ := hco 0
  have hacc : M.accepts (C.word m) := by rw [←hraw]; exact orbit_accepted M hc ha t
  have hanchor := anchor_from_one_actual M hc C hp.1 hp.2 m hm hacc
  rw [hres] at hanchor
  exact ⟨C,hp.1,hp.2,fun d=> (hco d).1 d (by omega),r,hr,hanchor,fun H=>(hco H).2⟩

#print axioms zero_signed_actual
#print axioms anchor_from_one_actual
#print axioms singleton_accepted_virtual_stock
end Native610.StableStockResize
