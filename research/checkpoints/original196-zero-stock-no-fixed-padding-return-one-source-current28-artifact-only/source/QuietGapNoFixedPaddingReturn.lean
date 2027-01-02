import Lean.Elab.Command
import P196.OriginalCountObserver.QuietGapCompleteCaps

/-!
Central-zero persistence in the unchanged original folded-word update.
This proves a finite-time obstruction to returning from any of the complete
forty-five nine-stock caps to another such cap before the zero stock is
consumed. It is not an inverse-history cutoff or a literal196 safety theorem.
Authoring-time status: no compiler, official checker or imported driver has run.
Later exact verification records determine the qualification of these bytes.
-/
namespace P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn

open Lean Elab
open Lean.Elab.Command (modifyScope)
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.QuietGapCompleteCaps
open P196.OriginalCountObserver.FirstHit89QuietGapFamily
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

elab "use_zero_stock_inverse " ids:ident* : command => do
  for id in ids do
    let nm := Lean.mkPrivateNameCore
      `P196.OriginalCountObserver.QuietGapInverseStock
      (`P196.OriginalCountObserver.QuietGapInverseStock ++ id.getId)
    let _ ← Lean.getConstInfo nm
    modifyScope fun scope =>
      { scope with openDecls := OpenDecl.explicit id.getId nm :: scope.openDecls }

use_zero_stock_inverse ready_pair_path path_end_shape port_bounds

/-- A genuine central zero stock, including its true input center. -/
def ZeroStock (w : Word) (k : Nat) : Prop :=
  (∃ front : List Nat, w.pairs = front ++ List.replicate k 0) ∧
    (w.center = none ∨ w.center = some 0)

/-- Iteration of the original folded-word update, with no alternate dynamics. -/
def forward : Nat → Word → Word
  | 0, w => w
  | n+1, w => forward n (stepWord w)

private theorem path_split_input {s t : State} {ys : List Nat}
    (front back : List Nat) (hp : PairPath s (front ++ back) ys t) :
    ∃ outFront outBack u, ys = outFront ++ outBack ∧
      PairPath s front outFront u ∧ PairPath u back outBack t := by
  induction front generalizing s ys with
  | nil => exact ⟨[],ys,s,rfl,PairPath.nil s,hp⟩
  | cons q front ih =>
    rw [List.cons_append] at hp
    cases hp with
    | @cons s u t q xs ys he hrest =>
      obtain ⟨a,b,v,heq,ha,hb⟩ := ih hrest
      refine ⟨emit s q u.high :: a,b,v,?_,PairPath.cons he ha,hb⟩
      simp only [heq,List.cons_append]

private theorem zero_low {s t : State}
    (he : Transition s 0 t) (hl : s.low ≤ 1) : t.low = 0 := by
  have h := congrArg State.low he.2.2.2.2
  change t.low = (0 + s.low) / 10 at h
  omega

private theorem zero_clean {s t : State}
    (he : Transition s 0 t) (hh : t.high = 0) :
    t.overflow = 0 ∨ t.delay = 0 := by
  by_cases hg : s.overflow = 0
  · left
    have h := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at h
    exact h.trans hg
  · right
    have h := congrArg State.delay he.2.2.2.2
    change t.delay =
      (if s.overflow = 0 then -1 else Int.ofNat ((0 + t.high) % 10)) at h
    simpa [hg,hh] using h

private theorem zero_input_high (n : Nat) {s t : State}
    {ys : List Nat} {c : Option Nat}
    (hp : PairPath s (List.replicate n 0) ys t)
    (hl : s.low = 0) (ht : Terminal t c)
    (hc : c = none ∨ c = some 0) : s.high = 0 := by
  cases n with
  | zero =>
    simp only [List.replicate_zero] at hp
    cases hp
    rcases hc with rfl | rfl
    · have h : s.low = s.high := ht.2
      exact h.symm.trans hl
    · have h : (0 + s.low) / 10 = s.high := ht.2.2.2
      simpa [hl] using h.symm
  | succ n =>
    simp only [List.replicate_succ] at hp
    cases hp with
    | @cons s u t q xs ys he hrest =>
      have hh := he.2.2.1
      have h := he.2.2.2.1
      change (0 + u.high) / 10 = s.high at h
      omega

private theorem clean_zero_path (n : Nat) {s t : State}
    {ys : List Nat} {c : Option Nat}
    (hp : PairPath s (List.replicate n 0) ys t)
    (hl : s.low = 0) (hd : s.overflow = 0 ∨ s.delay = 0)
    (ht : Terminal t c) (hc : c = none ∨ c = some 0) :
    ys = List.replicate n 0 ∧ t.low = 0 ∧
      (t.overflow = 0 ∨ t.delay = 0) := by
  induction n generalizing s ys with
  | zero =>
    simp only [List.replicate_zero] at hp
    cases hp
    exact ⟨rfl,hl,hd⟩
  | succ n ih =>
    simp only [List.replicate_succ] at hp
    cases hp with
    | @cons s u t q xs ys he hrest =>
      have hul : u.low = 0 := zero_low he (by omega)
      have huh : u.high = 0 := zero_input_high n hrest hul ht hc
      have hud : u.overflow = 0 ∨ u.delay = 0 := zero_clean he huh
      have hout : emit s 0 u.high = 0 := by
        rcases hd with hg | hd
        · simp [emit,hg,hl,huh]
        · simp [emit,hl,huh,hd]
      obtain ⟨hy,htl,htd⟩ := ih hrest hul hud ht hc
      refine ⟨?_,htl,htd⟩
      simpa only [List.replicate_succ,hout,hy]

private theorem clean_finish {t : State} {c : Option Nat}
    (hl : t.low = 0) (hd : t.overflow = 0 ∨ t.delay = 0)
    (hc : c = none ∨ c = some 0) :
    ((terminalExtra t c).toList = [] ∨ (terminalExtra t c).toList = [0]) ∧
      (terminalCenter t c = none ∨ terminalCenter t c = some 0) := by
  by_cases hg : t.overflow = 0
  · rcases hc with rfl | rfl <;>
      simp [terminalExtra,terminalCenter,hg,hl]
  · have hdelay : t.delay = 0 := hd.resolve_left hg
    rcases hc with rfl | rfl <;>
      simp [terminalExtra,terminalCenter,hg,hl,hdelay]

private theorem zero_snoc (n : Nat) :
    List.replicate n 0 ++ [0] = 0 :: List.replicate n 0 := by
  rw [← List.replicate_succ',List.replicate_succ]

/-- Every original step loses at most one central zero pair.
Both original overflow choices and both true centers remain present. -/
theorem zero_stock_step (w : Word) (n : Nat)
    (hr : Ready w) (hz : ZeroStock w (n+1)) :
    ZeroStock (stepWord w) n := by
  obtain ⟨⟨front,hpairs⟩,hc⟩ := hz
  obtain ⟨b,ys,t,hb,hpath,ht,hstep⟩ := ready_pair_path w hr
  rw [hpairs] at hpath
  obtain ⟨a,back,s,hys,hfront,htail⟩ :=
    path_split_input front (List.replicate (n+1) 0) hpath
  have hsl : s.low ≤ 1 := by
    by_cases hf : front = []
    · subst front
      cases hfront
      change 0 ≤ 1
      decide
    · exact (port_bounds
        (path_end_shape hfront hb (by change 0 ≤ 1; decide) hf)).2
  simp only [List.replicate_succ] at htail
  cases htail with
  | @cons s u t q xs zs he hrest =>
    have hul : u.low = 0 := zero_low he hsl
    have huh : u.high = 0 := zero_input_high n hrest hul ht hc
    have hud : u.overflow = 0 ∨ u.delay = 0 := zero_clean he huh
    obtain ⟨hrestOut,htl,htd⟩ := clean_zero_path n hrest hul hud ht hc
    obtain ⟨hextra,hcenter⟩ := clean_finish htl htd hc
    have hp : (stepWord w).pairs =
        (a ++ (emit s 0 u.high :: List.replicate n 0)) ++
          (terminalExtra t w.center).toList := by
      have h := congrArg Word.pairs hstep
      change (stepWord w).pairs = ys ++
        (terminalExtra t w.center).toList at h
      simpa only [hys,hrestOut] using h
    have hcc : (stepWord w).center =
        terminalCenter t w.center := congrArg Word.center hstep
    refine ⟨?_,?_⟩
    · rcases hextra with he0 | he0
      · refine ⟨a ++ [emit s 0 u.high],?_⟩
        rw [hp,he0]
        simp only [List.append_nil,List.append_assoc,List.singleton_append]
      · refine ⟨a ++ [emit s 0 u.high,0],?_⟩
        rw [hp,he0]
        simp only [List.append_assoc,List.cons_append,List.nil_append,zero_snoc]
    · rcases hcenter with hn | hn
      · exact Or.inl (hcc.trans hn)
      · exact Or.inr (hcc.trans hn)

private theorem zero_stock_forward (n k : Nat) (w : Word)
    (hr : Ready w) (hz : ZeroStock w (n+k)) :
    ZeroStock (forward n w) k := by
  induction n generalizing w with
  | zero => simpa only [forward,Nat.zero_add] using hz
  | succ n ih =>
    have hz' : ZeroStock w ((n+k)+1) := by
      have he : n.succ + k = (n+k)+1 := by omega
      simpa only [he] using hz
    have hs := zero_stock_step w (n+k) hr hz'
    have hready : Ready (stepWord w) :=
      P196.OriginalArithmeticGuard.ready_foldPrefix
        (NormalizationBridge.admissible_next _ _ (ready_admissible hr))
    exact ih (stepWord w) hready hs

private theorem zero_stock_last (w : Word) (n : Nat)
    (hz : ZeroStock w (n+1)) : w.pairs.getLast? = some 0 := by
  obtain ⟨⟨front,hp⟩,_⟩ := hz
  rw [hp,List.replicate_succ',← List.append_assoc,List.getLast?_concat]

private theorem cap_last_checked :
    ∀ cap ∈ overflowNineCaps, cap.getLast? = some 9 := by
  decide

private theorem nine_word_last (cap : List Nat) (j : Nat)
    (hc : cap ∈ overflowNineCaps) :
    (cap ++ List.replicate j 9).getLast? = some 9 := by
  cases j with
  | zero => simpa only [List.replicate_zero,List.append_nil] using cap_last_checked cap hc
  | succ j =>
    rw [List.replicate_succ',← List.append_assoc,List.getLast?_concat]

private theorem family_zero_stock (k : Nat) : ZeroStock (family k) k := by
  exact ⟨⟨[8,8,1,3,2,0,0,0,2,3,1,8,8],rfl⟩,Or.inr rfl⟩

/-- A positive nine-stock cap cannot return to any of the forty-five cap
languages in a fixed number of original steps before its zero stock is
consumed. In particular, no constant-time padding-translation cycle can hold
for all sufficiently large padding. No all-depth ancestry exclusion follows. -/
theorem nine_caps_no_return_before_contact
    (d k j : Nat) (hk : d < k)
    (cap target : List Nat)
    (hc : cap ∈ overflowNineCaps) (htarget : target ∈ overflowNineCaps) :
    forward (d+1) ⟨cap ++ List.replicate k 9,none⟩ ≠
      ⟨target ++ List.replicate j 9,none⟩ := by
  cases k with
  | zero => omega
  | succ k =>
    have hmember :
        (⟨cap ++ List.replicate (k+1) 9,none⟩ : Word) ∈ parents (k+1) := by
      unfold parents
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨cap,hc,rfl⟩))))
    have hfirst := (family_parents_exact k
      ⟨cap ++ List.replicate (k+1) 9,none⟩).mpr hmember
    let r := k - d
    have hcount : d + (r+1) = k+1 := by dsimp [r]; omega
    have hzero : ZeroStock (family (k+1)) (d+(r+1)) := by
      rw [hcount]
      exact family_zero_stock (k+1)
    have hready : Ready (family (k+1)) :=
      (history_ready 10 _ (family_history_ten (k+1))).1
    have hz := zero_stock_forward d (r+1) (family (k+1)) hready hzero
    have hlast0 := zero_stock_last (forward d (family (k+1))) r hz
    have hlast9 := nine_word_last target j htarget
    intro he
    change forward d (stepWord ⟨cap ++ List.replicate (k+1) 9,none⟩) =
      ⟨target ++ List.replicate j 9,none⟩ at he
    rw [hfirst.2] at he
    have h := congrArg (fun w : Word => w.pairs.getLast?) he
    change (forward d (family (k+1))).pairs.getLast? =
      (target ++ List.replicate j 9).getLast? at h
    have hfalse : (some 0 : Option Nat) = some 9 :=
      hlast0.symm.trans (h.trans hlast9)
    cases hfalse

#print axioms zero_stock_step
#print axioms nine_caps_no_return_before_contact

end P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn
