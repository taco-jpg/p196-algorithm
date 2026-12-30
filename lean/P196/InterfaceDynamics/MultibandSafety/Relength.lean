import P196.InterfaceDynamics.MultibandSafety.Palindrome

/-! Literal trimming edges remain valid at every pair of guarded length
vectors with the same signed increment. Every original finite block and
trim equation is retained. -/

namespace PaperMultiBandSafety

open Agent109 PaperMultiBand

def lengths : List Layer → Nat → Int
  | [],_ => 2
  | l::_,0 => (l.extra:Int)+2
  | _::ls,i+1 => lengths ls i

def withLength (l : Layer) (n : Int) : Layer := {l with extra:=(n-2).toNat}

def setLayers : List Layer → (Nat → Int) → List Layer
  | [],_ => []
  | l::ls,n => withLength l (n 0)::setLayers ls (fun i=>n (i+1))

def setLengths (S : Config) (n : Nat → Int) : Config :=
  ⟨withLength S.first (n 0),setLayers S.rest (fun i=>n (i+1)),S.center⟩

def dimension (S : Config) : Nat := S.rest.length+1
def configLengths (S : Config) : Nat → Int := lengths (S.first::S.rest)
def Guarded (S : Config) (n : Nat → Int) : Prop := ∀ i, i<dimension S → 2≤n i

theorem withLength_value (l : Layer) (n : Int) (hn : 2≤n) :
    ((withLength l n).extra:Int)+2=n := by
  have hh := Int.toNat_of_nonneg (show 0≤n-2 by omega)
  change (((n-2).toNat:Int)+2)=n
  omega

theorem setLayers_length (ls : List Layer) (n : Nat → Int) :
    (setLayers ls n).length=ls.length := by
  induction ls generalizing n with
  | nil => rfl
  | cons l ls ih => simp only [setLayers,List.length_cons,ih]

theorem setLayers_values (ls : List Layer) (n : Nat → Int)
    (hn : ∀ i, i<ls.length → 2≤n i) (i : Nat) (hi : i<ls.length) :
    lengths (setLayers ls n) i=n i := by
  induction ls generalizing n i with
  | nil => simp at hi
  | cons l ls ih =>
    cases i with
    | zero => exact withLength_value l (n 0) (hn 0 (by simp))
    | succ i =>
      exact ih (fun j=>n (j+1)) (fun j hj=>hn (j+1) (by simpa using Nat.succ_lt_succ hj))
        i (by simpa using hi)

theorem setLengths_values (S : Config) (n : Nat → Int) (hn : Guarded S n)
    (i : Nat) (hi : i<dimension S) : configLengths (setLengths S n) i=n i :=
  setLayers_values (S.first::S.rest) n hn i hi

theorem setLayers_valid (ls : List Layer) (n : Nat → Int) (hl : ValidLayers ls) :
    ValidLayers (setLayers ls n) := by
  induction ls generalizing n with
  | nil => exact hl
  | cons l ls ih =>
    have hh := valid_tail l ls hl
    intro a ha
    simp only [setLayers,List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hh.1
    · exact ih (fun i=>n (i+1)) hh.2 a ha

theorem setLengths_valid (S : Config) (n : Nat → Int) (hv : S.Valid) :
    (setLengths S n).Valid := by
  exact ⟨setLayers_valid (S.first::S.rest) n hv.1,hv.2⟩

theorem setLayers_short (ls : List Layer) (n : Nat → Int) :
    shorten (setLayers ls n)=shorten ls := by
  induction ls generalizing n with
  | nil => rfl
  | cons l ls ih =>
    change shortLayer (withLength l (n 0))::shorten (setLayers ls (fun i=>n (i+1)))=
      shortLayer l::shorten ls
    rw [ih]
    rfl

theorem setLengths_short (S : Config) (n : Nat → Int) :
    short (setLengths S n)=short S := by
  cases S with
  | mk l ls C =>
    change Config.mk (shortLayer (withLength l (n 0)))
      (shorten (setLayers ls (fun i=>n (i+1)))) C=Config.mk (shortLayer l) (shorten ls) C
    rw [setLayers_short]
    rfl

theorem setLayers_shorten (ls : List Layer) (n : Nat → Int) :
    setLayers (shorten ls) n=setLayers ls n := by
  induction ls generalizing n with
  | nil => rfl
  | cons l ls ih =>
    change withLength (shortLayer l) (n 0)::setLayers (shorten ls) (fun i=>n (i+1))=
      withLength l (n 0)::setLayers ls (fun i=>n (i+1))
    rw [ih]
    rfl

theorem setLengths_shape (S T : Config) (n : Nat → Int) (hs : short S=short T) :
    setLengths S n=setLengths T n := by
  have hh (X : Config) : setLengths (short X) n=setLengths X n := by
    cases X with
    | mk l ls C =>
      change Config.mk (withLength (shortLayer l) (n 0))
        (setLayers (shorten ls) (fun i=>n (i+1))) C=
        Config.mk (withLength l (n 0)) (setLayers ls (fun i=>n (i+1))) C
      rw [setLayers_shorten]
      rfl
  rw [← hh S,← hh T,hs]

theorem CoreTrim.relength {g a α : Nat} {C C' : Word} {ls ls' : List Layer}
    (h : CoreTrim g C C' a ls ls' α) (n n' : Nat → Int)
    (hn : ∀ i, i<ls.length → 2≤n i) (hn' : ∀ i, i<ls'.length → 2≤n' i)
    (hd : ∀ i, i<ls.length → n' i=n i+lengths ls' i-lengths ls i) :
    CoreTrim g C C' a (setLayers ls n) (setLayers ls' n') α := by
  induction h generalizing n n' with
  | center a κ ht => exact CoreTrim.center a κ ht
  | layer a α β κ l l' ls ls' ht hs he hc ih =>
    apply CoreTrim.layer a α β κ (withLength l (n 0)) (withLength l' (n' 0))
      (setLayers ls (fun i=>n (i+1))) (setLayers ls' (fun i=>n' (i+1))) ht hs
    · have h0 := hn 0 (by simp)
      have h0' := hn' 0 (by simp)
      have hd0 := hd 0 (by simp)
      have hv := withLength_value l (n 0) h0
      have hv' := withLength_value l' (n' 0) h0'
      dsimp only [lengths] at hd0
      omega
    · apply ih (fun i=>n (i+1)) (fun i=>n' (i+1))
      · intro i hi; exact hn (i+1) (by simpa using Nat.succ_lt_succ hi)
      · intro i hi; exact hn' (i+1) (by simpa using Nat.succ_lt_succ hi)
      · intro i hi; exact hd (i+1) (by simpa using Nat.succ_lt_succ hi)

theorem step_dimension (S T : Config) (h : S.Step T) : dimension T=dimension S := by
  obtain ⟨_,_,_,_,_,hc⟩ := h
  have hh := hc.layer_count
  simp only [dimension,hh]

theorem step_relength (S T : Config) (h : S.Step T) (n n' : Nat → Int)
    (hn : Guarded S n) (hn' : Guarded T n')
    (hd : ∀ i, i<dimension S → n' i=n i+configLengths T i-configLengths S i) :
    (setLengths S n).Step (setLengths T n') := by
  obtain ⟨j,κ,hB,hs,he,hc⟩ := h
  refine ⟨j,κ,hB,hs,?_,?_⟩
  · have h0 := hn 0 (by simp [dimension])
    have h0' := hn' 0 (by simp [dimension])
    have hd0 := hd 0 (by simp [dimension])
    have hv := withLength_value S.first (n 0) h0
    have hv' := withLength_value T.first (n' 0) h0'
    dsimp only [configLengths,lengths] at hd0
    change (withLength T.first (n' 0)).extra+2=
      (withLength S.first (n 0)).extra+Agent2Exterior.overflow S.first.symbol S.first.block+j+κ
    omega
  · apply CoreTrim.relength hc (fun i=>n (i+1)) (fun i=>n' (i+1))
    · intro i hi; exact hn (i+1) (by simpa [dimension] using Nat.succ_lt_succ hi)
    · intro i hi; exact hn' (i+1) (by simpa [dimension] using Nat.succ_lt_succ hi)
    · intro i hi; exact hd (i+1) (by simpa [dimension] using Nat.succ_lt_succ hi)

end PaperMultiBandSafety
