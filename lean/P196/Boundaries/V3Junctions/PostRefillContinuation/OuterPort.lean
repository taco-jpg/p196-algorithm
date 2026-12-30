import P196.Boundaries.V3Junctions.PostRefillContinuation.LeftPacket
import P196.Boundaries.V3Junctions.SourceConnection.LeftPort

/-! The actual odd LEFT port after the reached canonical packet.
The source contract uses the existing complete U tile before an arbitrary
bounded remainder.  No repeated reserve or invariant prefix is asserted. -/
namespace V3PostRefillContinuation.OuterPort
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.BufferedPair
open V3PostRefillContinuation.LeftPacket
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def evenFront (t : Nat) (K : List Nat) (e : Nat) : List Nat :=
  List.zipWith (·+·) (norm 10 K (mwcU 10 (B t) (U t))).1
    ((norm 10 (U t).reverse (norm 10 K.reverse e).2).1.headD 0 ::
      (norm 10 K.reverse e).1.reverse)

def oddFront (t : Nat) (K : List Nat) (e : Nat) : List Nat :=
  List.zipWith (·+·) (norm 10 K (mwcU 10 (B t) (U t))).1
    (norm 10 K.reverse e).1.reverse

private theorem old_band_fronts : ∀ t : Fin 8, ∀ i : Fin 7, ∀ e : Fin 2,
    let k := 20-2*i.val
    (if t.val%2=0 then evenFront t.val ((U t.val).take k) e.val
      else oddFront t.val ((U t.val).take k) e.val).take (k-2)=
      (U (t.val+1)).take (k-2) := by
  decide +kernel

theorem even_front_eq (t w : Nat) (K A : List Nat) :
    (Recharge.leftPrefix t (K++A) w).take K.length=
      evenFront t K (norm 10 A.reverse (w/10)).2 := by
  unfold Recharge.leftPrefix evenFront
  simp only [List.reverse_append,norm_append,List.reverse_append,List.append_assoc]
  rw [List.take_zipWith]
  have hlow : (((norm 10 K (mwcU 10 (B t) (U t))).1 ++
      (norm 10 A (norm 10 K (mwcU 10 (B t) (U t))).2).1) ++
      [(w+(norm 10 A (norm 10 K (mwcU 10 (B t) (U t))).2).2)%10]).take K.length=
      (norm 10 K (mwcU 10 (B t) (U t))).1 := by
    simp only [List.append_assoc]
    have hlen := norm_length 10 K (mwcU 10 (B t) (U t))
    rw [←hlen,List.take_left]
  simp only [List.append_assoc] at hlow
  rw [hlow]
  let H := (norm 10 (U t).reverse
    (norm 10 K.reverse (norm 10 A.reverse (w/10)).2).2).1.headD 0 ::
      (norm 10 K.reverse (norm 10 A.reverse (w/10)).2).1.reverse
  change List.zipWith (·+·) (norm 10 K (mwcU 10 (B t) (U t))).1
      ((H++(norm 10 A.reverse (w/10)).1.reverse).take K.length)=
    List.zipWith (·+·) (norm 10 K (mwcU 10 (B t) (U t))).1 H
  have hlen : K.length≤H.length := by simp [H,norm_length]
  rw [List.take_append_of_le_length hlen]
  have hz := List.take_zipWith (f := fun x y : Nat => x+y)
    (l := (norm 10 K (mwcU 10 (B t) (U t))).1) (l' := H) (i := K.length)
  have hzlen : (List.zipWith (·+·) (norm 10 K (mwcU 10 (B t) (U t))).1 H).length≤K.length := by
    simp only [List.length_zipWith,norm_length]
    exact Nat.min_le_left _ _
  have htake : (norm 10 K (mwcU 10 (B t) (U t))).1.take K.length=
      (norm 10 K (mwcU 10 (B t) (U t))).1 := by
    apply List.take_of_length_le
    simp [norm_length]
  simpa only [List.take_of_length_le hzlen,htake] using hz.symm

theorem odd_front_eq (t d : Nat) (K A : List Nat) :
    (leftOdd t (K++A) d).take K.length=
      oddFront t K (norm 10 A.reverse d).2 := by
  unfold leftOdd oddFront
  simp only [List.reverse_append,norm_append,List.reverse_append]
  rw [List.zipWith_append (by simp [norm_length])]
  have hlen : (List.zipWith (·+·) (norm 10 K (mwcU 10 (B t) (U t))).1
      (norm 10 K.reverse (norm 10 A.reverse d).2).1.reverse).length=K.length := by
    simp [norm_length]
  rw [←hlen,List.take_left]

private theorem old_band_front (t i e : Nat) (hi : i<7) (he : e≤1) :
    let k := 20-2*i
    (if t%2=0 then evenFront t ((U t).take k) e
      else oddFront t ((U t).take k) e).take (k-2)=
      (U (t+1)).take (k-2) := by
  have hp0 : phase t=phase (t%8) := by apply Fin.ext; simp [phase]
  have hp1 : phase (t+1)=phase (t%8+1) := by apply Fin.ext; dsimp [phase]; omega
  have hb : B t=B (t%8) := congrArg P8UniversalPump.cap hp0
  have hu : U t=U (t%8) := congrArg P8UniversalPump.tile hp0
  have hun : U (t+1)=U (t%8+1) := congrArg P8UniversalPump.tile hp1
  have hm : (t%8)%2=t%2 := by omega
  have h := old_band_fronts ⟨t%8,Nat.mod_lt _ (by decide)⟩ ⟨i,hi⟩
    ⟨e,Nat.lt_succ_of_le he⟩
  simpa only [evenFront,oddFront,hb,hu,hun,hm] using h

private theorem buffer_head_le (t : Nat) : (buffer t).headD 0≤18 := by
  have hb : ∀ v ∈ buffer t, v≤18 := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    omega
  cases h : buffer t with
  | nil => simp [h]
  | cons x L => exact hb x (by simp [h])

private theorem odd_bound (t d : Nat) (P : List Nat) : ∀ v ∈ leftOdd t P d, v≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P _ v hv
    omega
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P.reverse d v (List.mem_reverse.mp hv)
    omega

private theorem buffer_bound (t : Nat) : ∀ v ∈ buffer t, v≤18 := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  omega

theorem middle_band_prefix (t i : Nat) (P : List Nat)
    (ht : t%2=0) (hi : i<7) (hP : ∀ v ∈ P, v≤18)
    (hfront : ((U t).take (20-2*i)).IsPrefix P) :
    ((U (t+1)).take (20-2*(i+1))).IsPrefix (middle t P) := by
  rcases hfront with ⟨A,rfl⟩
  let K := (U t).take (20-2*i)
  have hA : ∀ v ∈ A.reverse, v≤18 := by
    intro v hv
    exact hP v (List.mem_append_right _ (List.mem_reverse.mp hv))
  have hd : (buffer t).headD 0/10≤1 := by have h := buffer_head_le t; omega
  have he := norm_carry_le_one 10 (by decide) A.reverse _ hA hd
  have hlen : K.length=20-2*i := by
    simp only [K,List.length_take,(background_sizes t).1]
    omega
  have h := even_front_eq t ((buffer t).headD 0) K A
  have hs := old_band_front t i (norm 10 A.reverse ((buffer t).headD 0/10)).2 hi he
  simp only [ht,if_pos] at hs
  have htake := congrArg (fun L : List Nat => L.take (20-2*i-2)) h
  simp only [hlen,List.take_take,Nat.min_eq_left (by omega : 20-2*i-2≤20-2*i)] at htake
  have hf : (middle t (K++A)).take (20-2*i-2)=(U (t+1)).take (20-2*i-2) :=
    htake.trans hs
  have hp : ((U (t+1)).take (20-2*i-2)).IsPrefix (middle t (K++A)) := by
    rw [←hf]
    exact List.take_prefix _ _
  have hn : 20-2*i-2=20-2*(i+1) := by omega
  simpa only [hn,K] using hp

theorem odd_band_prefix (t i d : Nat) (P : List Nat)
    (ht : t%2=1) (hi : i<7) (hd : d≤1) (hP : ∀ v ∈ P, v≤18)
    (hfront : ((U t).take (20-2*i)).IsPrefix P) :
    ((U (t+1)).take (20-2*(i+1))).IsPrefix (leftOdd t P d) := by
  rcases hfront with ⟨A,rfl⟩
  let K := (U t).take (20-2*i)
  have hA : ∀ v ∈ A.reverse, v≤18 := by
    intro v hv
    exact hP v (List.mem_append_right _ (List.mem_reverse.mp hv))
  have he := norm_carry_le_one 10 (by decide) A.reverse d hA hd
  have hlen : K.length=20-2*i := by
    simp only [K,List.length_take,(background_sizes t).1]
    omega
  have h := odd_front_eq t d K A
  have hs := old_band_front t i (norm 10 A.reverse d).2 hi he
  have ho : ¬t%2=0 := by omega
  simp only [ho,if_neg] at hs
  have htake := congrArg (fun L : List Nat => L.take (20-2*i-2)) h
  simp only [hlen,List.take_take,Nat.min_eq_left (by omega : 20-2*i-2≤20-2*i)] at htake
  have hf : (leftOdd t (K++A) d).take (20-2*i-2)=(U (t+1)).take (20-2*i-2) :=
    htake.trans hs
  have hp : ((U (t+1)).take (20-2*i-2)).IsPrefix (leftOdd t (K++A) d) := by
    rw [←hf]
    exact List.take_prefix _ _
  have hn : 20-2*i-2=20-2*(i+1) := by omega
  simpa only [hn,K] using hp

private theorem append_bound (P Q : List Nat)
    (hP : ∀ v ∈ P, v≤18) (hQ : ∀ v ∈ Q, v≤18) :
    ∀ v ∈ P++Q, v≤18 := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hP v hv
  · exact hQ v hv

private theorem middle_bound (t : Nat) (P : List Nat) :
    ∀ v ∈ middle t P, v≤18 := Recharge.leftPrefix_bounded _ _ _

/-- An existing full U tile protects eight literal source-prefix
coefficients through this particular six-operation reached packet.  The
remaining word is arbitrary and bounded; each inward carry is its actual
normalization exit. This is a finite source contract, not a repeated reserve. -/
theorem reached_band_prefix (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) (hU : (U t).IsPrefix P) :
    ((U (t+6)).take 8).IsPrefix (nextPrefix t P) := by
  let X0 := P++[14,14]
  have hb0 : ∀ v ∈ X0, v≤18 := append_bound _ _ hP (by simp)
  have hp0 : ((U t).take (20-2*0)).IsPrefix X0 := by
    have htake : (U t).take 20=U t := by
      apply List.take_of_length_le
      rw [(background_sizes t).1]
      omega
    simpa only [Nat.mul_zero,Nat.sub_zero,htake,X0] using
      hU.trans (List.prefix_append P [14,14])
  have hp1 := middle_band_prefix t 0 X0 (by omega) (by decide) hb0 hp0
  have hp1a : ((U (t+1)).take 18).IsPrefix (middle t X0++buffer (t+1)) := by
    simpa only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] using
      hp1.trans (List.prefix_append (middle t X0) (buffer (t+1)))
  have hb1 := append_bound _ _ (middle_bound t X0) (buffer_bound (t+1))
  have hp2 := odd_band_prefix (t+1) 1 1 (middle t X0++buffer (t+1))
    (by omega) (by decide) (by decide) hb1 hp1a
  have hp2' : ((U (t+2)).take 16).IsPrefix (returnedPrefix t X0) := by
    simpa only [returnedPrefix,Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub]
      using hp2
  have hb2 : ∀ v ∈ returnedPrefix t X0, v≤18 := odd_bound _ _ _
  have hp3 := middle_band_prefix (t+2) 2 (returnedPrefix t X0)
    (by omega) (by decide) hb2 hp2'
  have hp3' : ((U (t+3)).take 14).IsPrefix (middle (t+2) (returnedPrefix t X0)) := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] using hp3
  have hp4 := odd_band_prefix (t+3) 3 1 (middle (t+2) (returnedPrefix t X0))
    (by omega) (by decide) (by decide) (middle_bound _ _) hp3'
  have hp4' : ((U (t+4)).take 12).IsPrefix (advance (t+2) (returnedPrefix t X0)) := by
    simpa only [advance,Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] using hp4
  have hb4 : ∀ v ∈ advance (t+2) (returnedPrefix t X0), v≤18 := odd_bound _ _ _
  have hp5 := middle_band_prefix (t+4) 4 (advance (t+2) (returnedPrefix t X0))
    (by omega) (by decide) hb4 hp4'
  have hp5' : ((U (t+5)).take 10).IsPrefix
      (middle (t+4) (advance (t+2) (returnedPrefix t X0))) := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] using hp5
  have hp6 := odd_band_prefix (t+5) 5 1
    (middle (t+4) (advance (t+2) (returnedPrefix t X0)))
    (by omega) (by decide) (by decide) (middle_bound _ _) hp5'
  simpa only [nextPrefix,advance,X0,Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub]
    using hp6

/-- The actual complete-prefix high exit at the next odd phase. The old
band-head reset theorem is applied only after the complete reached-prefix
factorization has supplied its literal source head. -/
theorem reached_reverse_exit (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) (hU : (U t).IsPrefix P) :
    (norm 10 (middle (t+6) (nextPrefix t P)).reverse 1).2=
      P8UniversalPump.highCarry (phase (t+7)) := by
  have hp := reached_band_prefix t P ht hP hU
  have hh : [(U (t+6)).headD 0].IsPrefix ((U (t+6)).take 8) := by
    cases hu : U (t+6) with
    | nil =>
      have hs := (background_sizes (t+6)).1
      simp only [hu,List.length_nil] at hs
      contradiction
    | cons x A => simp [List.IsPrefix]
  obtain ⟨A,hA⟩ := hh.trans hp
  have hb : ∀ v ∈ nextPrefix t P, v≤18 := odd_bound _ _ _
  have hAb : ∀ v ∈ A, v≤18 := by
    intro v hv
    exact hb v (by rw [←hA]; simp [hv])
  rw [←hA]
  simpa only [List.singleton_append,Nat.add_assoc,Nat.reduceAdd] using
    V3SourceConnection.LeftPort.middle_reverse_exit_of_band_head
      (t+6) A (by omega) hAb

/-- The physical odd LEFT port required by the next absorbed-cap step is
supplied by an old U tile in the original source, for every bounded remainder.
The actual RIGHT port and subsequent source/counter return remain separate. -/
theorem reached_odd_left_port (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) (hU : (U t).IsPrefix P) :
    leftPort (t+7) (norm 10 (middle (t+6) (nextPrefix t P)).reverse 1).2=U (t+8) := by
  have hb : ∀ v ∈ (middle (t+6) (nextPrefix t P)).reverse, v≤18 := by
    intro v hv
    exact middle_bound _ _ v (List.mem_reverse.mp hv)
  have hc := norm_carry_le_one 10 (by decide)
    (middle (t+6) (nextPrefix t P)).reverse 1 hb (by decide)
  have h := (odd_port_arithmetic (t+7) 0
    (norm 10 (middle (t+6) (nextPrefix t P)).reverse 1).2
    (by omega) (by decide) hc).1.mpr (reached_reverse_exit t P ht hP hU)
  simpa only [Nat.add_assoc,Nat.reduceAdd] using h

theorem advance_band_prefix (t i : Nat) (P : List Nat)
    (ht : t%2=0) (hi : i<6) (hP : ∀ v ∈ P, v≤18)
    (hp : ((U t).take (20-2*i)).IsPrefix P) :
    ((U (t+2)).take (20-2*(i+2))).IsPrefix (advance t P) := by
  have hm := middle_band_prefix t i P ht (by omega) hP hp
  have ho := odd_band_prefix (t+1) (i+1) 1 (middle t P)
    (by omega) (by omega) (by decide) (middle_bound _ _) hm
  simpa only [advance,Nat.add_assoc,Nat.reduceAdd] using ho

private theorem old_odd_front_exit_fin : ∀ t : Fin 8, ∀ e : Fin 2,
    t.val%2=1 → (norm 10 ((U t.val).take 10).reverse e.val).2=
      P8UniversalPump.highCarry (phase t.val) := by
  decide +kernel

private theorem old_odd_front_exit (t e : Nat) (ht : t%2=1) (he : e≤1) :
    (norm 10 ((U t).take 10).reverse e).2=P8UniversalPump.highCarry (phase t) := by
  have hp : phase t=phase (t%8) := by apply Fin.ext; simp [phase]
  have hu : U t=U (t%8) := congrArg P8UniversalPump.tile hp
  simpa only [hu,hp] using old_odd_front_exit_fin
    ⟨t%8,Nat.mod_lt _ (by decide)⟩ ⟨e,Nat.lt_succ_of_le he⟩
      (by change (t%8)%2=1; omega)

/-- The same actual source U tile supplies the earlier physical odd LEFT
port of ReachedPair. The complete odd buffer is retained in the normalized
word, rather than replaced by a guessed high inlet. -/
theorem earlier_odd_left_port (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) (hU : (U t).IsPrefix P) :
    leftPort (t+5) (norm 10
      (middle (t+4) (advance (t+2) (returnedPrefix t (P++[14,14])))++buffer (t+5)).reverse 1).2=
      U (t+6) := by
  let X0 := P++[14,14]
  have hb0 : ∀ v ∈ X0, v≤18 := append_bound _ _ hP (by simp)
  have hp0 : ((U t).take (20-2*0)).IsPrefix X0 := by
    have htake : (U t).take 20=U t := by
      apply List.take_of_length_le
      rw [(background_sizes t).1]
      omega
    simpa only [Nat.mul_zero,Nat.sub_zero,htake,X0] using
      hU.trans (List.prefix_append P [14,14])
  have hp1 := middle_band_prefix t 0 X0 (by omega) (by decide) hb0 hp0
  have hp1a : ((U (t+1)).take 18).IsPrefix (middle t X0++buffer (t+1)) := by
    simpa only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] using
      hp1.trans (List.prefix_append (middle t X0) (buffer (t+1)))
  have hp2 := odd_band_prefix (t+1) 1 1 (middle t X0++buffer (t+1))
    (by omega) (by decide) (by decide)
    (append_bound _ _ (middle_bound _ _) (buffer_bound _)) hp1a
  have hp2' : ((U (t+2)).take 16).IsPrefix (returnedPrefix t X0) := by
    simpa only [returnedPrefix,Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub]
      using hp2
  have hp4 := advance_band_prefix (t+2) 2 (returnedPrefix t X0)
    (by omega) (by decide) (odd_bound _ _ _) hp2'
  have hp4' : ((U (t+4)).take 12).IsPrefix (advance (t+2) (returnedPrefix t X0)) := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] using hp4
  have hp5 := middle_band_prefix (t+4) 4 (advance (t+2) (returnedPrefix t X0))
    (by omega) (by decide) (odd_bound _ _ _) hp4'
  let M := middle (t+4) (advance (t+2) (returnedPrefix t X0))++buffer (t+5)
  have hfront : ((U (t+5)).take 10).IsPrefix M := by
    simpa only [M,Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] using
      hp5.trans (List.prefix_append _ (buffer (t+5)))
  have hM : ∀ v ∈ M, v≤18 := append_bound _ _ (middle_bound _ _) (buffer_bound _)
  have hMr : ∀ v ∈ M.reverse, v≤18 := by
    intro v hv
    exact hM v (List.mem_reverse.mp hv)
  have hg := norm_carry_le_one 10 (by decide) M.reverse 1 hMr (by decide)
  have hexit : (norm 10 M.reverse 1).2=P8UniversalPump.highCarry (phase (t+5)) := by
    obtain ⟨A,hA⟩ := hfront
    have hAr : ∀ v ∈ A.reverse, v≤18 := by
      intro v hv
      exact hM v (by rw [←hA]; exact List.mem_append_right _ (List.mem_reverse.mp hv))
    have he := norm_carry_le_one 10 (by decide) A.reverse 1 hAr (by decide)
    rw [←hA,List.reverse_append,norm_append]
    exact old_odd_front_exit (t+5) (norm 10 A.reverse 1).2 (by omega) he
  have h := (odd_port_arithmetic (t+5) 0 (norm 10 M.reverse 1).2
    (by omega) (by decide) hg).1.mpr hexit
  simpa only [M,X0,Nat.add_assoc,Nat.reduceAdd] using h

/-- One original finite U tile supplies both actual physical odd LEFT
ports in the same reached block. This does not assert that the source
tile is replenished or that the block belongs to a returning orbit. -/
theorem reached_both_odd_left_ports (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) (hU : (U t).IsPrefix P) :
    leftPort (t+5) (norm 10
      (middle (t+4) (advance (t+2) (returnedPrefix t (P++[14,14])))++buffer (t+5)).reverse 1).2=
      U (t+6) ∧
    leftPort (t+7) (norm 10 (middle (t+6) (nextPrefix t P)).reverse 1).2=U (t+8) :=
  ⟨earlier_odd_left_port t P ht hP hU,reached_odd_left_port t P ht hP hU⟩

#print axioms reached_band_prefix
#print axioms reached_reverse_exit
#print axioms reached_odd_left_port
#print axioms earlier_odd_left_port
#print axioms reached_both_odd_left_ports
end V3PostRefillContinuation.OuterPort
