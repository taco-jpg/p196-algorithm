import P196.Actual196FourteenSourceNineReturnSlice03
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-! SOURCE_ONLY_UNCOMPILED.
A generic actual [1,5,10,10,9,V] restriction, independent of the pending
fourth-seven continuation and its standalone fourth4 exclusion.
The original actual predecessor, complete map, clocks, widths and every
physical low/high carry are retained. No inverse evaluator is used. -/
namespace P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false

def FirstFivePorts (q : Nat → Nat) (K a b c u : Nat) : Prop :=
  a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧
    wordPrefix q 5=[10,4+9*a,6+9*b,4+9*c,5+9*u] ∧
    wordPrefix (DecimalDigits.carry q) 6=[0,1,a,b,c,u] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 5=[1,a,b,c,u]

private theorem image_six
    (q : Nat → Nat) (K W : Nat) (d : Nat → Nat) (room : 6≤W)
    (columns : ∀ i, i<W → nextColumns q K i=columnSum d W i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d W) 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
      columnSum d W 3,columnSum d W 4,columnSum d W 5]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
    columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]

private theorem current_room_seven
    (q : Nat → Nat) (W V : Nat) (ad : Admissible W q) (room : 6≤W)
    (word : wordPrefix q 6=[1,5,10,10,9,V]) : 7≤W := by
  by_cases six : W=6
  · have second := congrArg (fun xs : List Nat => xs.getD 1 0) word
    have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) word
    change q 1=5 at second
    change q 4=9 at fifth
    have reflection := ad.2.2.2.1 1 (by omega)
    rw [six] at reflection
    change q 1=q 4 at reflection
    omega
  · omega

private theorem first_five_physical
    (q : Nat → Nat) (K V : Nat) (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[1,5,10,10,9,V]) :
    ∃ a b c u, FirstFivePorts q K a b c u := by
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let u := DecimalDigits.carry q (K-4)
  have ha : a<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega)
    omega
  have hb : b<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-2) (by omega)
    omega
  have hc : c<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (by omega)
    omega
  have hu : u<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
    omega
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (nextColumns q K) 4=[1,5,10,10] at four
  have head := (Actual196FourteenSourceNineReturnSlice.growing_four_frame
    1 5 10 10 (by decide) (by decide) q K ad (by omega) mode four).1
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head] <;> decide
  have image1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  change nextColumns q K 1=5 at image1
  have balance1 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 1 1 4 1 ad (by decide) (by omega) mode
    (by decide) (by decide) (by decide) head low1
    (by rw [show K-1+1=K by omega]; exact mode) image1
  have entry1 : q 1=4+9*a := balance1.1
  have low2 : DecimalDigits.carry q 2=a := balance1.2
  have image2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  change nextColumns q K 2=10 at image2
  have balance2 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 2 4 6 a ad (by decide) (by omega) mode
    (by decide) (by decide) ha entry1 low2
    (by rw [show K-2+1=K-1 by omega]) image2
  have entry2 : q 2=6+9*b := balance2.1
  have low3 : DecimalDigits.carry q 3=b := balance2.2
  have image3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change nextColumns q K 3=10 at image3
  have balance3 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 3 6 4 b ad (by decide) (by omega) mode
    (by decide) (by decide) hb entry2 low3
    (by rw [show K-3+1=K-2 by omega]) image3
  have entry3 : q 3=4+9*c := balance3.1
  have low4 : DecimalDigits.carry q 4=c := balance3.2
  have image4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change nextColumns q K 4=9 at image4
  have balance4 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 4 4 5 c ad (by decide) (by omega) mode
    (by decide) (by decide) hc entry3 low4
    (by rw [show K-4+1=K-3 by omega]) image4
  have entry4 : q 4=5+9*u := balance4.1
  have low5 : DecimalDigits.carry q 5=u := balance4.2
  refine ⟨a,b,c,u,ha,hb,hc,hu,?_,?_,?_⟩
  · change [q 0,q 1,q 2,q 3,q 4]=_
    rw [head,entry1,entry2,entry3,entry4]
  · change [0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
      DecimalDigits.carry q 3,DecimalDigits.carry q 4,DecimalDigits.carry q 5]=_
    rw [low1,low2,low3,low4,low5]
  · change [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
      DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
      DecimalDigits.carry q (K-4)]=_
    rw [mode]

private theorem source_room_nine
    (q : Nat → Nat) (K a b c u : Nat) (ad : Admissible K q) (room : 6≤K)
    (ports : FirstFivePorts q K a b c u) : 9≤K := by
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) ports.2.2.2.2.1
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) ports.2.2.2.2.1
  have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) ports.2.2.2.2.1
  change q 2=6+9*b at third
  change q 3=4+9*c at fourth
  change q 4=5+9*u at fifth
  by_cases wide : 9≤K
  · exact wide
  · have small : K=6 ∨ K=7 ∨ K=8 := by omega
    rcases small with rfl | rfl | rfl
    · have mirrored := ad.2.2.2.1 2 (by decide)
      change q 2=q 3 at mirrored
      omega
    · have mirrored := ad.2.2.2.1 2 (by decide)
      change q 2=q 4 at mirrored
      omega
    · have mirrored := ad.2.2.2.1 3 (by decide)
      change q 3=q 4 at mirrored
      omega

private theorem supplied_sixth_bounds
    (q : Nat → Nat) (K V a b c u : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1)
    (ports : FirstFivePorts q K a b c u)
    (word : wordPrefix (nextColumns q K) 6=[1,5,10,10,9,V]) :
    5≤V+1 ∧ V≤15 := by
  have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) ports.2.2.2.2.1
  have low5 := congrArg (fun xs : List Nat => xs.getD 5 0) ports.2.2.2.2.2.1
  have high4 := congrArg (fun xs : List Nat => xs.getD 4 0) ports.2.2.2.2.2.2
  change q 4=5+9*u at fifth
  change DecimalDigits.carry q 5=u at low5
  change DecimalDigits.carry q (K-4)=u at high4
  have hu : u<2 := ports.2.2.2.1
  let v := DecimalDigits.carry q (K-5)
  have hv : v<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
    omega
  have reverse := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,fifth,high4] at reverse
  have previous : SevenColumn.carry (5+9*u) v=u := reverse.symm
  have delayed := folded_delay_update q K 4 (by omega) ad.2.2.2.1
  rw [show K-1-4=K-5 by omega,fifth] at delayed
  have emit := folded_emission_overflow q K 5 (by omega) mode
  have current := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change nextColumns q K 5=V at current
  rw [current,low5,delayed] at emit
  have scalar : V=SevenColumn.lowDigit (q 5) u+
      SevenColumn.lowDigit (5+9*u) v := emit
  exact growing_output_bounds 5 u V (q 5) v hu hv previous scalar

def SixthPorts (q : Nat → Nat) (K B a b c u v n : Nat) : Prop :=
  FirstFivePorts q K a b c u ∧ v<2 ∧ n<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,4+9*c,5+9*u,B+9*v] ∧
    wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,c,u,v] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[1,a,b,c,u,v,n] ∧
    (K=9 → B=4 ∧ u=1 ∧ c=v) ∧
    (K=10 → B=5 ∧ u=v) ∧
    (K=11 → (B+9*v)%2=0 ∧ n=u)

private theorem physical_width_corners
    (q : Nat → Nat) (K B a b c u v n : Nat)
    (ad : Admissible K q) (lower : 1≤B) (upper : B≤8)
    (bits : FirstFivePorts q K a b c u) (_hv : v<2)
    (word : wordPrefix q 6=[10,4+9*a,6+9*b,4+9*c,5+9*u,B+9*v])
    (low5 : DecimalDigits.carry q 5=u)
    (high6 : DecimalDigits.carry q (K-6)=n) :
    (K=9 → B=4 ∧ u=1 ∧ c=v) ∧
    (K=10 → B=5 ∧ u=v) ∧
    (K=11 → (B+9*v)%2=0 ∧ n=u) := by
  have hc : c<2 := bits.2.2.1
  have hu : u<2 := bits.2.2.2.1
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have sixth := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change q 3=4+9*c at fourth
  change q 4=5+9*u at fifth
  change q 5=B+9*v at sixth
  refine ⟨?_,?_,?_⟩
  · intro size
    have reflection := ad.2.2.2.1 3 (by omega)
    rw [size] at reflection
    change q 3=q 5 at reflection
    have parity := ad.2.2.2.2 4 (by omega) (by omega)
    rw [fifth] at parity
    omega
  · intro size
    have reflection := ad.2.2.2.1 4 (by omega)
    rw [size] at reflection
    change q 4=q 5 at reflection
    omega
  · intro size
    have parity := ad.2.2.2.2 5 (by omega) (by omega)
    rw [sixth] at parity
    rw [size] at high6
    change DecimalDigits.carry q 5=n at high6
    exact ⟨parity,high6.symm.trans low5⟩

theorem supplied_growing_sixth_ports
    (q : Nat → Nat) (K B : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1)
    (lower : 1≤B) (upper : B≤8)
    (word : wordPrefix (nextColumns q K) 6=[1,5,10,10,9,5+B]) :
    ∃ a b c u v n, 9≤K ∧ SixthPorts q K B a b c u v n := by
  obtain ⟨a,b,c,u,ports⟩ := first_five_physical q K (5+B) ad room mode word
  have wide := source_room_nine q K a b c u ad room ports
  let v := DecimalDigits.carry q (K-5)
  let n := DecimalDigits.carry q (K-6)
  have hv : v<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
    omega
  have hn : n<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
    omega
  have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) ports.2.2.2.2.1
  have low5 := congrArg (fun xs : List Nat => xs.getD 5 0) ports.2.2.2.2.2.1
  have high4 := congrArg (fun xs : List Nat => xs.getD 4 0) ports.2.2.2.2.2.2
  change q 4=5+9*u at fifth
  change DecimalDigits.carry q 5=u at low5
  change DecimalDigits.carry q (K-4)=u at high4
  have image5 := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change nextColumns q K 5=5+B at image5
  have balance := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 5 5 B u ad (by decide) (by omega) mode lower upper
    ports.2.2.2.1 fifth low5
    (by rw [show K-5+1=K-4 by omega]; exact high4) image5
  have entry5 : q 5=B+9*v := balance.1
  have low6 : DecimalDigits.carry q 6=v := balance.2
  have fullWord : wordPrefix q 6=[10,4+9*a,6+9*b,4+9*c,5+9*u,B+9*v] := by
    change wordPrefix q 5 ++ [q 5]=_
    rw [ports.2.2.2.2.1,entry5] <;> rfl
  have fullLow : wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,c,u,v] := by
    change wordPrefix (DecimalDigits.carry q) 6 ++ [DecimalDigits.carry q 6]=_
    rw [ports.2.2.2.2.2.1,low6] <;> rfl
  have fullHigh : wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=
      [1,a,b,c,u,v,n] := by
    change wordPrefix (fun i => DecimalDigits.carry q (K-i)) 5 ++
      [DecimalDigits.carry q (K-5),DecimalDigits.carry q (K-6)]=_
    rw [ports.2.2.2.2.2.2] <;> rfl
  have corners := physical_width_corners q K B a b c u v n ad lower upper
    ports hv fullWord low5 (show DecimalDigits.carry q (K-6)=n from rfl)
  exact ⟨a,b,c,u,v,n,wide,ports,hv,hn,fullWord,fullLow,fullHigh,corners⟩

private theorem actual_first_five
    (t W V : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,9,V]) :
    ∃ e K a b c u, 0<t ∧ 9≤K ∧ K+1=W ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      FirstFivePorts (columnSum e K) K a b c u ∧
      wordPrefix (nextColumns (columnSum e K) K) 6=[1,5,10,10,9,V] := by
  have currentRoom := current_room_seven (columnSum d W) W V
    (canonical_admissible _ _ _ can) room word
  have positive := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive
    t W d (by omega) can
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=1 at first
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sameWidth : K+1=W := by simpa [nextWidth,mode] using width
  have image := (image_six (columnSum e K) K W d room columns).trans word
  have ad := canonical_admissible _ _ _ ce
  obtain ⟨a,b,c,u,ports⟩ :=
    first_five_physical (columnSum e K) K V ad (by omega) mode image
  have wide := source_room_nine (columnSum e K) K a b c u ad (by omega) ports
  exact ⟨e,K,a,b,c,u,positive,wide,sameWidth,ce,width,columns,mode,ports,image⟩

theorem actual_one_five_ten_ten_nine_sixth_bounds
    (t W V : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,9,V]) :
    10≤W ∧ 5≤V+1 ∧ V≤15 := by
  obtain ⟨e,K,a,b,c,u,_positive,wide,sameWidth,ce,_width,_columns,mode,ports,image⟩ :=
    actual_first_five t W V d room can word
  have bound := supplied_sixth_bounds (columnSum e K) K V a b c u
    (canonical_admissible _ _ _ ce) (by omega) mode ports image
  exact ⟨by omega,bound⟩

def GrowingSixthHistory (t W B : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧ 6≤W ∧ 1≤B ∧ B≤8 ∧
    wordPrefix (columnSum d W) 6=[1,5,10,10,9,5+B] ∧ 0<t ∧ 10≤W ∧
    ∃ e K a b c u v n, 9≤K ∧ K+1=W ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      SixthPorts (columnSum e K) K B a b c u v n

theorem actual_one_five_ten_ten_nine_growing_history
    (t W B : Nat) (d : Nat → Nat) (room : 6≤W)
    (lower : 1≤B) (upper : B≤8)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,9,5+B]) :
    GrowingSixthHistory t W B d := by
  obtain ⟨e,K,_a,_b,_c,_u,positive,wide,sameWidth,ce,width,columns,mode,_ports,image⟩ :=
    actual_first_five t W (5+B) d room can word
  obtain ⟨a,b,c,u,v,n,sourceRoom,ports⟩ :=
    supplied_growing_sixth_ports (columnSum e K) K B
      (canonical_admissible _ _ _ ce) (by omega) mode lower upper image
  exact ⟨can,room,lower,upper,word,positive,by omega,
    e,K,a,b,c,u,v,n,sourceRoom,sameWidth,ce,width,columns,mode,ports⟩

#print axioms supplied_growing_sixth_ports
#print axioms actual_one_five_ten_ten_nine_sixth_bounds
#print axioms actual_one_five_ten_ten_nine_growing_history
end P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory
