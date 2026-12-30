import P196.CarryArithmetic.PhysicalModulo101.Epochs

/-! Parity-complete folded targets and their sixteen independent phase
classes, connected to actual ordinary rooted returns. -/

namespace PaperPhysical101

open Agent120.Neutral PaperBulkLinearCharges LatticeBand

def foldWord (w : List Nat) (mid : Option Nat) : List Nat :=
  w++mid.toList++w.reverse

def foldEndpoint (w : List Nat) (mid : Option Nat) : Int :=
  match mid with
  | none => if w.length%2=0 then 9*((moment w).2-(moment w).1)
      else 11*((moment w).1+(moment w).2)
  | some c => oddEndpoint w.length (moment w) c

def foldWidth (w : List Nat) (mid : Option Nat) : Nat := 2*w.length+mid.toList.length

theorem foldWord_length (w : List Nat) (mid : Option Nat) :
    (foldWord w mid).length=foldWidth w mid := by
  simp only [foldWord,foldWidth,List.length_append,List.length_reverse]
  omega

theorem folded_endpoint (w : List Nat) (mid : Option Nat) :
    Eq101 (value 10 (foldWord w mid)) (foldEndpoint w mid) := by
  cases mid with
  | none => simpa only [foldWord,Option.toList,List.append_nil,foldEndpoint] using folded_even w
  | some c => exact folded_odd w c

theorem physical_fold_width (n : Nat) (w : List Nat) (mid : Option Nat)
    (h : pairword n=foldWord w mid) : width n=foldWidth w mid := by
  have hh:=congrArg List.length h
  simpa only [pairword,length_pairs,foldWord_length,width] using hh

theorem endpoint_classes (B W J U D : List Nat) (hW : W.length=9) (hU : U.length=3)
    (q k : Nat) (mid : Option Nat) :
    foldEndpoint (halfWord B W J U D q k) mid=
      foldEndpoint (halfWord B W J U D (q%4) (k%4)) mid := by
  have hm:=half_moment_classes B W J U D hW hU q k
  have hl:=half_length_classes B W J U D q k
  cases mid with
  | none =>
    have hp : (halfWord B W J U D q k).length%2=
        (halfWord B W J U D (q%4) (k%4)).length%2 := by omega
    simp only [foldEndpoint,hm,hp]
  | some c => simp only [foldEndpoint,oddEndpoint,hm,hl]

theorem target_endpoint_classes (B W J U D : List Nat) (hW : W.length=9) (hU : U.length=3)
    (q k : Nat) (mid : Option Nat) :
    foldEndpoint (halfWord B W J U D q (k+5)) mid=
      foldEndpoint (halfWord B W J U D (q%4) (k%4+5)) mid := by
  rw [endpoint_classes B W J U D hW hU q (k+5) mid,
    endpoint_classes B W J U D hW hU (q%4) (k%4+5) mid,Nat.mod_mod]
  have hh : (k+5)%4=(k%4+5)%4 := by omega
  rw [hh]

theorem foldWidth_classes (B W J U D : List Nat) (q k : Nat) (mid : Option Nat) :
    foldWidth (halfWord B W J U D q k) mid%4=
      foldWidth (halfWord B W J U D (q%4) (k%4)) mid%4 := by
  have hl:=half_length_classes B W J U D q k
  unfold foldWidth
  omega

theorem inserted_half_width (B W J U D : List Nat) (hU : U.length=3) (q k : Nat) :
    (halfWord B W J U D q (k+5)).length=(halfWord B W J U D q k).length+15 := by
  simp only [half_length,hU]
  omega

theorem insertion_switches_channel (B W J U D : List Nat) (hU : U.length=3) (q k : Nat) :
    (halfWord B W J U D q (k+5)).length%2=
      1-(halfWord B W J U D q k).length%2 := by
  rw [inserted_half_width B W J U D hU q k]
  omega

def targetChecksum (B W J U D : List Nat) (q k : Nat) (mid : Option Nat) : Int :=
  (39*(-10)^(foldWidth (halfWord B W J U D q k) mid))*
    (foldEndpoint (halfWord B W J U D q (k+5)) mid-
      84*foldEndpoint (halfWord B W J U D q k) mid)

theorem checksum_sixteen_classes (B W J U D : List Nat) (hW : W.length=9) (hU : U.length=3)
    (q k : Nat) (mid : Option Nat) :
    Eq101 (targetChecksum B W J U D q k mid)
      (targetChecksum B W J U D (q%4) (k%4) mid) := by
  unfold targetChecksum
  rw [endpoint_classes B W J U D hW hU q k mid,
    target_endpoint_classes B W J U D hW hU q k mid]
  have h0:=powneg10_mod (foldWidth (halfWord B W J U D q k) mid)
  have h1:=powneg10_mod (foldWidth (halfWord B W J U D (q%4) (k%4)) mid)
  rw [foldWidth_classes B W J U D q k mid] at h0
  exact ((h0.trans h1.symm).mul_left 39).mul_right _

theorem actual_folded_checksum (n : Nat) (hn : 0<n) (hc : RootedClock n 120)
    (w v : List Nat) (mid : Option Nat)
    (hs : pairword n=foldWord w mid)
    (ht : pairword (orbit 10 n 120)=foldWord v mid) :
    Eq101 (weightedPackets n 30)
      ((39*(-10)^(foldWidth w mid))*(foldEndpoint v mid-84*foldEndpoint w mid)) := by
  have h:=epoch_checksum n hn hc
  have he0 : Eq101 (orbitValue n 0) (foldEndpoint w mid) := by
    change Eq101 (value 10 (pairword n)) (foldEndpoint w mid)
    rw [hs]
    exact folded_endpoint w mid
  have he1 : Eq101 (orbitValue n 120) (foldEndpoint v mid) := by
    change Eq101 (value 10 (pairword (orbit 10 n 120))) (foldEndpoint v mid)
    rw [ht]
    exact folded_endpoint v mid
  have hh:=h.trans ((he1.sub (he0.mul_left 84)).mul_left (39*(-10)^(width n)))
  rwa [physical_fold_width n w mid hs] at hh

theorem actual_sixteen_class_guard (n : Nat) (hn : 0<n) (hc : RootedClock n 120)
    (B W J U D : List Nat) (hW : W.length=9) (hU : U.length=3)
    (q k : Nat) (mid : Option Nat)
    (hs : pairword n=foldWord (halfWord B W J U D q k) mid)
    (ht : pairword (orbit 10 n 120)=foldWord (halfWord B W J U D q (k+5)) mid) :
    Eq101 (weightedPackets n 30) (targetChecksum B W J U D (q%4) (k%4) mid) :=
  (actual_folded_checksum n hn hc _ _ mid hs ht).trans
    (checksum_sixteen_classes B W J U D hW hU q k mid)

theorem actual_two_epoch_target (n : Nat) (hn : 0<n) (hc : RootedClock n 240)
    (w v u : List Nat) (mid : Option Nat)
    (hs : pairword n=foldWord w mid)
    (ht : pairword (orbit 10 n 120)=foldWord v mid)
    (hu : pairword (orbit 10 n 240)=foldWord u mid) :
    Eq101 (weightedPackets (orbit 10 n 120) 30-weightedPackets n 30)
      ((39*(-10)^(foldWidth w mid))*(83*foldEndpoint v mid+84*foldEndpoint w mid-foldEndpoint u mid)) := by
  have h0 : Eq101 (orbitValue n 0) (foldEndpoint w mid) := by
    change Eq101 (value 10 (pairword n)) (foldEndpoint w mid)
    rw [hs]
    exact folded_endpoint w mid
  have h1 : Eq101 (orbitValue n 120) (foldEndpoint v mid) := by
    change Eq101 (value 10 (pairword (orbit 10 n 120))) (foldEndpoint v mid)
    rw [ht]
    exact folded_endpoint v mid
  have h2 : Eq101 (orbitValue n 240) (foldEndpoint u mid) := by
    change Eq101 (value 10 (pairword (orbit 10 n 240))) (foldEndpoint u mid)
    rw [hu]
    exact folded_endpoint u mid
  have hh:=(two_epoch_checksum n hn hc).trans
    ((((h1.mul_left 83).add (h0.mul_left 84)).sub h2).mul_left (39*(-10)^(width n)))
  rwa [physical_fold_width n w mid hs] at hh

end PaperPhysical101
