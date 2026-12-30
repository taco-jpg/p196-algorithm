import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base

/-! Literal regular-family digit words from REPORT_202 section 5 and
REPORT_212 Appendix A. All lists here are units first. -/

namespace PaperRegularFamily

open Agent120.Neutral

def band (L : List Nat) (x : Nat) (C : List Nat) (y : Nat)
    (R : List Nat) (r : Nat) : List Nat :=
  L ++ (List.replicate r x ++ (C ++ (List.replicate r y ++ R)))

def W (b k : Nat) : List Nat :=
  List.replicate k 0 ++ ([b-1,b-2] ++ (List.replicate k (b-1) ++ [0,1]))

def Wt (b k : Nat) : List Nat := 0::W b k

def P (b a r : Nat) : List Nat :=
  band [a,a-1] (b-1) [b-a-1,b-a-1,b-a-1,b-a] 0 [a,a] r

def qCenter (b a : Nat) : List Nat :=
  if 2*a<b then [b-a-1,b-2*a-1,b-a]
  else [b-a-1,2*b-2*a-1,b-a-1]

def Q (b a r : Nat) : List Nat :=
  band [a,a-1] (b-1) (qCenter b a) 0 [a,a] r

def coeff (b a r : Nat) (C : List Nat) : List Nat :=
  band [2*a,2*a-1] (b-1) C (b-1) [2*a-1,2*a] r

def pOvershoot (b a r : Nat) : List Nat :=
  let z := 2*a-b
  let u := 2*b-2*a
  band [z,z] 0 [u,u-2,u-2,u-1] (b-1) [z-1,z+1,1] r

def qOvershoot (b a r : Nat) : List Nat :=
  let z := 2*a-b
  let u := 2*b-2*a
  let M := 2*u-2
  band [z,z] 0 [u-1,M%b,u-2+M/b] (b-1) [z-1,z+1,1] r

theorem W_shape (b r : Nat) :
    W b (r+2)=band [0,0] 0 [b-1,b-2,b-1,b-1] (b-1) [0,1] r := by
  unfold W band
  simp only [List.replicate_succ,List.replicate_zero,
    List.nil_append,List.cons_append,List.append_assoc]

theorem Wt_shape (b r : Nat) :
    Wt b (r+1)=band [0,0] 0 [b-1,b-2,b-1] (b-1) [0,1] r := by
  unfold Wt W band
  simp only [List.replicate_succ,List.replicate_zero,
    List.nil_append,List.cons_append,List.append_assoc]

theorem zip_replicate (x y r : Nat) :
    List.zipWith (·+·) (List.replicate r x) (List.replicate r y)=
      List.replicate r (x+y) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ,ih]

theorem pairs_band (L R C : List Nat) (x y r : Nat) (hl : L.length=R.length) :
    pairs (band L x C y R r)=
      band (List.zipWith (·+·) L R.reverse) (x+y) (pairs C) (y+x)
        (List.zipWith (·+·) R L.reverse) r := by
  unfold pairs band
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]
  rw [List.zipWith_append (by simpa using hl),
    List.zipWith_append (by simp),List.zipWith_append (by simp),
    List.zipWith_append (by simp),zip_replicate,zip_replicate]

theorem pairs_W (b r : Nat) (hb : 2≤b) :
    pairs (W b (r+2))=band [1,0] (b-1)
      [2*b-2,2*b-3,2*b-3,2*b-2] (b-1) [0,1] r := by
  rw [W_shape,pairs_band _ _ _ _ _ _ (by rfl)]
  have h1 : b-1+(b-1)=2*b-2 := by omega
  have h2 : b-2+(b-1)=2*b-3 := by omega
  have h3 : b-1+(b-2)=2*b-3 := by omega
  simp [pairs,h1,h2,h3]

theorem pairs_Wt (b r : Nat) (hb : 2≤b) :
    pairs (Wt b (r+1))=band [1,0] (b-1)
      [2*b-2,2*b-4,2*b-2] (b-1) [0,1] r := by
  rw [Wt_shape,pairs_band _ _ _ _ _ _ (by rfl)]
  have h1 : b-1+(b-1)=2*b-2 := by omega
  have h2 : b-2+(b-2)=2*b-4 := by omega
  simp [pairs,h1,h2]

theorem pairs_P (b a r : Nat) (ha : 1≤a) (hab : a<b) :
    pairs (P b a r)=coeff b a r
      [2*b-2*a-1,2*b-2*a-2,2*b-2*a-2,2*b-2*a-1] := by
  rw [P,pairs_band _ _ _ _ _ _ (by rfl)]
  have he : a+a=2*a := by omega
  have he' : a+(a-1)=2*a-1 := by omega
  have he'' : a-1+a=2*a-1 := by omega
  have hc : b-a-1+(b-a)=2*b-2*a-1 := by omega
  have hc' : b-a+(b-a-1)=2*b-2*a-1 := by omega
  have hd : b-a-1+(b-a-1)=2*b-2*a-2 := by omega
  simp [coeff,pairs,he,he',he'',hc,hc',hd]

theorem pairs_Q_low (b a r : Nat) (ha : 1≤a) (hl : 2*a<b) :
    pairs (Q b a r)=coeff b a r
      [2*b-2*a-1,2*b-4*a-2,2*b-2*a-1] := by
  rw [Q,pairs_band _ _ _ _ _ _ (by rfl)]
  have he : a+a=2*a := by omega
  have he' : a+(a-1)=2*a-1 := by omega
  have he'' : a-1+a=2*a-1 := by omega
  have hc : b-a-1+(b-a)=2*b-2*a-1 := by omega
  have hc' : b-a+(b-a-1)=2*b-2*a-1 := by omega
  have hd : b-2*a-1+(b-2*a-1)=2*b-4*a-2 := by omega
  simp [coeff,qCenter,hl,pairs,he,he',he'',hc,hc',hd]

theorem pairs_Q_high (b a r : Nat) (ha : 1≤a) (hab : a<b) (hh : b≤2*a) :
    pairs (Q b a r)=coeff b a r
      [2*b-2*a-2,4*b-4*a-2,2*b-2*a-2] := by
  rw [Q,pairs_band _ _ _ _ _ _ (by rfl)]
  have he : a+a=2*a := by omega
  have he' : a+(a-1)=2*a-1 := by omega
  have he'' : a-1+a=2*a-1 := by omega
  have hc : b-a-1+(b-a-1)=2*b-2*a-2 := by omega
  have hd : 2*b-2*a-1+(2*b-2*a-1)=4*b-4*a-2 := by omega
  simp [coeff,qCenter,show ¬2*a<b by omega,pairs,he,he',he'',hc,hd]

end PaperRegularFamily
