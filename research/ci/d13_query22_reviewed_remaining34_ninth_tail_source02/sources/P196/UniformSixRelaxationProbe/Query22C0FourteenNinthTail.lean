import P196.UniformSixRelaxationProbe.Query22C0FourteenTemporalSelection

/-! Same-array ninth/eighth return from the selected M14 temporal ports.
The complete original profile remains attached. The final eighth-depth
pair has two correlated alternatives; no inlet is selected independently
of its actual coefficient. Only the existing TenthRules are used. -/
namespace UniformSixRelaxationProbe.Query22C0FourteenNinthTail
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0FourteenTemporalSelection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem late_seventh_chain
    (q t x u k a j z s f n l v : Nat)
    (_qlo : 9≤q) (_qhi : q≤12)
    (_bt : t≤1) (_bu : u≤1) (_bk : k≤1)
    (_bj : j≤1) (_bf : f≤1) (_bl : l≤1) (_bv : v≤1)
    (_lowQ : 1=(q+t)/10)
    (_stepQ : x=(q+t)%10+q%10)
    (_lowX : k=(x+u)/10)
    (_evenX : a=(15+k)%10+(x+1)%10)
    (_lowA : 1=(a+j)/10)
    (_oddA : z=(a+j)%10+a%10)
    (_evenZ : s=9+z%10)
    (_lowS : 1=(s+f)/10)
    (_oddS : n=(s+f)%10+(s+1)%10)
    (_lowN : l=(n+v)/10)
    (_last : 7=(11+l)%10+(n+1)%10) :
    q=12 ∧ t=1 ∧ x=5 ∧ k=0 ∧ a=11 ∧ j=1 ∧
      z=3 ∧ s=12 ∧ f=0 ∧ n=5 ∧ l=0 := by
  have lowerA : 9≤a := by omega
  have remFifteen : (15+k)%10=5+k := by omega
  by_cases qnine : q=9
  · have tone : t=1 := by omega
    have xnine : x=9 := by simpa only [qnine,tone] using _stepQ
    rw [remFifteen,xnine] at _evenX
    change a=5+k+0 at _evenX
    omega
  · have qten : 10≤q := by omega
    have remQLow : (q+t)%10+10=q+t := by omega
    have remQHigh : q%10+10=q := by omega
    have xform : x+20=2*q+t := by omega
    have xupper : x≤5 := by omega
    clear _lowQ _stepQ
    have kzero : k=0 := by omega
    clear _lowX
    have remX : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    rw [remFifteen,kzero,remX] at _evenX
    have aform : a=6+x := by omega
    have upperA : a≤11 := by omega
    clear _evenX
    by_cases anine : a=9
    · have jone : j=1 := by omega
      have znine : z=9 := by simpa only [anine,jone] using _oddA
      have seighteen : s=18 := by simpa only [znine] using _evenZ
      have remS : (18+f)%10=8+f := by omega
      have remNineteen : (18+1 : Nat)%10=9 := by decide
      rw [seighteen,remS,remNineteen] at _oddS
      have nform : n=17+f := by omega
      have lone : l=1 := by omega
      have remN : (n+1)%10+9=n := by omega
      have remEleven : (11+l)%10=1+l := by omega
      rw [remEleven] at _last
      omega
    · have aten : 10≤a := by omega
      clear _lowA
      have remALow : (a+j)%10+10=a+j := by omega
      have remAHigh : a%10+10=a := by omega
      have zform : z+20=2*a+j := by omega
      have zupper : z≤3 := by omega
      clear _oddA
      have remZ : z%10=z := Nat.mod_eq_of_lt (by omega)
      have sform : s=9+z := by simpa only [remZ] using _evenZ
      have supper : s≤12 := by omega
      clear _evenZ
      by_cases snine : s=9
      · have fone : f=1 := by omega
        have nzero : n=0 := by simpa only [snine,fone] using _oddS
        have lzero : l=0 := by omega
        rw [nzero,lzero] at _last
        omega
      · have sten : 10≤s := by omega
        have remSLow : (s+f)%10+10=s+f := by omega
        have remSHigh : (s+1)%10+10=s+1 := by omega
        have nform : n+19=2*s+f := by omega
        have nupper : n≤6 := by omega
        clear _lowS _oddS
        have lzero : l=0 := by omega
        clear _lowN
        have remN : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
        rw [lzero,remN] at _last
        change 7=1+(n+1) at _last
        have nfive : n=5 := by omega
        have stwelve : s=12 := by omega
        have fzero : f=0 := by omega
        have zthree : z=3 := by omega
        have aeleven : a=11 := by omega
        have jone : j=1 := by omega
        have xfive : x=5 := by omega
        have qtwelve : q=12 := by omega
        have tone : t=1 := by omega
        exact ⟨qtwelve,tone,xfive,kzero,aeleven,jone,
          zthree,stwelve,fzero,nfive,lzero⟩

private theorem eighth_return_modes
    (a j y k t z b w c d : Nat)
    (_ba : a≤18) (_bj : j≤1) (_bk : k≤1) (_bt : t≤1)
    (_bb : b≤1) (_bc : c≤1) (_bd : d≤1)
    (_lowA : 1=(a+j)/10)
    (_oddA : y=(a+j)%10+(a+1)%10)
    (_lowY : k=(y+t)/10)
    (_evenY : z=3+k+y%10)
    (_lowZ : 0=(z+b)/10)
    (_oddZ : w=(z+b)%10+(z+1)%10)
    (_lowW : c=(w+d)/10)
    (_evenW : 7=5+c+w%10) :
    z=5 ∧ b=0 ∧ w=11 ∧ c=1 ∧
      ((a=10 ∧ j=1 ∧ y=2 ∧ k=0) ∨
       (a=15 ∧ j=0 ∧ y=11 ∧ k=1)) := by
  have lowerA : 9≤a := by omega
  have bandA : 10≤a+j ∧ a+j≤19 := by constructor <;> omega
  clear _lowA
  have remALow : (a+j)%10+10=a+j := by omega
  have remAHigh : (a+1)%10+10=a+1 := by omega
  have yform : y+19=2*a+j := by omega
  have yupper : y≤18 := by omega
  clear _oddA
  have zband : 3≤z ∧ z+b≤9 := by constructor <;> omega
  clear _lowZ
  have remZLow : (z+b)%10=z+b := Nat.mod_eq_of_lt (by omega)
  by_cases znine : z=9
  · have bzero : b=0 := by omega
    have wnine : w=9 := by simpa only [znine,bzero] using _oddZ
    rw [wnine] at _evenW
    omega
  · have zeight : z≤8 := by omega
    have remZHigh : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [remZLow,remZHigh] at _oddZ
    have wform : w=2*z+b+1 := by omega
    have wrange : 7≤w ∧ w≤18 := by constructor <;> omega
    have wten : 10≤w := by
      by_cases small : w<10
      · have remW : w%10=w := Nat.mod_eq_of_lt small
        rw [remW] at _evenW
        omega
      · omega
    have cone : c=1 := by omega
    clear _lowW
    have remW : w%10+10=w := by omega
    have weleven : w=11 := by omega
    have zfive : z=5 := by omega
    have bzero : b=0 := by omega
    have mode :
        (a=10 ∧ j=1 ∧ y=2 ∧ k=0) ∨
        (a=15 ∧ j=0 ∧ y=11 ∧ k=1) := by
      by_cases kzero : k=0
      · have ytwo : y=2 := by omega
        have aten : a=10 := by omega
        have jone : j=1 := by omega
        exact Or.inl ⟨aten,jone,ytwo,kzero⟩
      · have kone : k=1 := by omega
        have yeleven : y=11 := by omega
        have afifteen : a=15 := by omega
        have jzero : j=0 := by omega
        exact Or.inr ⟨afifteen,jzero,yeleven,kone⟩
    exact ⟨zfive,bzero,weleven,cone,mode⟩

structure FourteenNinthTailProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenSelectedTemporalProfile A L H
  coefficient1910 : A 19 10=9
  inlet1910 : L 19 10=0
  coefficient2010 : A 20 10=18
  inlet209 : L 20 9=1
  coefficient219 : A 21 9=18
  inlet219 : L 21 9=1
  coefficient229 : A 22 9=18
  inlet228 : L 22 8=1
  coefficient238 : A 23 8=12
  inlet238 : L 23 8=1
  coefficient248 : A 24 8=5
  inlet247 : L 24 7=0
  coefficient257 : A 25 7=11
  inlet257 : L 25 7=1
  coefficient267 : A 26 7=3
  coefficient276 : A 27 6=12
  inlet276 : L 27 6=0
  coefficient286 : A 28 6=5
  inlet285 : L 28 5=0
  coefficient277 : A 27 7=5
  inlet277 : L 27 7=0
  coefficient287 : A 28 7=11
  inlet286 : L 28 6=1
  eighth_modes :
    (A 25 8=10 ∧ L 25 8=1 ∧ A 26 8=2 ∧ L 26 7=0) ∨
    (A 25 8=15 ∧ L 25 8=0 ∧ A 26 8=11 ∧ L 26 7=1)

/-- Return to the original third-lap ports selects the remaining
ninth chain, retaining both actual eighth-depth modes. -/
theorem fourteen_ninth_tail_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenSelectedTemporalProfile A L H) :
    FourteenNinthTailProfile A L H := by
  have old := p.original
  have backward := old.original
  have third := backward.original
  have middle := third.original
  have «partial» := middle.third
  have a218 : A 21 8=11 := old.middle_ports.1
  have a228 : A 22 8=3 := old.middle_ports.2.2.1
  have a237 : A 23 7=7 := old.middle_ports.2.2.2.2.1
  have l237 : L 23 7=1 := old.middle_ports.2.2.2.2.2.1
  have a247 : A 24 7=15 := old.middle_ports.2.2.2.2.2.2.1
  have a256 : A 25 6=9 := old.sixth_ports.1
  have l256 : L 25 6=1 := old.sixth_ports.2.1
  have a266 : A 26 6=9 := old.sixth_ports.2.2.1
  have h266 : H 26 6=0 := old.sixth_ports.2.2.2.2.1
  have l266 : L 26 6=0 := old.sixth_ports.2.2.2.2.2
  have a275 : A 27 5=15 := by
    simpa only [old.second_bit] using «partial».left_fifth.2.2.2.1
  have l275 : L 27 5=1 := by
    simpa only [old.second_bit] using «partial».left_fifth.2.2.2.2.1
  have a285 : A 28 5=11 := by
    simpa only [old.second_bit] using «partial».left_fifth.2.2.2.2.2
  have a295 : A 29 5=7 := «partial».middle_fifth.1
  have a296 : A 29 6=7 := «partial».middle_sixth.2.2.1

  have bit1810 := (r.bounds 18 (by decide) 10).2.1
  have bit1910 := (r.bounds 19 (by decide) 10).2.1
  have bit209 := (r.bounds 20 (by decide) 9).2.1
  have bit219 := (r.bounds 21 (by decide) 9).2.1
  have bit229 := (r.bounds 22 (by decide) 9).2.1
  have bit238 := (r.bounds 23 (by decide) 8).2.1
  have bit248 := (r.bounds 24 (by decide) 8).2.1
  have bit247 := (r.bounds 24 (by decide) 7).2.1
  have bit257 := (r.bounds 25 (by decide) 7).2.1
  have bit276 := (r.bounds 27 (by decide) 6).2.1
  have bit285 := (r.bounds 28 (by decide) 5).2.1
  have bit286 := (r.bounds 28 (by decide) 6).2.1

  have high1810 : H 18 10=(A 18 10+H 18 9)/10 :=
    r.high 18 (by decide) 10 (by decide) (by decide)
  have h1810 : H 18 10=0 := by
    simpa only [p.coefficient1810,p.high189] using high1810
  have even1810 : A 19 10=(A 18 10+L 18 10)%10+(A 18 11+H 18 10)%10 :=
    r.even 18 (by decide) (by decide) 10 (by decide) (by decide)
  have rem1810 : (8+L 18 10)%10=8+L 18 10 := Nat.mod_eq_of_lt (by omega)
  rw [p.coefficient1810,h1810,Nat.add_zero,rem1810] at even1810
  have low199 : L 19 9=(A 19 10+L 19 10)/10 :=
    r.low 19 (by decide) 9 (by decide) (by decide)
  rw [old.inlet199] at low199
  have band1910 : A 19 10+L 19 10≤9 := by omega
  have range1910 : 8≤A 19 10 ∧ A 19 10≤9 := by constructor <;> omega
  clear low199
  have high199 : H 19 9=(A 19 9+H 19 8)/10 :=
    r.high 19 (by decide) 9 (by decide) (by decide)
  have h199 : H 19 9=0 := by
    simpa only [old.coefficient199,middle.high198] using high199
  have odd1910 : A 20 10=(A 19 10+L 19 10)%10+(A 19 10+H 19 9)%10 :=
    r.odd 19 (by decide) (by decide) 10 (by decide) (by decide)
  have rem1910Low : (A 19 10+L 19 10)%10=A 19 10+L 19 10 :=
    Nat.mod_eq_of_lt (by omega)
  have rem1910High : A 19 10%10=A 19 10 := Nat.mod_eq_of_lt (by omega)
  rw [h199,Nat.add_zero,rem1910Low,rem1910High] at odd1910
  have step2010 : A 20 10=2*A 19 10+L 19 10 := by omega
  have range2010 : 16≤A 20 10 ∧ A 20 10≤18 := by constructor <;> omega

  have high209 : H 20 9=(A 20 9+H 20 8)/10 :=
    r.high 20 (by decide) 9 (by decide) (by decide)
  have h209 : H 20 9=1 := by
    simpa only [old.coefficient209,backward.high208] using high209
  have even209 : A 21 9=(A 20 9+L 20 9)%10+(A 20 10+H 20 9)%10 :=
    r.even 20 (by decide) (by decide) 9 (by decide) (by decide)
  have rem209 : (18+L 20 9)%10=8+L 20 9 := by omega
  have rem2010 : (A 20 10+1)%10+9=A 20 10 := by omega
  rw [old.coefficient209,h209,rem209] at even209
  have step219 : A 21 9+1=A 20 10+L 20 9 := by omega
  have range219 : 15≤A 21 9 ∧ A 21 9≤18 := by constructor <;> omega
  have high218 : H 21 8=(A 21 8+H 21 7)/10 :=
    r.high 21 (by decide) 8 (by decide) (by decide)
  have h218 : H 21 8=1 := by
    simpa only [a218,middle.high217] using high218
  have odd219 : A 22 9=(A 21 9+L 21 9)%10+(A 21 9+H 21 8)%10 :=
    r.odd 21 (by decide) (by decide) 9 (by decide) (by decide)
  have rem219Low : (A 21 9+L 21 9)%10+10=A 21 9+L 21 9 := by omega
  have rem219High : (A 21 9+1)%10+10=A 21 9+1 := by omega
  rw [h218] at odd219
  have step229 : A 22 9+19=2*A 21 9+L 21 9 := by omega
  have range229 : 11≤A 22 9 ∧ A 22 9≤18 := by constructor <;> omega
  have low228 : L 22 8=(A 22 9+L 22 9)/10 :=
    r.low 22 (by decide) 8 (by decide) (by decide)
  have l228 : L 22 8=1 := by omega
  clear low228
  have high228 : H 22 8=(A 22 8+H 22 7)/10 :=
    r.high 22 (by decide) 8 (by decide) (by decide)
  have h228 : H 22 8=0 := by
    simpa only [a228,middle.high227] using high228
  have even228 : A 23 8=(A 22 8+L 22 8)%10+(A 22 9+H 22 8)%10 :=
    r.even 22 (by decide) (by decide) 8 (by decide) (by decide)
  rw [a228,l228,h228,Nat.add_zero] at even228
  change A 23 8=4+A 22 9%10 at even228
  have rem229 : A 22 9%10+10=A 22 9 := by omega
  have step238 : A 23 8+6=A 22 9 := by omega
  have upper238 : A 23 8≤12 := by omega
  have low237 : L 23 7=(A 23 8+L 23 8)/10 :=
    r.low 23 (by decide) 7 (by decide) (by decide)
  rw [l237] at low237
  have lower238 : 9≤A 23 8 := by omega

  have high237 : H 23 7=(A 23 7+H 23 6)/10 :=
    r.high 23 (by decide) 7 (by decide) (by decide)
  have h237 : H 23 7=0 := by
    simpa only [a237,backward.high236] using high237
  have odd238 : A 24 8=(A 23 8+L 23 8)%10+(A 23 8+H 23 7)%10 :=
    r.odd 23 (by decide) (by decide) 8 (by decide) (by decide)
  rw [h237,Nat.add_zero] at odd238
  have low247 : L 24 7=(A 24 8+L 24 8)/10 :=
    r.low 24 (by decide) 7 (by decide) (by decide)
  have high247 : H 24 7=(A 24 7+H 24 6)/10 :=
    r.high 24 (by decide) 7 (by decide) (by decide)
  have h247 : H 24 7=1 := by
    simpa only [a247,backward.high246] using high247
  have even247 : A 25 7=(A 24 7+L 24 7)%10+(A 24 8+H 24 7)%10 :=
    r.even 24 (by decide) (by decide) 7 (by decide) (by decide)
  rw [a247,h247] at even247
  have low256 : L 25 6=(A 25 7+L 25 7)/10 :=
    r.low 25 (by decide) 6 (by decide) (by decide)
  rw [l256] at low256
  have high256 : H 25 6=(A 25 6+H 25 5)/10 :=
    r.high 25 (by decide) 6 (by decide) (by decide)
  have h256 : H 25 6=0 := by
    simpa only [a256,third.high255] using high256
  have odd257 : A 26 7=(A 25 7+L 25 7)%10+(A 25 7+H 25 6)%10 :=
    r.odd 25 (by decide) (by decide) 7 (by decide) (by decide)
  rw [h256,Nat.add_zero] at odd257
  have even266 : A 27 6=(A 26 6+L 26 6)%10+(A 26 7+H 26 6)%10 :=
    r.even 26 (by decide) (by decide) 6 (by decide) (by decide)
  rw [a266,l266,h266,Nat.add_zero] at even266
  change A 27 6=9+A 26 7%10 at even266
  have low275 : L 27 5=(A 27 6+L 27 6)/10 :=
    r.low 27 (by decide) 5 (by decide) (by decide)
  rw [l275] at low275
  have high275 : H 27 5=(A 27 5+H 27 4)/10 :=
    r.high 27 (by decide) 5 (by decide) (by decide)
  have h275 : H 27 5=1 := by
    rw [a275] at high275
    have bit := (r.bounds 27 (by decide) 4).2.2
    omega
  have odd276 : A 28 6=(A 27 6+L 27 6)%10+(A 27 6+H 27 5)%10 :=
    r.odd 27 (by decide) (by decide) 6 (by decide) (by decide)
  rw [h275] at odd276
  have low285 : L 28 5=(A 28 6+L 28 6)/10 :=
    r.low 28 (by decide) 5 (by decide) (by decide)
  have high285 : H 28 5=(A 28 5+H 28 4)/10 :=
    r.high 28 (by decide) 5 (by decide) (by decide)
  have h285 : H 28 5=1 := by
    rw [a285] at high285
    have bit := (r.bounds 28 (by decide) 4).2.2
    omega
  have even285 : A 29 5=(A 28 5+L 28 5)%10+(A 28 6+H 28 5)%10 :=
    r.even 28 (by decide) (by decide) 5 (by decide) (by decide)
  rw [a295,a285,h285] at even285

  have seventh := late_seventh_chain
    (A 23 8) (L 23 8) (A 24 8) (L 24 8) (L 24 7)
    (A 25 7) (L 25 7) (A 26 7) (A 27 6) (L 27 6)
    (A 28 6) (L 28 5) (L 28 6)
    lower238 upper238 bit238 bit248 bit247 bit257 bit276 bit285 bit286
    low237 odd238 low247 even247 low256 odd257 even266 low275 odd276 low285 even285
  obtain ⟨a238,l238,a248,l247,a257,l257,a267,a276,l276,a286,l285⟩ := seventh
  have a229 : A 22 9=18 := by omega
  have a219 : A 21 9=18 := by omega
  have l219 : L 21 9=1 := by omega
  have a2010 : A 20 10=18 := by omega
  have l209 : L 20 9=1 := by omega
  have a1910 : A 19 10=9 := by omega
  have l1910 : L 19 10=0 := by omega

  have upper258 := (r.bounds 25 (by decide) 8).1
  have bit258 := (r.bounds 25 (by decide) 8).2.1
  have bit267 := (r.bounds 26 (by decide) 7).2.1
  have bit268 := (r.bounds 26 (by decide) 8).2.1
  have bit277 := (r.bounds 27 (by decide) 7).2.1
  have bit287 := (r.bounds 28 (by decide) 7).2.1
  have high257 : H 25 7=(A 25 7+H 25 6)/10 :=
    r.high 25 (by decide) 7 (by decide) (by decide)
  have h257 : H 25 7=1 := by simpa only [a257,h256] using high257
  have high267 : H 26 7=(A 26 7+H 26 6)/10 :=
    r.high 26 (by decide) 7 (by decide) (by decide)
  have h267 : H 26 7=0 := by simpa only [a267,h266] using high267
  have high276 : H 27 6=(A 27 6+H 27 5)/10 :=
    r.high 27 (by decide) 6 (by decide) (by decide)
  have h276 : H 27 6=1 := by simpa only [a276,h275] using high276
  have high286 : H 28 6=(A 28 6+H 28 5)/10 :=
    r.high 28 (by decide) 6 (by decide) (by decide)
  have h286 : H 28 6=0 := by simpa only [a286,h285] using high286
  have low257 : L 25 7=(A 25 8+L 25 8)/10 :=
    r.low 25 (by decide) 7 (by decide) (by decide)
  rw [l257] at low257
  have odd258 : A 26 8=(A 25 8+L 25 8)%10+(A 25 8+H 25 7)%10 :=
    r.odd 25 (by decide) (by decide) 8 (by decide) (by decide)
  rw [h257] at odd258
  have low267 : L 26 7=(A 26 8+L 26 8)/10 :=
    r.low 26 (by decide) 7 (by decide) (by decide)
  have even267 : A 27 7=(A 26 7+L 26 7)%10+(A 26 8+H 26 7)%10 :=
    r.even 26 (by decide) (by decide) 7 (by decide) (by decide)
  have rem267 : (3+L 26 7)%10=3+L 26 7 := Nat.mod_eq_of_lt (by omega)
  rw [a267,h267,Nat.add_zero,rem267] at even267
  have low276 : L 27 6=(A 27 7+L 27 7)/10 :=
    r.low 27 (by decide) 6 (by decide) (by decide)
  rw [l276] at low276
  have odd277 : A 28 7=(A 27 7+L 27 7)%10+(A 27 7+H 27 6)%10 :=
    r.odd 27 (by decide) (by decide) 7 (by decide) (by decide)
  rw [h276] at odd277
  have low286 : L 28 6=(A 28 7+L 28 7)/10 :=
    r.low 28 (by decide) 6 (by decide) (by decide)
  have even286 : A 29 6=(A 28 6+L 28 6)%10+(A 28 7+H 28 6)%10 :=
    r.even 28 (by decide) (by decide) 6 (by decide) (by decide)
  have rem286 : (5+L 28 6)%10=5+L 28 6 := Nat.mod_eq_of_lt (by omega)
  rw [a296,a286,h286,Nat.add_zero,rem286] at even286
  have eighth := eighth_return_modes
    (A 25 8) (L 25 8) (A 26 8) (L 26 7) (L 26 8)
    (A 27 7) (L 27 7) (A 28 7) (L 28 6) (L 28 7)
    upper258 bit258 bit267 bit268 bit277 bit286 bit287
    low257 odd258 low267 even267 low276 odd277 low286 even286
  exact ⟨p,a1910,l1910,a2010,l209,a219,l219,a229,l228,
    a238,l238,a248,l247,a257,l257,a267,a276,l276,a286,l285,
    eighth.1,eighth.2.1,eighth.2.2.1,eighth.2.2.2.1,eighth.2.2.2.2⟩

theorem first228_m14_ninth_tail
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (low : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+12) (c-10))=0)
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (fourteen : normalizeCoefficient rotation
      (Fields.column (edge228 Q) (t+14) (c-11))=14) :
    let A : Nat → Nat → Nat := fun i d =>
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))
    let L : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      Query22C0LowModeResidueProfile.RetainedLowModeResidueProfile A L H ∧
      FourteenNinthTailProfile A L H := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r : Rules A L H := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    E laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  have profiles := first228_m14_temporal_selection
    Q hQ rotation t c hc heven ho values inlets low one fourteen
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    Query22C0LowModeResidueProfile.RetainedLowModeResidueProfile A L H ∧
    FourteenNinthTailProfile A L H
  exact ⟨profiles.1,profiles.2.1,fourteen_ninth_tail_core r profiles.2.2⟩


#print axioms UniformSixRelaxationProbe.Query22C0FourteenNinthTail.fourteen_ninth_tail_core
#print axioms UniformSixRelaxationProbe.Query22C0FourteenNinthTail.first228_m14_ninth_tail
end UniformSixRelaxationProbe.Query22C0FourteenNinthTail
