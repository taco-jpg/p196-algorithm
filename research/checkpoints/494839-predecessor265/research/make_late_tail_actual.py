from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
prior=ROOT.parent/'checkpoint263/source/P196/W20ScalarT240/Terminal9FourTenProfileActual.lean'
old=prior.read_text()
assert hashlib.sha256(old.encode()).hexdigest()=='a6128a80382313e3dce9e6d91e27affe26b023135062d34e76e877e4677f5fa3'
helpers=old[old.index('private theorem take_getD'):old.index('\n\nprivate theorem two_cuts')]
a=helpers.index('private theorem getD_bound');b=helpers.index('private theorem actual_edge')
helpers=helpers[:a]+helpers[b:]
forward=old[old.index('  obtain ⟨a,aa,e9⟩'):old.index('  have val11_0')]
source='''import P196.W20ScalarT240.Terminal9FourTenLateTailAlgebra
import P196.W20ScalarT240.Terminal9FourTenProfileActual
import P196.W20ScalarT240.Terminal17ThreeFutureActual
import P196.W20ScalarT240.MovingColumnDualTrap
import P196.W20ScalarT240.Terminal5ThirteenNineCarryActual

namespace W20ScalarT240.Terminal9FourTenLateTail
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal9FourTenProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

'''+helpers+'''
theorem caps_phase9_5121410_eleven_fifteen_late_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (p : Nat) (hp : p=11 ∨ p=15)
    (hentry : (rows.getD (base+9) []).take 5=[5,12,14,10,p]) :
    TailRows ((rows.getD (base+16) []).take 4)
      ((rows.getD (base+17) []).take 3)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3) := by
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have pbound : p≤18 := by omega
  let P : Fin 19 := ⟨p,by omega⟩
'''+forward+'''
  have prior := caps_phase9_5121410_fifth_profile width rows hc base hb hw p hentry
  have sel : (P.val=11 ∧ a.val=0) ∨ (P.val=15 ∧ a.val=1) := by
    change (p=11 ∧ a.val=0) ∨ (p=15 ∧ a.val=1)
    rw [←aa] at prior
    unfold TenResult at prior
    rcases hp with hp | hp
    · exact Or.inl ⟨hp,by omega⟩
    · exact Or.inr ⟨hp,by omega⟩
  let v : Nat := 9+4*c.val+2*e.val+g.val
  have shape := columns_certificate P a b c d e f g h sel
  change row16 P a b c d e f g=[17,11,14,v] ∧
    row17 P a b c d e f g h=[10,7,tailThird v h.val] at shape
  have actual16 : (rows.getD (base+16) []).take 4=[17,11,14,v] :=
    q16.trans shape.1
  have actual17 : (rows.getD (base+17) []).take 3=[10,7,tailThird v h.val] :=
    q17.trans shape.2
  have profile := Terminal17ThreeFuture.caps_phase17_seven_third_profile
    width rows hc base hb hw3 (tailThird v h.val) actual17
  rw [←ia] at profile
  have noNine : ¬(v=9 ∧ h.val=0 ∧ i.val=0) := by
    intro triple
    rcases triple with ⟨hv,hh,hi⟩
    have before : base+16-1=base+15 := by omega
    have mod15 : (base+15+1)%240=base+16 := by
      rw [Nat.mod_eq_of_lt (by omega)]
    have mod16 : (base+16+1)%240=base+17 := by
      rw [Nat.mod_eq_of_lt (by omega)]
    have edgeA : edgeB width (base+16-1) (rows.getD (base+15) [])
        (rows.getD (base+16) [])=true := by
      simpa only [before,mod15] using
        actual_edge width rows hc (base+15) (by omega)
    have edgeB' : edgeB width (base+16) (rows.getD (base+16) [])
        (rows.getD (base+17) [])=true := by
      simpa only [mod16] using actual_edge width rows hc (base+16) (by omega)
    have clockA : clock (base+16-1)=0 := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have advanceA : advance (base+16-1)≠1 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have clockB : clock (base+16)=1 := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have advanceB : advance (base+16)=1 := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have lowB : lowCarryAt (rows.getD (base+16) [])
        (leftLow (base+16) (cut (base+16))) 4=1 := by
      change (norm ((rows.getD (base+16) []).take 4)
        (leftLow (base+16) (cut (base+16)))).2=1
      rw [actual16,hv]
      rcases hb with rfl | rfl | rfl <;> rfl
    have highB : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 4=0 :=
      ha.symm.trans hh
    have highC : highCarryAt (rows.getD (base+17) [])
        (scalarCarry ((base+16+1)%240)) (4-1)=0 := by
      simpa only [mod16] using ia.symm.trans hi
    have value : (rows.getD (base+16) []).getD 3 0=v := by
      have eq := congrArg (fun q : List Nat => q.getD 3 0) actual16
      dsimp only at eq
      rw [take_getD _ 4 3 (by decide)] at eq
      exact eq
    have len16 := (caps_head_data width rows hc (base+16) (by omega)).source_length
    have prev : highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) (4-1)=9 := by
      rw [highDigitAt_eq _ _ 3 (by rw [len16]; omega),value,highB,hv]
      rfl
    exact MovingColumnDualTrap.moving_no_dual_trap width (base+16)
      (rows.getD (base+15) []) (rows.getD (base+16) []) (rows.getD (base+17) [])
      edgeA edgeB' clockA advanceA clockB advanceB 4 (by decide) (by omega)
      lowB highB highC prev
  have result := tail_certificate c e g h i profile noNine
  change TailRows [17,11,14,v] [10,7,tailThird v h.val] i.val at result
  rw [actual16,actual17,←ia]
  exact result

theorem caps_phase5_71039139_late_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,13,9]) :
    TailRows ((rows.getD (base+16) []).take 4)
      ((rows.getD (base+17) []).take 3)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3) := by
  obtain ⟨_c5,_c7,_c9,_q8,q9⟩ :=
    Terminal5ThirteenNineCarry.caps_phase5_71039139_actual_profile
      width rows hc base hb hw hentry
  exact caps_phase9_5121410_eleven_fifteen_late_rows
    width rows hc base hb (by omega) 11 (Or.inl rfl) q9

#print axioms caps_phase9_5121410_eleven_fifteen_late_rows
#print axioms caps_phase5_71039139_late_rows
end W20ScalarT240.Terminal9FourTenLateTail
'''
p=ROOT/'source/P196/W20ScalarT240/Terminal9FourTenLateTailActual.lean'
assert not p.exists(),'Do not overwrite a sealed source.'
p.write_text(source)
b=p.read_bytes();print(json.dumps({'name':p.name,'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}))
