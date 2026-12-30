import P196.W20ScalarT240.Terminal9FourTenProfileCase0
import P196.W20ScalarT240.Terminal9FourTenProfileCase1
import P196.W20ScalarT240.Terminal9FourTenProfileCase2
import P196.W20ScalarT240.Terminal9FourTenProfileCase3
import P196.W20ScalarT240.Terminal9FourTenProfileCase4
import P196.W20ScalarT240.Terminal9FourTenProfileCase5
import P196.W20ScalarT240.Terminal9FourTenProfileCase6
import P196.W20ScalarT240.Terminal9FourTenProfileCase7
import P196.W20ScalarT240.Terminal9FourTenProfileCase8
import P196.W20ScalarT240.Terminal9FourTenProfileCase9
import P196.W20ScalarT240.Terminal9FourTenProfileCase10
import P196.W20ScalarT240.Terminal9FourTenProfileCase11
import P196.W20ScalarT240.Terminal9FourTenProfileCase12
import P196.W20ScalarT240.Terminal9FourTenProfileCase13
import P196.W20ScalarT240.Terminal9FourTenProfileCase14
import P196.W20ScalarT240.Terminal9FourTenProfileCase15
import P196.W20ScalarT240.Terminal9FourTenProfileCase16
import P196.W20ScalarT240.Terminal9FourTenProfileCase17
import P196.W20ScalarT240.Terminal9FourTenProfileCase18

namespace W20ScalarT240.Terminal9FourTenProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem ten_certificate (p : Fin 19) (a b c d e f g h i : Fin 2) :
    TenGate p a b c d e f g h i := by
  have hbound : p.val<19 := p.isLt
  have hp : p.val=0 ∨ p.val=1 ∨ p.val=2 ∨ p.val=3 ∨ p.val=4 ∨ p.val=5 ∨ p.val=6 ∨ p.val=7 ∨ p.val=8 ∨ p.val=9 ∨ p.val=10 ∨ p.val=11 ∨ p.val=12 ∨ p.val=13 ∨ p.val=14 ∨ p.val=15 ∨ p.val=16 ∨ p.val=17 ∨ p.val=18 := by omega
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · have eq : p=(0 : Fin 19) := Fin.ext hp
    subst p
    exact at_0 a b c d e f g h i
  · have eq : p=(1 : Fin 19) := Fin.ext hp
    subst p
    exact at_1 a b c d e f g h i
  · have eq : p=(2 : Fin 19) := Fin.ext hp
    subst p
    exact at_2 a b c d e f g h i
  · have eq : p=(3 : Fin 19) := Fin.ext hp
    subst p
    exact at_3 a b c d e f g h i
  · have eq : p=(4 : Fin 19) := Fin.ext hp
    subst p
    exact at_4 a b c d e f g h i
  · have eq : p=(5 : Fin 19) := Fin.ext hp
    subst p
    exact at_5 a b c d e f g h i
  · have eq : p=(6 : Fin 19) := Fin.ext hp
    subst p
    exact at_6 a b c d e f g h i
  · have eq : p=(7 : Fin 19) := Fin.ext hp
    subst p
    exact at_7 a b c d e f g h i
  · have eq : p=(8 : Fin 19) := Fin.ext hp
    subst p
    exact at_8 a b c d e f g h i
  · have eq : p=(9 : Fin 19) := Fin.ext hp
    subst p
    exact at_9 a b c d e f g h i
  · have eq : p=(10 : Fin 19) := Fin.ext hp
    subst p
    exact at_10 a b c d e f g h i
  · have eq : p=(11 : Fin 19) := Fin.ext hp
    subst p
    exact at_11 a b c d e f g h i
  · have eq : p=(12 : Fin 19) := Fin.ext hp
    subst p
    exact at_12 a b c d e f g h i
  · have eq : p=(13 : Fin 19) := Fin.ext hp
    subst p
    exact at_13 a b c d e f g h i
  · have eq : p=(14 : Fin 19) := Fin.ext hp
    subst p
    exact at_14 a b c d e f g h i
  · have eq : p=(15 : Fin 19) := Fin.ext hp
    subst p
    exact at_15 a b c d e f g h i
  · have eq : p=(16 : Fin 19) := Fin.ext hp
    subst p
    exact at_16 a b c d e f g h i
  · have eq : p=(17 : Fin 19) := Fin.ext hp
    subst p
    exact at_17 a b c d e f g h i
  · have eq : p=(18 : Fin 19) := Fin.ext hp
    subst p
    exact at_18 a b c d e f g h i

#print axioms ten_certificate
end W20ScalarT240.Terminal9FourTenProfile
