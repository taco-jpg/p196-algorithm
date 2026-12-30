import P196.SevenColumnCertificates.Prefix739.Rank739
import P196.SevenColumnCertificates.Prefix739.Initial.Initial739Base
namespace SevenColumn.Certificate739
open Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem initial_000 : ∀ i : Fin 100, checkInitial ranks 38 (initialWord (0 + i.val)) = true := by decide +kernel
theorem initial_001 : ∀ i : Fin 100, checkInitial ranks 38 (initialWord (100 + i.val)) = true := by decide +kernel
theorem initial_002 : ∀ i : Fin 100, checkInitial ranks 38 (initialWord (200 + i.val)) = true := by decide +kernel
theorem initial_003 : ∀ i : Fin 100, checkInitial ranks 38 (initialWord (300 + i.val)) = true := by decide +kernel
theorem initial_004 : ∀ i : Fin 100, checkInitial ranks 38 (initialWord (400 + i.val)) = true := by decide +kernel
theorem initial_005 : ∀ i : Fin 100, checkInitial ranks 38 (initialWord (500 + i.val)) = true := by decide +kernel
theorem initial_006 : ∀ i : Fin 100, checkInitial ranks 38 (initialWord (600 + i.val)) = true := by decide +kernel
theorem initial_007 : ∀ i : Fin 100, checkInitial ranks 38 (initialWord (700 + i.val)) = true := by decide +kernel
theorem initial_008 : ∀ i : Fin 100, checkInitial ranks 38 (initialWord (800 + i.val)) = true := by decide +kernel
theorem initial_009 : ∀ i : Fin 100, checkInitial ranks 38 (initialWord (900 + i.val)) = true := by decide +kernel
end SevenColumn.Certificate739
