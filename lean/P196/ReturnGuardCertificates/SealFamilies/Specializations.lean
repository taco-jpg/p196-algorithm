import P196.ReturnGuardCertificates.SealFamilies.Cycles
import P196.ReturnGuardCertificates.SealFamilies.CanonicalOutput
import P196.ReturnGuardCertificates.SealFamilies.Tables

/-! The complete literal source families, including n=0. -/

namespace PaperSealFamilies

open Agent120.Neutral

def seed11 (n : Nat) : Nat := val 11 (word (phase11 0) n)

theorem phase11_positive (n : Nat) (i : Fin 6) : 0<val 11 (word (phase11 i) n) :=
  word_positive 11 _ n (legal11 i)

theorem phase11_digits (n : Nat) (i : Fin 6) :
    digits 11 (val 11 (word (phase11 i) n))=word (phase11 i) n :=
  digits_val 11 (by decide) _ (word_canonical 11 _ n (legal11 i))

theorem return11 (n : Nat) : orbit 11 (seed11 n) 6=seed11 (n+1) :=
  cycle_return 11 6 (by decide) phase11 legal11 edges11 n

theorem orbit11 (n t : Nat) :
    orbit 11 (seed11 n) t=val 11 (word (phase11 ⟨t%6,Nat.mod_lt _ (by decide)⟩) (n+t/6)) :=
  cycle_exact_orbit 11 6 (by decide) phase11 legal11 edges11 n t

theorem orbit11_digits (n t : Nat) :
    digits 11 (orbit 11 (seed11 n) t)=word (phase11 ⟨t%6,Nat.mod_lt _ (by decide)⟩) (n+t/6) := by
  rw [orbit11,phase11_digits]

theorem lychrel11 (n : Nat) : Lychrel 11 (seed11 n) :=
  cycle_lychrel 11 6 (by decide) phase11 legal11 edges11
    (fun i=>⟨witness11 i,witnesses11 i⟩) n

theorem phase11_lychrel (n : Nat) (i : Fin 6) : Lychrel 11 (val 11 (word (phase11 i) n)) :=
  every_phase_lychrel 11 6 (by decide) phase11 legal11 edges11
    (fun i=>⟨witness11 i,witnesses11 i⟩) n i

def seed17 (n : Nat) : Nat := val 17 (word (phase17 0) n)

theorem phase17_positive (n : Nat) (i : Fin 6) : 0<val 17 (word (phase17 i) n) :=
  word_positive 17 _ n (legal17 i)

theorem phase17_digits (n : Nat) (i : Fin 6) :
    digits 17 (val 17 (word (phase17 i) n))=word (phase17 i) n :=
  digits_val 17 (by decide) _ (word_canonical 17 _ n (legal17 i))

theorem return17 (n : Nat) : orbit 17 (seed17 n) 6=seed17 (n+1) :=
  cycle_return 17 6 (by decide) phase17 legal17 edges17 n

theorem orbit17 (n t : Nat) :
    orbit 17 (seed17 n) t=val 17 (word (phase17 ⟨t%6,Nat.mod_lt _ (by decide)⟩) (n+t/6)) :=
  cycle_exact_orbit 17 6 (by decide) phase17 legal17 edges17 n t

theorem orbit17_digits (n t : Nat) :
    digits 17 (orbit 17 (seed17 n) t)=word (phase17 ⟨t%6,Nat.mod_lt _ (by decide)⟩) (n+t/6) := by
  rw [orbit17,phase17_digits]

theorem lychrel17 (n : Nat) : Lychrel 17 (seed17 n) :=
  cycle_lychrel 17 6 (by decide) phase17 legal17 edges17
    (fun i=>⟨witness17 i,witnesses17 i⟩) n

theorem phase17_lychrel (n : Nat) (i : Fin 6) : Lychrel 17 (val 17 (word (phase17 i) n)) :=
  every_phase_lychrel 17 6 (by decide) phase17 legal17 edges17
    (fun i=>⟨witness17 i,witnesses17 i⟩) n i

def seed26 (n : Nat) : Nat := val 26 (word (phase26 0) n)

theorem phase26_positive (n : Nat) (i : Fin 4) : 0<val 26 (word (phase26 i) n) :=
  word_positive 26 _ n (legal26 i)

theorem phase26_digits (n : Nat) (i : Fin 4) :
    digits 26 (val 26 (word (phase26 i) n))=word (phase26 i) n :=
  digits_val 26 (by decide) _ (word_canonical 26 _ n (legal26 i))

theorem return26 (n : Nat) : orbit 26 (seed26 n) 4=seed26 (n+1) :=
  cycle_return 26 4 (by decide) phase26 legal26 edges26 n

theorem orbit26 (n t : Nat) :
    orbit 26 (seed26 n) t=val 26 (word (phase26 ⟨t%4,Nat.mod_lt _ (by decide)⟩) (n+t/4)) :=
  cycle_exact_orbit 26 4 (by decide) phase26 legal26 edges26 n t

theorem orbit26_digits (n t : Nat) :
    digits 26 (orbit 26 (seed26 n) t)=word (phase26 ⟨t%4,Nat.mod_lt _ (by decide)⟩) (n+t/4) := by
  rw [orbit26,phase26_digits]

theorem lychrel26 (n : Nat) : Lychrel 26 (seed26 n) :=
  cycle_lychrel 26 4 (by decide) phase26 legal26 edges26
    (fun i=>⟨witness26 i,witnesses26 i⟩) n

theorem phase26_lychrel (n : Nat) (i : Fin 4) : Lychrel 26 (val 26 (word (phase26 i) n)) :=
  every_phase_lychrel 26 4 (by decide) phase26 legal26 edges26
    (fun i=>⟨witness26 i,witnesses26 i⟩) n i

end PaperSealFamilies
