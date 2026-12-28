-- Source fragment for the existing actual24 scope.
-- Not a new public theorem; no Lean compilation is claimed.
-- Parent 0064f64dfd62fc4dad62124bba6e6957c4c06c8d remains unchanged.
  have hNextRoom : 22+1<N := by omega
  have hNextMaps :
      nextColumns mm N (22+1)=kk (22+1) ∧
      nextColumns kk (N+1) (22+1)=jj (22+1) :=
    ⟨hMK 23 (by omega),hKJ 23 (by omega)⟩
