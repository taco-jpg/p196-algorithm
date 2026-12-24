import P196.X07AdaptiveZeros.CoupledRankCertificate.Base1
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base2
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base3
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base4
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base5
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base6
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base7
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base8
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base9
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base10
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base11
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base12
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base13
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base14
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base15
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base16
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base17
import P196.X07AdaptiveZeros.CoupledRankCertificate.Base18
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local0
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local1
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local2
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local3
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local4
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local5
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local6
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local7
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local8
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local9
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local10
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local11
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local12
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local13
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local14
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local15
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local16
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local17
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local18
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local19
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local20
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local21
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local22
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local23
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local24
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local25
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local26
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local27
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local28
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local29
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local30
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local31
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local32
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local33
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local34
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local35
import P196.X07AdaptiveZeros.CoupledRankCertificate.Local36
import P196.X07AdaptiveZeros.CoupledRankSoundness

/-! Pending complete finite proof assembly; no computational oracle. -/
namespace X07AdaptiveZeros.CoupledRank

theorem base_checks : BaseChecks := by
  intro a p f t ha ha18 hp hf ht
  have hi : a∈List.range 19 := List.mem_range.mpr (by omega)
  simp only [List.range_succ,List.range_zero,List.mem_append,
    List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact base_slice_1 p f t hp hf ht
  · exact base_slice_2 p f t hp hf ht
  · exact base_slice_3 p f t hp hf ht
  · exact base_slice_4 p f t hp hf ht
  · exact base_slice_5 p f t hp hf ht
  · exact base_slice_6 p f t hp hf ht
  · exact base_slice_7 p f t hp hf ht
  · exact base_slice_8 p f t hp hf ht
  · exact base_slice_9 p f t hp hf ht
  · exact base_slice_10 p f t hp hf ht
  · exact base_slice_11 p f t hp hf ht
  · exact base_slice_12 p f t hp hf ht
  · exact base_slice_13 p f t hp hf ht
  · exact base_slice_14 p f t hp hf ht
  · exact base_slice_15 p f t hp hf ht
  · exact base_slice_16 p f t hp hf ht
  · exact base_slice_17 p f t hp hf ht
  · exact base_slice_18 p f t hp hf ht

theorem local_checks : LocalChecks := by
  intro i b v hi hb hv
  have h := (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 0 864 1761
      (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 0 432 864
        (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 0 192 432
          (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 0 96 192
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 0 48 96
              local_slice_0
              local_slice_1)
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 96 144 192
              local_slice_2
              local_slice_3))
          (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 192 288 432
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 192 240 288
              local_slice_4
              local_slice_5)
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 288 336 432
              local_slice_6
              (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 336 384 432
                local_slice_7
                local_slice_8))))
        (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 432 624 864
          (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 432 528 624
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 432 480 528
              local_slice_9
              local_slice_10)
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 528 576 624
              local_slice_11
              local_slice_12))
          (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 624 720 864
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 624 672 720
              local_slice_13
              local_slice_14)
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 720 768 864
              local_slice_15
              (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 768 816 864
                local_slice_16
                local_slice_17)))))
      (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 864 1296 1761
        (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 864 1056 1296
          (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 864 960 1056
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 864 912 960
              local_slice_18
              local_slice_19)
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 960 1008 1056
              local_slice_20
              local_slice_21))
          (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1056 1152 1296
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1056 1104 1152
              local_slice_22
              local_slice_23)
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1152 1200 1296
              local_slice_24
              (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1200 1248 1296
                local_slice_25
                local_slice_26))))
        (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1296 1536 1761
          (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1296 1392 1536
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1296 1344 1392
              local_slice_27
              local_slice_28)
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1392 1440 1536
              local_slice_29
              (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1440 1488 1536
                local_slice_30
                local_slice_31)))
          (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1536 1632 1761
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1536 1584 1632
              local_slice_32
              local_slice_33)
            (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1632 1680 1761
              local_slice_34
              (SevenColumn.Certificate.join_ranges (fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v) 1680 1728 1761
                local_slice_35
                local_slice_36))))))
  exact h i (Nat.zero_le i) hi b v hb hv

#print axioms base_checks
#print axioms local_checks
end X07AdaptiveZeros.CoupledRank
