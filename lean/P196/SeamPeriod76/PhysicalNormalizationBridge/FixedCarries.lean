import P196.SeamPeriod76.PhysicalNormalizationBridge.NarrowedDomains

/-! The exact 26 carry premises of N76Projected.Rows.
These follow from the already checked OriginalFacts; no carry value is assumed.
The original narrowed-domain module remains unchanged. -/
namespace N76NarrowedWitness

structure FixedCarries (x : Nat → Int) : Prop where
  f3613 : x 3613 = 1
  f3668 : x 3668 = 1
  f3722 : x 3722 = 0
  f3777 : x 3777 = 0
  f3778 : x 3778 = 0
  f3888 : x 3888 = 1
  f4054 : x 4054 = 1
  f4109 : x 4109 = 1
  f4164 : x 4164 = 0
  f4219 : x 4219 = 0
  f4220 : x 4220 = 0
  f4275 : x 4275 = 1
  f4330 : x 4330 = 1
  f4384 : x 4384 = 0
  f4439 : x 4439 = 0
  f4440 : x 4440 = 0
  f4495 : x 4495 = 0
  f4550 : x 4550 = 0
  f4604 : x 4604 = 0
  f4659 : x 4659 = 0
  f4660 : x 4660 = 0
  f4715 : x 4715 = 1
  f4770 : x 4770 = 1
  f4825 : x 4825 = 0
  f4880 : x 4880 = 0
  f4881 : x 4881 = 0

theorem fixed_carries (x : Nat → Int) (h : OriginalFacts x) : FixedCarries x where
  f3613 := by
    have hb := h.carries 3613 (by decide)
    have hc := h.carries 3612 (by decide)
    have hr := h.r3437
    omega
  f3668 := by
    have hb := h.carries 3668 (by decide)
    have hc := h.carries 3669 (by decide)
    have hr := h.r3438
    omega
  f3722 := (fold395 x h).1
  f3777 := (fold395 x h).2.2.1
  f3778 := (fold395 x h).2.1
  f3888 := by
    have hb := h.carries 3888 (by decide)
    have hc := h.carries 3889 (by decide)
    have hr := h.r3769
    omega
  f4054 := by
    have hb := h.carries 4054 (by decide)
    have hc := h.carries 4053 (by decide)
    have hr := h.r4102
    omega
  f4109 := by
    have hb := h.carries 4109 (by decide)
    have hc := h.carries 4110 (by decide)
    have hr := h.r4103
    omega
  f4164 := (fold467 x h).1
  f4219 := (fold467 x h).2.2.1
  f4220 := (fold467 x h).2.1
  f4275 := by
    have hb := h.carries 4275 (by decide)
    have hc := h.carries 4274 (by decide)
    have hr := h.r4433
    omega
  f4330 := by
    have hb := h.carries 4330 (by decide)
    have hc := h.carries 4331 (by decide)
    have hr := h.r4434
    omega
  f4384 := (fold503 x h).1
  f4439 := (fold503 x h).2.2.1
  f4440 := (fold503 x h).2.1
  f4495 := by
    have hb := h.carries 4495 (by decide)
    have hc := h.carries 4494 (by decide)
    have hr := h.r4764
    omega
  f4550 := by
    have hb := h.carries 4550 (by decide)
    have hc := h.carries 4551 (by decide)
    have hr := h.r4765
    omega
  f4604 := (fold539 x h).1
  f4659 := (fold539 x h).2.2.1
  f4660 := (fold539 x h).2.1
  f4715 := by
    have hb := h.carries 4715 (by decide)
    have hc := h.carries 4714 (by decide)
    have hr := h.r5095
    omega
  f4770 := by
    have hb := h.carries 4770 (by decide)
    have hc := h.carries 4771 (by decide)
    have hr := h.r5096
    omega
  f4825 := (fold575 x h).1
  f4880 := (fold575 x h).2.2.1
  f4881 := (fold575 x h).2.1

#print axioms fixed_carries
end N76NarrowedWitness
