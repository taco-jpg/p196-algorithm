# Original strict GF subset simulation criterion

Exact source independently checked with Lean 4.19 strict compilation and official lean4checker. `simulation` and `mask_simulation_exists` use only propext, Classical.choice and Quot.sound as applicable. A nonempty sound mask with suitable selected-subset forward simulation proves actual DecimalLychrelExistence. This weakens exact full-image closure to sufficient chosen subimages, enabling sparse finite Boolean synthesis. No concrete certificate found yet.
