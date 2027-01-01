# Independent root replay

Original source commit `cb468ee1d207f11d164e27eae056f1868767c0d1`, preserved as second parent. Three source files are byte-identical. Root matched the exact Git blob hashes. Python replay passed both 20,000-case checks (40,000 total, digits 1–8 and 0–9); C++ exact bounded graph replay returned roots=8991000 visited=8991000 cycles=0 max_new_path=6. This is a scoped bounded exploration plus an arithmetic resource criterion, not Lean verification or existence. The all-time bound and permanent residual inequality remain open.
