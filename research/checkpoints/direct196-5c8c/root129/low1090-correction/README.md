# Low1090 scanner correction

The original packet 1ddc1fccca90e968860d2928429c0f60d9a6cc05 is preserved unchanged and is now qualified as FAILED_DIAGNOSTIC_INCOMPLETE_G_SUPERSET. Root identified that the additional p===1 growing guard excluded the legal local source [9,9,10], upper carries [1,1,0] and [1,1,1], lower carries [0,0,0], emitting [10,9,0]. The old acyclic-exclusion inference is withdrawn.

The corrected program removes only those seven bytes. Every complete new row is in actual_profiles.json. Ten executed JavaScript checks pass, including both omitted profiles, exact inverse, and retention of all old rows. Low1090ScannerCounterexample.lean.txt states the original arithmetic equations as a closed finite theorem using decide. It is source-only and has not been run by Lean; it makes no actual196 occurrence claim.

Run node reproduce.mjs to reproduce the corrected scalar enumeration and finite text checks. No compiler, checker, native provider proof, restoration, accepted certificate replay, or late-threshold change is performed. Existing accepted4194 membership remains a separate task.
