# Odd middle before a decimal overflow hit

This isolated proof checkpoint is **pending verification**. It changes no active build input. P196 remains open.

The proposed joint_middle theorem takes a full CarryPartition.Profile q d (2*j+1), j at least two, and an admissible earlier row r whose physical next width and all active successor coefficients agree with q. It relates the central q pair to r and four actual carries, for either earlier width. This is a necessary cover. No realization or global exclusion is asserted.

The shared provider is the exact BinaryCore.profile_encodes from the checked BinaryCode module in PR #521. Its center field supplies the zero incoming bit. CarryPartition.column from PR #511 supplies the adjacent carry condition. The foundation is pinned at main 24312e308a8bac32b6d3105f1531c98e688690c3.

The original attempt failed to resolve the split import directory. The next compile reported missing preceding-column bounds, an unused argument, and a carry-index normalization problem. The candidate preserved here incorporates repairs and the newly published BinaryCore dependency. Compiler, replay and endpoint receipts will be added after retrieval from the shared host. The next target is the older nongrowing edge into the growing, center-five case.

The .lean.txt files are stored outside the active build. Restore their .lean suffix in an isolated directory with the provider objects matching verify.py. Run `python3 verify.py OddProfile` once. The import layout under P196 contains links to the same verified provider objects as imports/P196.
