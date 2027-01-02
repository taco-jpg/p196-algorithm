# Complement-block wrap relay

Let a_i be an even-length bit tape in low-to-high order, a_0=0, a_(k-1-i)=1-a_i, with at least one falling transition. Use decimal block 89 for bit0 and 10 for bit1, leading block therefore10. The actual five-clock calendar is GFFFG (growth, three flats, growth), all six integers nonpalindromic. The exact digit formulas and the true terminal are included in `relay.js`; its literal replay covers 120 arbitrary such tapes, 600 original transitions, and 720 safe rows. The formulas follow by the displayed local raw digit sums and carry identities for every parameter, not by extending the sample horizon.

If j is the initial zero-run length, the final low-to-high two-digit blocks are

    94, 99^(j−1), (99(1−a_i))_{i=j..k−j−1}, 89, 99^(j−1), 15.

Thus the growing width changes the block reflection axis. It creates a real extreme-block tape, not a stationary original wrap tape. Monotonic bit tapes (only one rising transition) instead hit a palindrome in the fourth row, and are excluded.

The exact `t18-shadow-gate.js` explores all physical inward carry choices for the specific calendar 100010100100011000 and source first two folded blocks [10,8],[8,10] (j=1). It checks the necessary target strict G-shadow pair alphabet [1,8]/[8,1], including both high/low aliases. There are 128 two-column paths and zero four-column paths for either target second block. This refutes that one proposed return before imposing any terminal restrictions. It is not a general return obstruction.

No regenerative closure, all-time seed, or Lean proof is claimed by this checkpoint.
