# X07 five-addition return
- **LEAN-VERIFIED:** for every h >= 5, S^5((10^h-1)(9*10^(h-1)-52)) = (10^(h+1)-1)*11*10^(h-1), where S uses ordinary canonical decimal reversal.
- Every state at times 0 through 5 is nonpalindromic, uniformly in h.
- **PAPER PROOF:** no earlier state of this family is guarded at any larger exponent.
- This publishes the completed December 21 checkpoint; it does not repeat the discovery search.
- Endpoint: the previously known three-addition landing family. No infinite decimal orbit or conjecture resolution is claimed.
- Proof: `lean/P196/Dynamics/RepunitQuotients/FiveStepReturn/Basic.lean`; registry: `lean/registry.d/dynamics/repunit-quotients/five-step-return/RepunitQuotientFiveStepReturn.json`.
- Report: `reports/dynamics/repunit-quotients/five-addition-return.md`.
- Independent symbolic check: `python3 calculation/bands/complementary-piston/five-return/five_bridge_symbolic.py`.
