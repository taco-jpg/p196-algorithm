# Verified tail substitution for the unresolved W23 construction

This continues the archived original UNKNOWN; it does not add new domain
coverage. Complete original input SHA256 remains
e710fd36dc159a7bfef6a29cc898fa206b2c01c0d8c0ba2c4452d5f74a3029fd.
The runner refuses to solve if that exact original input changes.

The original bounded5-bit QF_BV constructor remains unchanged. For each t:
X[t][22] becomes s_t. For each odd t, C[t][22] becomes scalarCarry(t).
These are the exact240/120 consequences of caps_scalar_tail 和
caps_odd_tail_carry at a351479a, whose compile, official replay 和
independent semantic review passed. C[t][22] is the normalization carry
after22 source coefficients, immediately before the final coefficient.
No even-phase carry is fixed. No column is deleted. No high exit,
physical output, source bound or239-to0 equation is removed.

Every original assertion is substituted and simplified. Literal true
assertions are omitted; all remaining assertions enter the new solver.
The original and reduced SMT2 inputs are both saved before checking.
SAT extraction applies the same substitution to every model variable
before the unchanged independent integer 和 whole-rooted-word validators.

The control is the existing identical-W20 field: T40, mask10, width3.
Its source coefficients are fixed to the known periodic field, then the
same substitution/model-restoration machinery must return SAT and satisfy
every original integer equation. This is only a functional control.

A solver-to-Lean equivalence theorem is still absent. A candidate needs
literal capsB checking and a complete raw q240-to-q243 return; solver
UNSAT alone is not a Lean exclusion theorem. The original all-time
P8UniversalPump endpoint remains unchanged. The necessary-tail result
does not permit peeling because even-phase low carries may disagree.

The only active numerical attempt reserved by this checkpoint is the
one reduced W23 formula. No scalar-start16 query or repeated retired
width11/16 computation is launched. Penultimate projection belongs to
route_audit; scalar gauge/dedup review belongs to orbit_research.
