# UniformNineRun local-diagram proof repair

The fixed witness remains (u13,u14,q13,q14)=(4,7,9,0). The full LocalFourExitDiagram definition, all 84 original top-level groups, both generic point/run proofs, all three public types, metadata, full imported audit, imports, options, and axiom print requests are unchanged.

The original compiler reported failed Decidable synthesis for the entire nested conjunction at line473. The repair first constructs the same conjunction with exactly84 holes, then applies ordinary kernel-checked decide to each smaller unchanged closed group. No new assignment is searched, no arithmetic premise is weakened, and no global realization is added. No specific internal instance-search limit is inferred from the log.

The exact original failed source/log/result remain archived. This revision has only static checks so far; a fresh bounded local diagnostic still needs the native slot. Canonical acceptance remains pending.
