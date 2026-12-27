# Growing [5,12,10,13] saturation — source-only proof

Use the existing full7 fourth-bound theorem once and retain its entire bound and incoming cover. The supplied overflow1 excludes the nongrowing arm. The growing cover gives p2=3+9H2 and low3=H2, where H2=carry p (L−2) and H3=carry p (L−3) are bits.

The existing folded delay and overflow emission equations give
13=(p3+low3) mod10 + (p2+H3) mod10.
The first residue is at most9. If H2=1, then p2=12 and the second residue is at most3, a contradiction. Therefore H2=low3=0 and p2=3. The second residue is now 3+H3, so equality13 forces the first residue9 and H3=1.

Admissibility bounds p3≤18. Since low3=0, p3 mod10=9 forces p3=9. The low transition then gives low4=0. The reflected transition H3=(p3+H4)/10, together with H3=1, p3=9 and the bit bound H4≤1, forces H4=1.

The complete retained predecessor profile is [14,7+9A,3,9], low ports [1,A,0,0], reflected ports [A,0,1,1], where A is the same carry p (L−1) already in the cover. The physical full10 wrapper uses the identical supplied edge, derives the target width from overflow, maps columns0–3, and retains every caller premise.

This specializes the surviving B=0 oldest profile in the q9 refinement. It is a necessary incoming profile, not an actual occurrence claim or a solution of P196. The new full9/full10 sources and audits have not yet been run in Lean.
