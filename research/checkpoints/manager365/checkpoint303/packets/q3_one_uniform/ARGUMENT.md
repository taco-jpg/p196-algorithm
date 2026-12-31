# Uniform eleven-copy physical histories

Status: SOURCE_ONLY_UNCOMPILED. This is a complete source-level construction, with no Lean invocation, official replay, provider proof, new parameter instance, or word search.

## Exact endpoint

The selected module is `P196.Direct196Nongrowth.TwoEntryElevenBlockPhysicalFamily`, source `a161cf9d18d1c461b0d4ce29e6f8c4766cf61cdf`. Its public endpoint is:

```lean
theorem complete_residue_tiled_history (k : Nat) :
    CompleteResidueTiledHistory k
```

The only input is the arbitrary natural parameter `k`. The endpoint does not assume a carry reset, reflection property, guard, modular residue, width condition, or physical map. Those are derived inside the source.

For every row, use its unchanged frozen coefficient function `f`, extended by zero beyond its old width, and define `tiled f i = f (i % 24)`. The finite word consists of `11*(k+1)` copies, with the last zero gap omitted where appropriate. Define `t = 11*k+10`.

| Row | Old width | New width | Terminal carry |
| --- | ---: | --- | ---: |
| A | 21 | L = 24t+21 = 264k+261 | 1 |
| rho | 22 | W = L+1 | 0 |
| u | 22 | W | 0 |
| v | 22 | W | 0 |
| q | 22 | W | 1 |
| h | 23 | P = L+2 | 0 |
| p | 23 | P | 0 |
| g | 23 | P | 1 |
| R | 24 | X = L+3 | 0 |
| S | 24 | X | 0 |

The nine complete transitions are A→rho growing, rho→u nongrowing, u→v nongrowing, v→q nongrowing, q→h growing, h→p nongrowing, p→g nongrowing, g→R growing, R→S nongrowing. Every map is quantified over the full actual output width.

## Carry resets, reflection, endpoints

The original ten rows are copied literally from the frozen `complete_binary_flux_control` theorem. The source extracts their actual admissibility, terminal carries, complete maps, full S-low result, old ancestry ports, before-band record, exit, 和 first return.

Each period reset `carry f 24 = 0` is proved. For shorter rows, the real terminal bit is followed by their actual zero-support gap. For width24 rows, the original terminal is already zero. No new reset hypothesis enters the final endpoint.

The uniform carry theorem is

```lean
carry (tiled f) i = carry f (i % 24)
```

proved by induction on the arbitrary index. The branch crossing residue23 uses the derived reset.

Reflection is governed by the exact finite width:

```lean
(i % 24 + ((24*t+L)-1-i) % 24) % 24 = (L-1) % 24
```

The proof separates actual support from the zero gap. It transfers the old symmetry inside support, proves both mirrored coefficients zero inside the gap, 和 handles self-reflected centers. The growing-map proof separately retains the appended terminal-one digit; it does not replace an endpoint with an interior formula.

The generic map lemmas use complete residue-pair equations derived from the old full maps. Their temporary table hypotheses are discharged by the frozen map, zero support, true carry reset, 和 appended endpoint. No table or periodicity hypothesis is added to `complete_residue_tiled_history`.

## Full SourceGuard

The source first proves all ten admissible words, all ten real terminal carries, all nine complete maps, 和 every S coefficient at most9. It then derives `SourceGuard (g k) (P k)` at every index below P+1 from the true g→R→S maps, the actual R carries, R symmetry, 和 the accepted `image_small_iff` equivalence. The index0 和 indexP endpoints remain in this quantification.

The complete `ThreeNongrowingHistory` 和 `SameGrowingCoupledContext` are retained. The fixed older port contracts `Growing1018Ports`, `Forced11922Ports`, `ThreeZeroNinePorts`, 和 `SixZeroEighteenPorts` are transported using the same global word functions 和 widths.

## True centers

Let c = 132k+130. The widths are L=2c+1, W=2c+2, P=2c+3, X=2c+4. The source proves each exact center or central pair, with both parameter-parity cases.

| Row | k even | k odd |
| --- | --- | --- |
| A, at c | 18 | 0 |
| rho, at c/c+1 | 14/14 | 0/0 |
| u, at c/c+1 | 9/9 | 0/0 |
| v, at c/c+1 | 0/0 | 0/0 |
| q, at c/c+1 | 1/1 | 0/0 |
| h, at c+1 | 2 | 0 |
| p, at c+1 | 4 | 0 |
| g, at c+1 | 10 | 0 |
| R, at c+1/c+2 | 1/1 | 4/4 |
| S, at c+1/c+2 | 2/2 | 8/8 |

No odd-width modular argument is applied to the even-width rows.

## Oldest residue 和 one canonical history

Since 10^24 is1 modulo11, the source proves a uniform positional-value identity:

```lean
value (tiled f) (24*t+L) % 11 =
  (t * (value f 24 % 11) + value f L % 11) % 11
```

For A, both base residues are5. The factor t+1 = 11*(k+1) makes the oldest paired coefficient value zero modulo11.

The accepted `valid_word_realizable` theorem supplies one positive canonical decimal seed for this complete A word. Since L is odd, `step_mod_of_dvd99` joins the paired value to twice that SAME seed modulo11, proving seed residue0.

The subsequent digits are derived by repeated `representation_next`, always on `orbit n s` for that one seed n. This is not a collection of independent row realizations. The source proves the exact canonical width 和 paired-coefficient function at every relative stage0 through9.

Each of those ten rows has an explicit odd paired coefficient, so none is a palindrome. The full final S-low result then proves a palindrome at relative stage10. Thus the source-level family has first relative palindrome10.

## Same exit 和 surviving return

Every parameter retains q[0..4]=[12,1,17,1,17]. The actual growing/coupled nine-band record is proved for every 3≤i<5. The source proves the complete growing coupled low exit at5 和 the first subsequent g-carry return at6. The latter retains all no-earlier-return fields. The return is strictly interior for every parameter.

The source also retains g6=18, g7=9, g8=9, g9=11. All forward 和 reflected bits come from the same full coefficient words 和 actual carry recurrence.

## Width compatibility 和 exact remaining gap

The oldest width is odd 和 at least261, hence at least28. At the hypothetical oldest age 2L−2, both numeric width inequalities hold at all ten displayed relative stages, 和 the age is at least100. This is arithmetic compatibility only. It does not identify that clock with the actual orbit196.

The family supplies the requested physical necessary conditions: oldest residue0, width≥28, full admissibility, true centers, all nine maps, full SourceGuard, same entry, same before-band/exit, 和 a surviving least return. Therefore those conditions alone cannot prove the proposed raw exclusion if the source is verified.

The remaining seed-specific requirement is equality with the actual 196 orbit at the supplied absolute clock. No such equality, FwdW3 membership, exhaustive Original7 instance, or additional actual-orbit invariant is proved. Those missing hypotheses may still exclude this family. No surviving Original7 branch or P196 conjecture is closed by this construction.

## Verification scope

The public audit contains50 queries/61 ordered arguments. The imported audit contains67 queries/325 effective ordered arguments, including exact function types 和 both defining equations for carry, value, 和 orbit. The combined audit is117/386, with74 complete definition bodies 和6 recursive defining equations. All117 axiom commands remain unexecuted.

The author executed510 JS text, source-identity, declaration, full-body, argument-order, owner-span, count, 和 scope checks. They are not Lean elaboration, kernel replay, or independent mathematical review.

The previous incomplete source, the initial whitespace-sensitive observer failures, the adjacent-instance extraction correction, the display-only body-count correction, 和 the additive recursive-type audit refinement are retained. None is classified as a compiler event. The rejected constant-stock insertion remains historical; no further candidate search was performed.
