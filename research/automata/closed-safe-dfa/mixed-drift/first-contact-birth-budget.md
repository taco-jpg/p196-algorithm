# Mixed-drift first contact: exact residue synchronization and stronger birth budget

Status: conditional paper proof, original decimal dynamics and original DFA predicates. No universal no-finite-DFA theorem or Lychrel conclusion. No native Lean compiler available in this regular Chat execution. The Lean sketch below is SOURCE_ONLY_UNCOMPILED. No temporary branch or active registry change.

## Exact dependencies and scope

- Original DFA: `lean/P196/Drafts/FiniteAutomata/MonitorVerification/DFA.lean`, blob e6c16b4b802a4c62fa379ae5d26257282489a55c. Original closure/safety/physical update: `lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Core.lean`.
- Actual recurrent macro analytic packet, recovered exact Git blob d40e2717bf96b9b96c8f439e6f2b8e2564519515. Its assumptions of literal LowBound and cofinal actual old opposite-nine histories remain conditional; no Lean replay of that extraction.
- GenericNearFull18Past, exact source recovered as blob 22143de18654bdf109e3e10204a1e820c3ec5075, especially birth_inside_history and nearfull18_history_low, with its actual imported matched_nine_one_column_cap. The strict verification status is supplied by the research handoff, not independently replayed here.
- FixedResetTailHistory exact source blob 7275c5483f3f78226b6f387291c463b9f2c00e8c; FixedGapPump exact source blob 92ac40192f106a9517d3f2bc44ee5b970af6da79.
- MarkedStockElasticity, `reports/research/MarkedStockElasticity/README.md`, blob 332902cd142271bc44eec8ecf5bf7d2c5090eb0f, exact all-positive exponent evolution before tag depletion.
- NearFull18BirthBudget short identifier 0c18419e was supplied with inequality G+1<a OR G+1<2d. Full source was not retrievable by the short blob ID, so the sharpening below is independently derived from the recovered GenericNearFull18Past source, with G explicitly defined.

## 1. Stronger exact birth budget

Let a genuine final even row have width W, a raw18 span starting at a of length n>=3 and right deficit d=W/2-(a+n). Let its genuine matched00-nine ancestor at time s have width V, start b, length k>=n, with exact ancestry b+W=a+V and b+k=a+n. Define G=W-V. These are precisely the identities in birth_inside_history.

If a<=G+1 and 2d<=G+2, then b<=1 and V<=2(b+k+1). Put e=min(b+k,floor(V/2)). Thus ceil(V/2)<=e+1. Clip the genuine matched-nine span to [b,e); its two entering zero carries are unchanged. The matched_nine_one_column_cap lemma supplies q_i<=9 for all b<=i<ceil(V/2). The only possible missing outer column is i=0 when b=1; its outgoing zero carry forces q_0<=9. Symmetry gives the full Low row. This works for either birth parity, including an ancestor spanning the real center.

Therefore absence of a full Low row forces **G+1<a OR G+2<2d**. The G+2 (rather than G+1) is justified by ceil(V/2)<=e+1. This claim uses G from the exact matched-nine ancestor, not from an unrelated macro clock. The quantities a-G=b and 2d-G=V-2(b+k) are birth geometry; elapsed growth of an inherited 18 span does not itself improve it.

If the final word is accepted under the original Closed/Safe predicates and the matched-nine ancestor is INSIDE the supplied accepted genuine forward history, the above contradiction is to Safe at the ancestor. Acceptance of the final word alone does NOT imply backwards acceptance.

## 2. Isolated physical contact does not imply a productive reset

For every m>=1,n>=2, the original even folded word
  [1] ++ 9^m ++ 18^n ++ [0]; none
has actual flat successor
  [3] ++ 9^m ++ [17] ++ 18^(n-2) ++ [17,1]; none.
For n=1 its successor is
  [3] ++ 9^m ++ [16,1]; none.
Proof: the outer 1 resets the reflected carry to zero, so overflow=0. The 9 stock has low0/high1. The two 18 boundary inputs see one zero incoming carry and one one carry for n>=2, so each emits 17; internal columns see two ones and emit 18. For n=1 both zero boundary inputs coincide and emit 16. The outer 1 emits 3; the terminal pair of zero coefficients emits 1. All rows are admissible. At n=1 or n=2 the 18 tag physically disappears, but the surviving 9 stock remains opposite (the inner 16 or 17 forces high1). Neither source nor successor is original BadWord. This is an exact all-m contact counterexample to the local implication '18 depletion forces matched00/Low', NOT a counterexample to a global actual-cofinal macro theorem and NOT an actual196 orbit assertion.

## 3. Synchronize all nonpositive slots; exact DFA residue cover

Assume the analytic macro supplies a fixed phase template with r positive stock lengths, period T, actual center, fixed collars, drift vector delta in Z^r, and a uniform guard B0 such that all initial lengths >=B0 realize the full physical macro, output lengths n_i+delta_i, same control. The template has cofinal simultaneous literal196 occurrences. Assume a finite original Closed/Safe M accepting the actual seed.

For N states let P=lcm(1,...,N), B=max(B0,N,1). For every letter x and arbitrary state u, the unary trajectory M.step(.,x)^n(u) has preperiod <N and cycle length dividing P. Therefore for n,n'>=N and n congruent n' mod P, the resulting state agrees for *every* u. Independent substitution in every stock preserves whole-word acceptance, including the original optional center, by DFA.run_append. Choose an accepted literal template occurrence with all lengths >=B; let rho_i be its length residues mod P.

Let S={i:delta_i<=0} and J={i:delta_i>0}. Both negative drift and positive sink exist under the macro hypotheses. Fix k0 mod P; for every i in S choose r_i>=B with r_i congruent rho_i+k0*delta_i mod P. For j in J choose s_j>=B congruent rho_j mod P. For k>=0 congruent k0 mod P, initialize
  x_i(k)=r_i-k*delta_i (i in S);
  x_j(k)=s_j (j in J).
All x_i(k)>=B and their residues match rho. Hence every such initial word is accepted and Ready. For each of k protected macro laps, every starting length is >=B, since nonpositive coordinates monotonically decrease to r_i and positive coordinates increase. Exact physical macro recurrence and Closed give an accepted genuine history to
  y_i(k)=r_i (i in S);
  y_j(k)=s_j+k*delta_j (j in J).
Thus ALL nonpositive stocks can be made fixed finite simultaneously, while ALL positive stocks become arbitrarily large, preserving original acceptance, actual phase, carries and center up to this epoch. No guessed cap alignment; no DFA cross-word splicing.

At the epoch, treat the entire finite word between positive tags (including all r_i) as fixed collars. For any finite H, choose k large so y_j(k)>2H for all j in J. The exact MarkedStockElasticity recurrence then gives one common genuine physical H-clock marked template, including true center and physical overflow. Every positive tag remains nonempty; all nonpositive tags may genuinely deplete, overlap, or merge. A representative with every positive exponent >2H has identical BadWord truth values through H, because the fixed output words, surviving tag letters, first coefficient, and true center determine BadWord. The representative itself need not be accepted; the matching genuine accepted y(k) is.

Consequently an exact sufficient all-N condition is:

For every P>=1 and every residue vector rho occurring in a simultaneous cofinal literal macro template (or more strongly every rho), some k0 modulo P and admissible finite r_i>=max(B0,P,1) for i in S satisfying r_i=rho_i+k0*delta_i mod P have a finite H and a genuine H-clock trajectory of that contact template with every positive tag initialized >2H, reaching original BadWord (for example by the matched00 birth-cap test in section 1).

Using P=lcm(1,...,N)>=N makes the guard stated here sufficient. It is also sufficient to prove the criterion only for these P. If the chosen trajectory reaches a full-Low ancestor, verify that the ancestor belongs to the accepted forward history, not a backward reconstruction outside it.

This reduces the contact step to a residue-cover question on the *nonpositive* coordinates; simultaneous cofinal positive sinks are eliminated as finite search parameters. It is not a proof that the cover holds. A single bad residue, a single finite experiment, or a contact that fails to reach Bad cannot resolve the all-N goal. No bounded strict-Low premise is transferred to pumped words.

## 4. Source-only Lean sketch of the strengthened arithmetic/physical birth consumer

The code uses the exact imports/names in the retrieved GenericNearFull18Past source. It was not compiled; no verified status is claimed. It does not replace any original definitions.

```lean
import GenericNearFull18Past

namespace P196.FirstContactBudget
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open P196.Raw18BirthAncestry (Matched9)
open P196.Near18FullLowCap (matched_nine_one_column_cap)
open P196.OppositeNineGuardFlips (NineSpan)
set_option autoImplicit false

theorem matched9_caps_low (q : Nat → Nat) (V b k : Nat)
    (ha : Admissible V q) (hk : 3 ≤ k) (hb : b ≤ 1)
    (hCap : (V+1)/2 ≤ b+k+1) (hM : Matched9 q V b k) :
    ∀ i, i < V → q i ≤ 9 := by
  obtain ⟨⟨hRawFit,hRaw⟩,hl,hh⟩ := hM
  let e := min (b+k) (V/2)
  have hFit : e ≤ V/2 := Nat.min_le_right _ _
  have hB : b ≤ e := by
    dsimp [e]
    apply Nat.le_min.mpr
    omega
  have hE : e ≤ b+k := Nat.min_le_left _ _
  have hCap' : (V+1)/2 ≤ e+1 := by
    dsimp [e]
    by_cases he : b+k ≤ V/2
    · rw [Nat.min_eq_left he]
      omega
    · rw [Nat.min_eq_right (by omega : V/2 ≤ b+k)]
      omega
  have hSpan : NineSpan q b e := by
    intro i hi hI
    have hz := hRaw (i-b) (by omega)
    rwa [Nat.add_sub_of_le hi] at hz
  have hS := matched_nine_one_column_cap q V b e ha
    ⟨hB,hFit⟩ hSpan hl hh hCap'
  have hHalf : ∀ i, i < (V+1)/2 → q i ≤ 9 := by
    intro i hi
    by_cases h : b ≤ i
    · exact hS.2 i h hi
    · have he : b = 1 := by omega
      have hi' : i = 0 := by omega
      rw [he] at hl
      change (q 0 + carry q 0)/10 = 0 at hl
      rw [hi']
      omega
  intro i hi
  by_cases he : i < (V+1)/2
  · exact hHalf i he
  · rw [ha.2.2.2.1 i hi]
    exact hHalf (V-1-i) (by omega)

theorem strengthened_birth_budget (q : Nat → Nat)
    (V W a n d b k G : Nat)
    (ha : Admissible V q) (hk : 3 ≤ k)
    (hM : Matched9 q V b k)
    (hWidth : W = V+G) (hEven : W%2 = 0)
    (hLeft : b+G = a) (hEnd : b+k = a+n)
    (hDeficit : a+n+d = W/2)
    (hNoLow : ¬ (∀ i, i < V → q i ≤ 9)) :
    G+1 < a ∨ G+2 < 2*d := by
  by_contra h
  have hb : b ≤ 1 := by omega
  have hc : (V+1)/2 ≤ b+k+1 := by omega
  exact hNoLow (matched9_caps_low q V b k ha hk hb hc hM)

#print axioms matched9_caps_low
#print axioms strengthened_birth_budget
end P196.FirstContactBudget
```

Remaining mathematical gate: establish the residue-cover property for the actual extracted macro(s), via the exact post-contact finite collar trajectory. It remains possible that one or more positive 9 sinks retain opposite ports, or that surviving separated stocks block the near-full birth budget. No full theorem or original actual196 palindrome decision is asserted.
