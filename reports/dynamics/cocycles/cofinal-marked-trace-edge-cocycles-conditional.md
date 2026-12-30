# Cofinal finite marked traces with signed edge cocycles

Status: **analytic conditional result; NOT Lean/kernel verified; NOT an original decimal infinite lift or a 196 result.** 2026-12-29.

## Interface to #610, #205, #254, #263

Fix K >= 2, threshold L0, a complete normalized marked initial control q0, and the original physical Step and terminal semantics. An exact depth-D marked trace is a finite sequence of normalized controls and edges, each edge carrying: signed K-vector drift; run identities/ancestry and maximality information; original carry/overflow and center/terminal width; guards; zero and merge behavior. These are records of an **entire actual matched window**, not freely concatenated individually legal edges. The trace truncation operation must preserve these records.

Write Real(t,w) for an original physical orbit window beginning at actual time t realizing the entire trace w, including all K genuine maximal slots and their genealogy. Define Cof(w) := for every T there exists t >= T with Real(t,w).

**Hypotheses.**
(H1) For each D, some complete depth-D trace w with Cof(w) exists.
(H2) The collection of normalized *complete* records has finitely many possible one-step extensions at every fixed prefix; equivalently the tree of admissible exact records is locally finite. A finite set of signed drift representatives per fixed source/control is sufficient only if all additional edge fields are also finite or functionally determined.
(H3) Real is prefix coherent: Real(t,w) implies Real(t,prefix_D(w)) for D <= length(w). The same window beginning at t witnesses the truncated trace. This requires a canonical ancestry/prefix convention, not horizon-dependent renaming.

**Theorem (cofinal trace branch).** There exists an infinite sequence w0 < w1 < ... of complete marked records with length(wD)=D, and Cof(wD) for every D. Thus for every D,T some t>=T is an actual original physical witness to wD. No infinite actual matched window, fixed actual starting time, or physical orbit with all these edge labels is inferred.

**Proof.** Let C_D be the cofinal depth-D records. Prefix coherence gives C_D a prefix-closed tree. By H1 it has nodes at every depth. By H2 it is locally finite. The root is unique and cofinal since it is a prefix of a cofinal node. König's infinity lemma yields an infinite path in the C_D tree. Importantly, the proof does NOT require every cofinal node to possess a cofinal child: dead-end cofinal nodes are permitted, and the branch is chosen from nodes with arbitrarily deep cofinal descendants. It also does NOT require horizon-D witnesses to be compatible with horizon-(D+1) witnesses.

## Edge cocycle and stock criterion

On the selected branch let delta(n) in Z^K be exact signed stock changes, and S(0)=0, S(n)=sum_{j<n} delta(j). For each coordinate i let h_i(n) be the required lower stock/guard value at vertex n **if** the complete normalized edge record determines such a lower bound independently of the initial stock. The initial stock x in N^K meets all vertex lower guards iff for all i:

    B_i := sup_{n>=0} (h_i(n)-S_i(n)) < infinity

and x_i >= max(0,B_i). Necessity follows from x_i+S_i(n)>=h_i(n). Sufficiency follows by choosing x_i at least the ceiling of B_i. If physical admissibility also has coupled, upper, congruence, center, terminal, zero/merge or width predicates, the coordinatewise floor is necessary but not by itself sufficient; one must establish an exact original physical local-lift lemma that these guards plus finite initial compatibility make every edge a genuine Step. This is not a rowwise normalized Step theorem.

In particular if h_i(n)>=L0 uniformly and inf_n S_i(n)=-infinity for some i, no finite physical initial stock works. Bounded delta(n) does not prevent this. The toy signed path delta(n)=-1 has every finite prefix feasible from sufficiently large initial stock but no infinite finite-stock lift. This is an **abstract obstruction**, not a certified original decimal P196 pattern or actual cofinal occurrence.

**Stronger sufficient original lift schema (not established here).** If each exact marked edge is valid for every physical instantiation satisfying the specified lower guards and fixed finite auxiliary compatibility checks; the recorded cumulative drift reproduces actual stocks and preserves all K maximal-run ancestry, carry, zero/merge, and terminal semantics; and all infinite-branch auxiliary checks pass, then the finite B_i condition supplies a literal infinite physical sequence from one initial stock vector. This is a conditional local-to-global induction, not a proof that the decimal system supplies such an edge schema.

## Exact remaining gap

The #610 finite-window cofinality supports a cofinal infinite **symbolic** branch under H2/H3. It does not force the cumulative stock floors B_i to be finite, nor show actual seed recurrence, safety, or Closed+Safe DFA. A further original arithmetic argument must prove lower bounded S_i(n)-h_i(n) on at least one cofinal branch, or exclude original-compatible cumulative-loss branches. #254's uniform downward-floor investigation remains distinct; #205's generic Nat-infinity compactification is not used here. #263 should check marker ancestry/prefix coherence.

Lean4.19.0: no compiled or kernel-replayed artifact produced in this report. No claims of sorry/admit/native_decide-free verification.
