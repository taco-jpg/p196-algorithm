# Guarded backward certificates after all current carry rules

This is saved-edge analysis, not native acceptance or an all-width exclusion.
It makes zero new original outgoing-row queries. The original budget remains
20,000 recorded edges. Exactly 6,082 complete cached rows and their 17,670
deduplicated recorded edges are used; the separately partial row is excluded.

The source-only filters are both absorbing-pair polarities, the three-row
delay bound, the generalized seven-row bound (P delay at most four), the
current J/I/H high-zero implication, and both two-growing-row delay-sum
bounds. Their source commits and independent reviews are pinned in the
manifest. Original Agent107 equations were checked on every recorded edge;
no possible new coefficient or successor was queried.

## Required physical columns and physical centres

Rank zero is reserved for an absorbing pair that cannot complete its
physical carry meeting. A positive rank d rejects only when at least d MORE
physical columns are required. A local no-next-column contradiction and a
complete cached empty row have rank one. A known complete row inherits one
plus the largest certified child rank. Unknown outgoing rows never supply
a closure premise.

The exact late-width input is root cut >=23. A state at depth k is pruned
only when its rejection rank is <=23-k. In particular, a rank-one
contradiction at depth23 is retained as a possible terminal state.
All 8,478 finite rank certificates and every guarded edge are preserved.

| Saved family | Seeds | Rejected seeds | Unknown before23 | Mask7 unknown | At cut23 | Mask7 at cut23 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| (5,0) | 139 | 23 | 978 | 64 | 0 | 0 |
| (5,11) | 198 | 198 | 0 | 0 | 0 | 0 |
| (6,0) | 351 | 247 | 800 | 326 | 504 | 102 |

Only the already-known follower11 seed family closes. Neither follower-zero
family closes before unknown rows. Unknown-record counts distinguish arrival
depths; they are not independent original queries.

## Continuing graph and exact loop

The separate continuing graph removes no-next-column states at every vertex.
This is legitimate for directed cycles, whose vertices all require a next
column. It is NOT terminal-centre pruning. Its represented mask7 subgraphs
are acyclic: (5,0) has64 mask7 nodes, all unknown; (6,0) has295 mask7 nodes,
213 unknown, and366 retained mask7 edges. Complete reverse topological
orders are saved.

A mask2 two-edge cycle survives in (6,0), beginning at an existing depth19
seed. A nine-edge saved exit reaches an unknown mask7 state. Thus this
homogeneous ten-row relaxation admits open mask7 prefixes at depth28+2n
for every nonnegative n. Exact states and emitted coefficients are in
mask2_loop_open_mask7_exit.json. All fixed prefix and Route constraints
were consumed before the seed. The construction supplies no physical
centre, complete ordinary trajectory, extra S-to-R predecessor restriction,
or actual196 membership.

The loop shows why finite depth alone does not close this recorded relaxation.
The final unknown state remains open.

## Reproduction

analyze_guarded.mjs and analyze_cycles.mjs are pure saved-data functions.
verify_saved.mjs checks the original edge witnesses, backward proof ranks,
required-column guards, complete retained expansions and topological order.
load_and_verify.mjs reconstructs the split certificate and verifies it using
a supplied canonical complete-cache JSON. The original complete cache is
already durable at the commit named in manifest.json; its canonical sorted
digest is pinned, so its large bytes are not duplicated. guarded_seeds.json
contains the exact starting states.

No Lean/compiler/replay, branch/ref update or cap increase occurred.
The running follower11 packet is unchanged. Carry-source acceptance statuses
remain independent of this JavaScript evidence.
