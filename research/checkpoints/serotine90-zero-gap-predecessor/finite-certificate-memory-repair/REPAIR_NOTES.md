# Four-layer finite-certificate memory repair

Status: source-only author checks pass; independent source review 和 native compilation are pending. Original fixed source 234f7aeaa514df3b858cae14fcdfc8c30afd19aa failed its first native build. It is not an accepted theorem or producer.

## Original evidence 和 bounded diagnosis

The original run is 51832158029, job160243248680, candidate7ef11213624f606e312893f915f99dc59feb98be, direct base6d73e8b938a7e1e4bcab19532dd56aa4825e618d. Its already-saved original log is 3a90e4be928221622a324939f7f85793dad60526. This repair read that Git blob only; it did not reacquire the provider log.

The log records one new/changed Lean module, a serial fresh build beginning at 18:52:48.5214198Z 和 build failure at18:55:21.9019561Z. The elapsed build interval is about153.38 seconds. The actual diagnostic is std::bad_alloc followed by Lean exit134. There is no declaration-local Lean diagnostic or memory profile. The original 300-second and8-GiB virtual-memory limits remain the proposed limits. The accepted-input restore reports compiler_invocations0, kernel_replay_invocations0 和 lake_build_invocations0. Lake's later “Replayed” lines are cached build-log replay; they do not establish a new official kernel replay of the accepted inputs.

The original finite implementation contains a concrete large-reduction risk. prefix_certificate combines12 source frontiers,589 state appearances and179056 scalar candidates in a single closed by decide. suffix_certificate combines322 appearances and97888 candidates; stable_certificate contains130 appearances and39520 candidates. These domain sizes follow directly from the frozen literal tables and19 choices of x times2 choices for each of four carries. This is not a claim that the original log identified one of those declarations as the precise failing allocation.

## Complete source repair

Fixed source:52b3b9f26a1a3f7e7074b6a8c28ea18af7099aba.
Uniform source:012c42edf20d369d98153f6532d424f055d8ed45.

Both receive the identical replacement for their previously identical2727-character private certificate section. The replacement has43617 characters. Everything before that section remains byte-exact, including imports, options, all literal tables 和 stepCheck. Everything from checked_transfer to the end of each module remains byte-exact, including actual-row transfer, all carry/width reasoning 和 the full original public proof bodies.

The replacement creates140 private leaf theorems. Each checks at most8 source states, hence at most2432 scalar candidates. All20 distinct checker obligations,1043 state appearances and317072 candidate positions are retained. This unique-certificate count differs from a22-column frontier replay because the stable certificate is reused at three successive positions.

Each source list is partitioned in its original order by concrete drop/take definitions. The saved partition record contains every chunk's literal states, offset, size 和 candidate count. Concatenating the chunks reproduces the full original source list exactly, including the final partial chunk. Target lists, input bounds, output values, needNine flags 和 the conditional ValidCell implication remain exact.

Two generic Lean lemmas combine the leaves. stepCheck_append uses the official Lean4.19 List.all_append equality, then the two already-proved Boolean equalities. stepCheck_source_eq transports the assembled result along a source-list equality. Every concrete source-list equality is proved by rfl. Thus the assembly needs only the finite list partition 和 named certificate constants; it contains no second monolithic closed decision of the whole checker.

The two original range-all aggregates are removed. The existing certificate_at dispatcher keeps the same type and22-case split, 和 now uses the relevant per-edge theorem directly. first_certificate 和 stable_certificate retain their exact statements. The pair-state checker 和 all five pair-state certificates are unchanged.

The proof uses ordinary kernel-checked decide, equality elimination, rfl 和 List.all_append. It introduces no native_decide, axiom, admission, unsafe replacement, external result assumption or exporter. Compilation, kernel acceptance, runtime 和 peak-memory fit have not been measured for either repaired source. Smaller individual closed decisions are a concrete mitigation; they do not by themselves prove that the eventual full native run fits the limits.

## Exact statements 和 source lineage

The fixed public endpoints still have17 and20 explicit arguments 和 the same full statements. The full fixed type artifact remains e37dd45147863437d9ccc16ccd9c5b3a6eaf711d; its imported audit remains6771d666ab93eed0cab84636ed8a9b3e1dc80219. Earlier deterministic subst hB/subst hA repairs remain intact.

The uniform endpoint still has23 explicit arguments 和 the same full statement. Its API remains641fabdcbc5a65c04740a6f8ea3519cd0737881b, 和 its imported audit remains03d895f8f47cfec583567b23ec147768bf8188be. The arbitrary j≥14 geometry 和 complete physical joins are unchanged; no fixed-width premise is introduced.

The deterministic generator is9ce1bc439a68069ed43256de947d9d8e97628113. The full two-file positional forward/inverse delta isb2b3c65e062c2c987114ab6741617d41e48680c8. It contains both exact removed 和 inserted source strings 和 both whole-file inverse checks. The complete ordered-partition record is64f146c8322da18eb911a669bab9b9a22ae1cd0d. The official List.all_append source evidence is134089b414a8c1a27b3429d5c11525c8005b5312. The public API/audit preservation record is4d984c7fa4c4dc324a8bd7f7cda061e4e6e4ff45.

The official API was read from leanprover/lean4, tagv4.19.0, src/Init/Data/List/Lemmas.lean, Git blob371fb0c02c2ffd8a52ac5eeba17a4f1a40ed32de. The exact signature is retained in the evidence record.

## Integration order

the parent's proposed uniform-first order is mathematically valid. The uniform core imports the already-accepted MinimumGapHistoryControl; it does not import the fixed obstruction. The all-clock bridge16ec05dbc4dd7bb1ca5d87f35ae468eb84a17693 imports the uniform core 和 the growing predecessor exclusionbc77. There is no fixed-module cycle or prerequisite.

After those uniform results are accepted, the fixed17-argument endpoint can specialize the uniform core atL=47,j=17. The fixed20-argument endpoint can specialize the all-clock bridge atW=48,j=17. In both cases, the unchanged full target equality with sharedRow0 supplies the9910 head, the nines at indices3 through16 和 the exact tail4,8,7,5,9,13,11. Only small literal transport facts are needed; the large finite table need not be compiled again in the eventual fixed corollary module.

Both chunked full sources are preserved for independent review. This source repair requires no module split, increased resource limit, weakened proof gate, new donor or accepted-input rebuild. Root controls the eventual cohort 和 exact source/manifest/checkpoint bindings. No controller, ref, native process, original provider log or binary payload was touched in this repair.

## Verification boundary

The author record has62 static checks: both original source identities; both complete source inverses; identical shared patch; all unchanged prefixes/suffixes; all three exact public endpoints; every ordered partition 和 leaf bound; all140 leaves; the317072 candidate coverage; uniqueness/private status of declarations; absence of unsafe proof methods; retained width substitutions; the official list API; 和 unchanged imports/options.

These checks validate the source transformation 和 its formal proof structure. They are not a native acceptance result. The old successful1e03 receipt remains the accepted foundation where required; the failed234f artifact cannot substitute for it.
