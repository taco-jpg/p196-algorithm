# StrongFourNineTerminalProduct: finite kernel-goal repair R2

Status: SOURCE_ONLY_NOT_RUN. This is a proof-body repair of the first failed fixed7 target. It is not a compiler success, official replay, imported audit, original intake, or admission.

## Observed failure

The exact R1 source is ce9765a24e65b0c896c811d23dde68bbae24a44b, 19059 bytes, SHA256 69e612e64c8787a7dcfeb4c75a649745288718cd71121e6f5a42ca28bed59ad5. The root acquired the original job log once and closed that endpoint. This repair inspected only its frozen ordinary text blob 82470eb7e01a4f447c0f6486ca31fc0f7749320c, 1192129 bytes, SHA256 75f9a5accc5cac617510bf2cf55ace0eee05879896bb7485efdbc64d577f7122.

The frozen log has exactly five Lean declaration errors. At original source lines 179, 192, 205, and 218, the four finite_second_9/10/11/12 proofs leave cases refine_4 through refine_18. Each error therefore contains fifteen closed residual goals, for sixty in total. Their finite numeral projections remain unreduced, beginning with the printed coercion of 3 and continuing through 17. There is no local variable context in these sixty residual goals. The fifth error is the h1=12 branch of nine_prefix_exists at original line 256; its remaining equality is `12 = 9 + ↑3`.

The complete numerical classification and all retained history predicates are unchanged. The original finite splitting and simplification already delimit these closed propositions; the repair does not add another scalar classification.

## Exact proof changes

There are five ordered, inverse-exact source edits.

1. In each of finite_second_9, finite_second_10, finite_second_11, and finite_second_12, retain the original eighteen nested Fin.cases calls and the complete existing simp block. Immediately after that block, add:

```lean
  all_goals decide +kernel
```

This asks the kernel decision procedure to discharge each remaining closed proposition. It does not add simp lemma guesses, combine the entire 304-case domain into one new aggregate decision problem, or invoke native_decide. The existing nineteen-value z split and both binary carry quantifiers remain literal.

2. In the h1=12 branch of nine_prefix_exists, replace only the old numeral witness and its local proof with:

```lean
  · exact ⟨(⟨3, by decide⟩ : Fin 4), z,
      by simp [firstThree, nineStartingPrefix, h0, h12, z]⟩
```

The Fin value is now 3 by projection from an explicit constructor. The proof of 3<4 is the ordinary decidable natural-number comparison. The function h, its two given head equalities, the selected z, and the existential conclusion are unchanged. The other three witness branches are byte-literal.

## Preservation

The file still has twenty-two declarations: six definitions and sixteen theorem statements. Every declaration header is byte-literal. All six full definitions and all seventeen declarations outside the five repaired private proofs are byte-literal, including the public full8 theorem and its complete proof.

Both imports, all namespace opens, and both existing options are unchanged. The existing product-edge queries, accepted 4194-set queries, exact private supplier delegations, finite_nine_pullback dispatcher, nine_terminal_pullback, and StrongFourNineProductHistory are unchanged. No new axiom, admitted goal, error suppression, theorem premise, width premise, witness, or resource setting is introduced.

The audit remains exactly 7cf0a69abe632da867bf5d2451d1d0de1326a05e, 629 bytes, SHA256 697b9333c8c8057b8a5e28f810b3c3de6c2e93767548cbb35ba7f1bbc42af178. Its one explicit example supplies the original eight arguments in the order t, L, W, d, e, g, ht, hfull, and its qualified axiom query is unchanged.

The selected source is 776e9a4c73a4afc179b96b310666ed67f7b85cd6, 19167 bytes, SHA256 8991b7941a898653247db490aa23cc804b8dc444e769073e0121e9b11b989cc8. The source grows by 108 UTF-8 bytes. The complete contract records both sources, all five anchored replacements, their reverse order, every declaration hash, and the common outside text hash. Applying the recorded replacements to R1 reproduces R2 exactly; reversing them reproduces the entire original R1 bytes.

## Existing dependencies and original context

The explicit imports remain Lean and P196.Direct196Nongrowth.FiveTwoActualHistory. The latter is the already admitted original partial-nine provider row from source 13945d7ca9a0987eddf6cd305241b243b0e85a91. Its exact current descriptor row is copied in the contract. No accepted dependency is rebuilt, replayed, modified, or re-proved here.

The historical R1 source/API review remains archival context only; its source-level PASS did not establish native success. The current original attempt is root-owned run 52053391744, job 160949470166, attempt 1, at source f744422c7200f219ad5136e5bf513a71830bffec. Root reports evidence commit 3c9719f330ad84f80c0498b23055888b56362f22, zero accepted targets, and six untouched later targets. The separately frozen root original failure intake19 is 931248c674c2ce6fc692cc454a654b2ad7c1d08e, 7925 bytes, SHA256 10eb523f7051065dba32969c6b298ea199aa6e24071eaf7f72769995f7ff63f3. Its full text was hash-matched after the source repair was prepared. It records compiler return code 1 after 55.358909796 seconds, all six later targets unreached, and no target object or acceptance. This repair reuses that failure context and does not infer any future acceptance.

## Validation boundary

Validation here consists of exact source/log/audit hash checks, complete textual forward/inverse conservation, full type/audit matching, and the concrete diagnostic-to-edit mapping. No Lean compiler, official checker, imported audit, archive/object/chunk acquisition, workflow, branch update, or original log endpoint was used by this repair. Default proof limits and the existing runtime limits remain unchanged.

A future root-controlled native gate must compile this exact R2 source, officially replay its resulting object, and run the unchanged full8 imported audit before any native success or admission is claimed.
