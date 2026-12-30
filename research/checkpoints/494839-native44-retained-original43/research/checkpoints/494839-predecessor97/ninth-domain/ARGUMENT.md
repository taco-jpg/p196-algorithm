# Original16 eighth and ninth domains

## Exact scope

Under the original caps predicate, an original block b in {0,80,160}, and width at least 9, assume the same original16 prefix [17,P,X,R,S,T,U] with P in {2,11}, X in {5,14}, R in {1,10}, S in {7,16}, T in {4,13}, U in {7,16}. The same original17 prefix is [10,7,6,8,11,11,8,4]. The conclusion is original16 coordinate7 in {1,10} and coordinate8 in {3,12}. Coordinates in this description are zero-based; these are the eighth and ninth coefficients.

## Carry and edge derivation

The retained original HighTail scalar phase16_profile_low_five identifies the fifth low carry with S/10. The retained carry_stable_below_nine declaration then gives sixth and seventh low carries T/10 and U/10, respectively. These uses keep all alternatives in the supplied coefficient domains.

Width9 extends the exact original16 prefix first to depth8 and then to depth9. The original16 moving edge at depth8, whose actual inlet is highCarry16(8), gives

    (v + U/10)%10 + (U + (v + highCarry16(8))/10)%10 = 8.

The compiled moving_seven_sixteen_to_eight theorem gives v=1 or10. The Fin19 coefficient bounds and Fin2 inlet bound come from this very partial edge, with explicit coefficient-membership arguments.

Carry stability now gives the next low carry v/10. The original16 moving edge at depth9, with the distinct actual inlet highCarry16(9), gives

    (w + v/10)%10 + (v + (w + highCarry16(9))/10)%10 = 4.

The compiled moving_one_ten_to_four theorem gives w=3 or12. Its finite bounds come from the depth9 partial edge. No boundary carry is chosen, and both conclusions refer to the same original16 row.

## Retained implementation

The new module imports the compiled HighFirstSix resolver and HighNinthSupport scalar declarations. It references two exact retained HighTail private declarations and three compiled structural wrappers. It copies no old proof body and introduces no new scalar proof. The actual adapter has no omega call. Full declaration and dependency identities are recorded in DECLARATION_IDENTITY.json and HELPER_REQUIREMENTS.json.

## Verification status

The sole qualified local invocation compiled only this new module, returned0 in 2.3677773300005356 seconds, and printed only propext, Classical.choice and Quot.sound. Source bytes were unchanged. The reported local Lean4.19.0 distribution is not provenance-authenticated; this is a qualified diagnostic. The complete independent source/math/API/eight-file metadata review passed in INDEPENDENT_SOURCE_REVIEW.json; official native acceptance remains pending. No old dependency compilation, canonical replay, artifact acquisition, or ref mutation was performed.
