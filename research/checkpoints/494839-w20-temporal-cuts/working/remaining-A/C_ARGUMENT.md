# C-profile continuation — preliminary exact-port argument

Status: PRELIMINARY_ARGUMENT_NOT_COMPILED_NOT_ACCEPTED. New continuation after the B-profile source. Original capsB and independent b0/80/160 are the global hypotheses; all rows and carries are SAME actual rows.

Target original37 prefix[12,15,13,15], paired with original38[6,12,8,12] under original39[10,9,11,11].

1. Moving36 gives SAME36[13,a,b,d,e], a8/17,b7/16,d6/15,e9/18. Existing EightSeven/EightSixteen/SeventeenThird/SeventeenSeven bounds eliminate all but a17,b7,d6, except a8,b16,d15,e9. The latter cannot produce fourth37=15: it emits0+(15+(9+H36(5))/10)%10, hence5 or6. Thus SAME36[13,17,7,6,9 or18].

2. Proposed generic bound: original35[6,8,13,12] implies fifth35<=16. SAME34[1,p,q,r] has p7/16,q6/15,r6/15; the next high addend is<=7 and low addend<=9. Original36[13,17,7,6] forces SAME35[6,8,13,12],actualH35(4)=1; stationary35 fifth output<=14, retaining coefficient9/carry1 wrap. This excludes C fifth36=18, leaving SAME36[13,17,7,6,9].

3. Stationary35 inverse gives SAME35[6,8,13,12,14],actualH35(5)=0. SAME34[1,p7/16,q6/15,r6/15,s8/17]. Sixth target G35>=7 because its high addend>=7. ActualH35(5)=0 forces G35+H35(6)<10. Sixth stationary output F36 is9 or15..18; valid G35=9,H35(6)=0 wraps to9.

4. Actual37 fourth15 with SAME36[13,17,7,6,9,F] forces actualH36(5)=0, hence F+H36(6)<10. Therefore F9,actualH36(6)=0,actual37 fifth18. Both fourth and fifth moving equations are required; using only the fifth would yield the weaker domain<=9 or18.

5. Stationary37 sends fifth18 to fifth38=17 or18. Original38 fourth12 and original39 fifth4/9 instead require fifth38=1/10/6/15 through stationary38. Disjoint domains would remove C from the original40 zero-four family.

No whole-C theorem is established. Exact Lean source, independent review, compilation and canonical replay remain outstanding. Preserve coefficient9 wraps and actual carry ports. Raw moving36 domains and generic35 bound require formal source, with no new finite census.
