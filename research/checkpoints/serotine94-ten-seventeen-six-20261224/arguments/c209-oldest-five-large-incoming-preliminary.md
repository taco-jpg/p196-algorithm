For a SAME admissible incoming word p of width L>=3 whose emitted first three columns are [5,12,10] or [5,17,0], let C_i=carry p i and H_i=carry p (L-i). The accepted folded transition gives C_(i+1)=floor((p_i+C_i)/10), H_i=floor((p_i+H_(i+1))/10).

If H_0=0, the first emission and head quotient force p_0=2,C_1=0,H_1=1. For output second12 the second equations force p_1=16,C_2=1,H_2=0; output third10 then forces p_2=4,C_3=0,H_3=1. For output second17 the second equations force p_1=18,C_2=1,H_2=1; output third0 then forces p_2=9,C_3=1,H_3=1.

If H_0=1, the first emission forces p_0=14,C_1=1. The second emission is (p_1+1)%10+4+H_1, so it is at most14. The [5,17,0] output is impossible in this mode. With output[5,12,10], the quotient and second emission force p_1=7+9H_1 and C_2=H_1. The third emission, together with H_2=floor((p_2+H_3)/10), then gives p_2=3+9H_2 and C_3=H_2. H_1,H_2,H_3 remain binary; no inner carry is silently selected.

These are necessary incoming profiles, not occurrence or exclusion claims for orbit196. The physical wrapper will preserve the supplied edge and all caller premises. Full Lean source and native compilation remain required.