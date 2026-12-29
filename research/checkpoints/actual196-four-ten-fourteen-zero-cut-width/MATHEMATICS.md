# SAME actual [4,10,14] with upper cut0 requires width at least8

Complete Lean draft; independent review 和 native verification pending. The statement retains canonical orbit196 at clockk, widthW>=5, all three prefix values 和 the SAME upper-cut hypothesis carry(W-3)=0. No global contradiction or occurrence is claimed.

The first three low carries are0,1,1. Width5 or6 puts the supplied zero upper cut at low index2 or3, a contradiction. At width7, consider the SAME actual predecessor.

If growing, its width is6. Its prefix is [13,6+9*a,8+9*b] with low carry3=b. Reflection identifies its columns2 和3, forcing fourth output16.

If nongrowing, its width7 prefix is [2,5,7], with low carry3=0 和 upper carry4=0. M196 applies to precisely this canonical predecessor at clockk-1, with t=0. Its earlier growing predecessor has width6; M196's width6 clause forces this [2,5,7] row's fourth column to8. The nongrowing step again makes the original fourth column16.

That fourth16 plus low carry3=1 gives carry4=1, contradicting the supplied zero cut at width7. ThereforeW>=8. M194's a=0 history supplies these exact premises. Width8 remains open; admissibility alone permits it.

The5329-byte private helper span is literal from M195. The direct import is only M196. The full expanded audit retains all9 explicit caller arguments. Static checks are not Lean acceptance.
