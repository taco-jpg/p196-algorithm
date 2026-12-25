# Proposed original31 prefix exclusion

Status: independently checked mathematical argument; complete Lean source is being authored by semantic_review. No compilation or canonical acceptance is claimed. Root consumer00706 is source-complete but depends on the pending cut.

Target: original capsB at each independent offset b0/80/160 excludes Q31.take4=[8,10,11,13], with Qs=rows[b+s]. All coefficients and carries are the actual physical rows and suffix carries. WidthSix permits every projection below.

Suppose Q31 starts[8,10,11,13]. The actual stationary30 edge forces Q30=[15,a,z,w,...] with a4/13,z7/16,w6/15.

1. If a13, the actual29 head and second equations force Q29 second16 and H29(2)=0. The next equation then forces Q29 third3 or7. On the other hand, moving28 with Q29 second16 forces Q28 third9 with actualH28(3)=0, or third18. In the9 case the reflected third digit remains9; in the18 case it is at least8. The target Q29 third is therefore at least8, a contradiction.

2. If a4 and z16, actual29 forces Q29 second11 and third17. Moving28 with target second11 has source28 third4 or13. The reflected source third digit is at most5 or4 respectively, while the other target summand is at most9. Thus Q29 third<=14, a contradiction.

3. The remaining case has Q30 first three[15,4,7], fourth6/15. Actual29 then has first three[17,11,13], actualH29(3)=0, and fourth2/7. Moving28 to target[17,11,13,C] forces source28 fourth9 with actualH28(4)=0, or fourth18. The9 branch has a reflected digit9; the18 branch has a reflected digit at least8. Therefore target fourth C>=8, contradicting C2/7.

The coefficient9 cases are not discarded; their actual zero inward carry is precisely what makes the lower bounds hold.

Whole-A consumer: source05aed turns original36[13,8,12,14,10] into actual33[10,5,11,11,10]. Source2ba36 applied to its first four entries gives SAME31[8,10,11,13,6]. Truncating to four entries contradicts the proposed cut. No additional width hypothesis is used. This excludes a construction profile if the source chain passes Lean checks; it does not decide P196 or supply an ordinary196 bridge.
