# Shared sixth-cell A1 exclusion

Status: PENDING CANONICAL VERIFICATION.

The complete candidate is [Terminal43FourCut.lean.txt](Terminal43FourCut.lean.txt). Its two intended audit endpoints are listed in [REGISTRY.preview.json](REGISTRY.preview.json). The source is separate from the frozen23 and later31 cohorts.

## Exact mathematical claim

Write Q_s for the actual row at b+s, where b is independently 0,80 or160, and H_s(j) for the existing highCarry normalization suffix of Q_s at j. The A1 case of the earlier fifth profile is:

- Q_43.take5 = [11,12,10,5,4].
- H_43(5) = 1.
- Q_45[3] = 2.

The first endpoint assumes original capsB and width at least6, and proves Q_46[4] <= 1. It does not assume B14. The second endpoint assumes the same facts together with Q_48.take5 = [7,12,5,1,14]. Existing Terminal48B14Back.caps_phase48_b_fourteen_history supplies width at least6 and Q_46[4] in {2,11}, so this particular A1 case is impossible.

## Shared-row argument

1. The original42 five-cell edge toward [11,12,10,5,4] forces source second8/17, third2/11, fourth3/12, and fifth1/10. No omitted tail is chosen: the fifth-prefix inlet is the actual original42 suffix carry.

2. In the same original42 six-cell edge, the contribution from that fifth coefficient to target sixth is at most2. The other contribution is a decimal digit, at most9. Thus the actual43 sixth coefficient v is at most11.

3. Original43 is a fixed clock0 edge. Its actual five-prefix and H_43(5)=1 give Q_44.take5=[3,6,1,11,9]. Let c=H_43(6), w=Q_44[5], and k=H_44(6). The same actual43 edge and its suffix recurrence give

   (v+c)/10=1,     w=v%10+(v+c)%10.

   Here c is binary. Moving44 with Q_45[3]=2 forces H_44(5)=1; its own suffix recurrence gives (w+k)/10=1, with k binary.

4. These equations and v<=11 leave v=9,c=1,w=9,k=1. In particular, the two deeper inlet bits belong to different actual rows and are linked by the actual43 output; they are not independently selected witnesses.

5. The genuine moving44 six-cell prefix [3,6,1,11,9,9] with actual inward carry1 produces [9,7,3,2,0]. Therefore Q_45[4]=0. Original45 is fixed clock0: its actual prefix [9,7,3,2,0] gives Q_46[4]=H_45(5)%10<=1.

6. Under B14, the existing same-row46/47 history requires Q_46[4]=2 or11, a contradiction. That history already proves width>=6, so no separate scalar-endpoint assumption is introduced.

## Dependencies and limits

Direct imports are the existing physical prefix/JointPhysical foundations and the source-reviewed Terminal48B14Back. The latter and this new module remain subject to their canonical compilation/replay gates. This package contains no solver run, prefix census, source-table change, generic nine-tail reproof or independent compiler invocation.

The arithmetic helpers specialize the existing partialRaw equations. List/carry adapters are credited copies of the earlier actual-row modules. All source indices remain b+s; there is no identification of rows or carries between the three offsets.

The result removes A1 only. It does not remove B14 as a whole, assert that another remaining case is realizable, or decide P196.
