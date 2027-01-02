# Exact local seam arithmetic for the necessary reduced-ray head cycle

2027-01-02. Scope: a local four-column temporal waveform and two exact direct-scalar seam obstructions, **not a physically closed full ray**. No candidate seed or decimal Lychrel existence claim.

The original autonomous strict-GF reduced-ray theorem is unchanged (provider blob `be82078422859bfb97cbe464385f28833ea59fc1`). The necessary eventual physical exterior `11→54→49→37→11` is supplied by [ReducedRayHeadCycle](../strict-gf-autonomous-reduced-ray/ReducedRayHeadCycle.lean), main `e0d84949e5994031ce5d00ec37835f03d4041224`. The previously published [two-defect handoff](../reduced-ray-two-defect-handoff/README.md) has genuine finite local transfer but its 56 exterior is dead; this checkpoint does not attach its body to the new exterior.

## Exact column relation

For the autonomous padded ray D, normalize J=10^m+11D+2. At an ordinary interior reflected pair let previous higher/lower pair be (Y,Z), current pair (x,z), incoming affine low bit c, incoming reversal-add low bit a, deeper incoming affine high bit e, deeper incoming reversal-add high bit h. Define

    L=Z+z+c, H=Y+x+e, q=L%10+H%10
    d_H=floor(H/10), d_L=floor(L/10)
    b_L=floor((q+a)/10), b_H=floor((q+h)/10)
    next (high,low)=(q−9 b_L,q−9 b_H).

These are the literal affine and reduced-digit equations, using the *new* reflection axis because J is m+1 digits. In a physical ray the pair (x,z) is matched, or (0,9) or (9,0). The equation above determines the adjacent output pair without choosing arbitrary carries. A local relation with free e,h is only a necessary model until a real deeper path supplies their values.

The two-column exterior gives preceding matched digit y=(1,4,9,7), affine incoming c=(0,0,1,1), addition incoming a=(0,1,0,0), and required high affine outgoing d_H=(0,0,1,1). Taking 12 possible pairs and four phases gives exactly 48 states, 142 bit-labelled edges (parallel bit labels counted); removing states without surviving successor gives sizes48,38,33,31,31. This is the *entire one-column temporal relation* under the fixed necessary first two columns, not a search of increasing cap widths or a claim of recurrent physical cylinders. There are different local recurrent waveforms.

## The old matched third waveform is impossible at the next column

The earlier matched third waveform (0,3,6,2) with deeper affine (1,1,0,1) follows the necessary third-column relation. At its fourth column, incoming affine low c=(0,0,1,1), incoming add low a=(0,1,1,0), preceding matched digit (0,3,6,2), and required high affine outgoing d_H=(1,1,0,1).

At phase A, d_H=1 with preceding0 forces high fourth9 and deeper affine bit1. If its paired low digit is0, q=0 and B has fourth high0, which cannot give d_H=1 with preceding3. If the low digit is9, q=9 and A's low add incoming0 forces B high9, low9 or0. Its B raw q=(3+z)%10+(3+9+e)%10 is in {4,5,6}, so C fourth high4..6. C requires outgoing0 with preceding6, impossible. Both allowed partner digits are exhausted. No deeper column can repair this particular waveform.

## A different locally compatible four-column waveform

There is an exact alternative with both pairs matched:

    phase                         A B C D
    third digit                   1 4 8 7
    required fourth affine-out    0 1 1 1
    third raw q                   4 17 16 10
    fourth incoming affine low    0 0 1 1
    fourth incoming add low       0 1 1 1
    fourth digit                  2 7 3 3
    deeper affine high            1 1 0 1
    fourth raw q                  7 3 3 2
    following affine low          0 1 1 1
    following add low             0 0 0 0
    fourth add toward exterior    0 0 0 0

Substituting each phase in the exact column equations shows that both third and fourth output their next displayed digits in both orientations; the fourth raw q is always at most7, so its high-add incoming bit need not be prescribed to maintain the local pair. The third uses the fourth's actual outgoing high-add0. The four-phase head relation is therefore locally compatible through this fourth column. The deeper affine waveform has been *required*, not constructed by a finite true word. This is not a completed head-to-body or center interface.

## Direct scalar cycle cannot be appended at either selected cut

The homogeneous matched scalar body cycles 2→8→5→2 under this reduced-ray clock (affine digits4,7,1 and reduced raw sums8,14,2). If appended behind exactly three exterior columns, phase A (head11) and scalar2 necessarily coincide within any common12-clock period, even if the third digit is nonstationary.

At phase A the fourth column is scalar2, its deeper affine carry is0. To emit unchanged scalar8 throughout the next body, its low affine outgoing carry must be0: if 1, the following affine raw4 gives low digit5 instead of4, so its mirrored q9 cannot reduce to8. Let third pair be (x,z). Its required high affine outgoing0 forces x≤8. Matched x=z and the fourth low-affine outgoing0 imply x≤7, and the third low-affine outgoing is0. The fourth raw q is then 2x+4. To reduce to8 it must be8 or17, so only x=2 fits. But the A third with matched2 emits B high6 or7, violating B's required outgoing high affine0 with preceding4. Opposite (0,9) would make fourth low affine outgoing1; opposite (9,0) is excluded by the A outgoing0. Thus a direct scalar2/8/5 seam immediately after three exterior columns is impossible, independently of the third column's temporal period. This is not an all-depth cap obstruction.

For the supported fourth waveform above, even phase A alone forbids a direct scalar fifth stock. Preceding fourth digit2, low incoming affine0, and required outgoing high affine1 demand r=8 among r=2,5,8 (their homogeneous deeper affine carry is 0,1,1). But r=8 yields q=(2+8)%10+(2+8+1)%10=1, not the required reduced5. This excludes that specific local waveform attached immediately to a scalar stock, leaving arbitrary nonhomogeneous or moving collars open.

## Reproduction and scope

`check.js` independently reconstructs the exact finite local third relation and checks the old fourth obstruction, chosen supported third/fourth waveform and both direct scalar seam exclusions. V8/Node execution PASS. `ReducedRayLocalSeam.lean` is a standalone local arithmetic draft using kernel `decide` on finite bit/pair cases. Independent strict Lean 4.19.0 warnings-as-errors compilation and official lean4checker replay both exited 0 for exact source blob d6820dc99b43b58f967a47216643868370879872; all seven local printed endpoints are axiom-free. This does not verify a full original physical seam or recurrence.

There is no actual full physical recurrence: the deeper affine ports of the supported waveform remain unfilled, and the direct homogeneous body does not fit. The earlier two-defect safe transfer therefore has no renewed exterior closure. No wider cap-depth search or trajectory was performed.
