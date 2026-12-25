# E8 mixed-column end boundary — source only

Module: `P196.NeutralNineCap.EightBulkMixedColumnEndBoundary`.

The exact phase8 edge of a complete positive304*k right-cap return gives
`head9 = head8 % 10 + (head8 + b) / 10`, with b the binary carry of the
actual omitted source tail and the original exterior high inlet. Thus a
head0..8 is fixed across this edge. The phase0 crop-following mixed window
reads second cap cells for its first8 rows and cap heads for its last2;
every mixed ending (x,y), x<=8 and y!=x, is therefore excluded by the new
source statement, without assumptions on the preceding coefficients or
observed low bits.

Three public endpoints are printed. Head statements include width1; the
mixed statement retains width>=2. The full return, closing edge, actual
source and target rows, and original exterior remain premises. This is a
phase0 placement restriction, not a global exclusion of a D13 cycle or
arbitrary physical caps.

The sole explicit dependency EightBulkLocalColumns989f is still pending
native acceptance. Its99 original615 project records remain unchanged.
No new object or acceptance receipt is supplied. The older MixedBoundary
and CropFollowing source packets, and the frozen EvenCharge/LocalColumns
cohort, are unchanged.

SOURCE_PACKET.json is the exact member inventory. CONTRACT.json records
full endpoint types and limits. SOURCE_API_BINDINGS.json preserves the
exact original declarations used by private-name macros and the public
interior-step interface. COORDINATION.md is the posted Issue481 comment
8066063173. Native elaboration remains pending; no helper, compiler,
predicate, census, original proof replay, ref or job was invoked.
