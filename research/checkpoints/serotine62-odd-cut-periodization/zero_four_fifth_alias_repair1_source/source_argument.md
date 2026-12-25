# Fifth local-alias proof repair

Status: SOURCE_ONLY_UNCOMPILED. This is a one-line definitional proof repair; both public intended types and the full imported audit are unchanged.

The original actual FutureFourth run51709585794 failed at its row-coefficient rewrites: hA3 was stated as nextColumns Q L 3=..., while the target contained the unreduced local alias A 3. The original raw log789d3b54 and the root's exact repair3b0ad61a were read and hash-checked during this narrow task.

The pending Fifth source420c contains the same pattern at shared_future_fifth: growing_fourteen_prefix produces a4 with nextColumns Q L 4 on the left, and the bound proof later invokes rw[a4] on A 4<=14. The candidate adds only:

```lean
  change A 4 = (Q 4+1)%10+4+carry Q (L-4) at a4
```

Local A is definitionally nextColumns Q L. The equality is therefore unchanged mathematically, but now supplies the literal A 4 rewrite pattern. The inserted line is48 bytes. Removing it recovers the exact original420c source. The original source remains unchanged in its original directory and is copied into this candidate's history directory.

The four other requested sources were checked only for this demonstrated bare-head pattern. No further direct instance was identified. Cases already creates explicitly typed a5Eq : A 5=... before its bound rewrites. Sixth and WidthTwelve use typed coefficient facts; Refined uses typed theorem composition. Nested carry-row argument aliases are not asserted to fail based on this different bare-head diagnostic, and remain unchanged.

No scalar proof, public premise, endpoint, import, option, native controller, workflow, ref, or operative packet was changed. The candidate is20730 bytes/SHA2569354fe467d92e22b642c33569cc6a6ef453cb15493dcf0a77e167be49c399676. The full two-endpoint audit remains1907 bytes/SHA2569d752327702dd98474541351b88e4a5bd0aa98312c365b9b70e56679af2fdba8. No native stage was run for this candidate.
