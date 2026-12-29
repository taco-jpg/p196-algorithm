# One starting point per genuine three-cycle

The submitted centre is ranked by its base-20 value after appending a
terminal coefficient 19. This is an ordering key for bounded lists.
The ordinary iteration in this result still uses base ten. rank_decode
reuses the accepted digits_val theorem, and rank_injective therefore
also handles leading zeroes and variable lengths.

Rec0Rotation.firstB C compares the key of C to the keys of its ten-
and twenty-epoch images, then checks the complete trial. firstB_sound,
firstB_select and firstB_unique prove that exactly one of the three
possible starting lists of each genuine three-cycle passes. No fixed
point passes. Rotating within a cycle preserves the length bound.

Rec0Rotation.t240_first_iff leaves the T80 existence alternative intact.
The other alternative is now a single list C of length at most
2·160^120+1 with firstB C = true. This is a symmetry reduction of the
solution set. It provides no performance bound, passing list or negative
verdict. The trajectory of 196 remains open.

Use Result7.md and all its imports with the same pinned checker. Remove
the .in suffix from First.lean.in and Audit8.lean.in.

```sh
export LEAN_PATH=.:../obj:../../decimal-physical/build
flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true -o First.olean First.lean
flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 ../../rot-checker/.lake/build/bin/lean4checker First
flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true Audit8.lean
```

The eight imported endpoints and exact hashes are in Verify8.log.
Archive evidence8.tar.zst, SHA-256
b38230c6a49163e991e047224f5bf3af61d9bddaeecac884aa6870d8b5a250d0,
retains attempt 26, its empty compile log and the checked object.
