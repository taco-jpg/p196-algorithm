# Exact scalar argument for the assigned outer11 second column

Status: complete mathematical argument with matching Lean source; native acceptance PENDING. The hypotheses are the scalar equations in CHECKPOINT.md. Whole-word realization is outside this claim.

Write E(x,e)=x mod10+(x+e) mod10. The original first high-carry equation gives a+h<10. Hence a<10 和
b=E(a,h)=2a+h.

The next high-carry equation forces b+k>=10. Since b<=18 和 k<=1, either b=9,k=1 or 10<=b<=18.

If b=9, then 2a+h=9 implies a=4,h=1. The second emission gives c=9. The final high-carry equation forces j=1, 和 then z=9. This gives the first row of the table.

If b>=10, then c=E(b,k)=2b+k-20. The final high-carry equation gives c>=9. If c=9, it forces j=1 和 z=9. The equality 2b+k=29 gives b=14,k=1; then 2a+h=14 gives a=7,h=0. This gives the second row.

For c>=10, the bounds give c<=17 和 z=2c+j-20. Intersecting this with the ORIGINAL allowed set {0,2,3,4,5,9,11,12,13,14} leaves exactly:
(c,j)=(10,0),(11,0),(11,1),(12,0),(12,1),(14,1),(15,1),(16,0),(16,1),(17,0).
Each determines b,k uniquely from 2b+k=c+20, 和 then determines a,h uniquely from 2a+h=b. These are the remaining ten rows.

| a | b | c | z | h | k | j |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 9 | 9 | 9 | 1 | 1 | 1 |
| 7 | 14 | 9 | 9 | 0 | 1 | 1 |
| 7 | 15 | 10 | 0 | 1 | 0 | 0 |
| 7 | 15 | 11 | 2 | 1 | 1 | 0 |
| 7 | 15 | 11 | 3 | 1 | 1 | 1 |
| 8 | 16 | 12 | 4 | 0 | 0 | 0 |
| 8 | 16 | 12 | 5 | 0 | 0 | 1 |
| 8 | 17 | 14 | 9 | 1 | 0 | 1 |
| 8 | 17 | 15 | 11 | 1 | 1 | 1 |
| 9 | 18 | 16 | 12 | 0 | 0 | 0 |
| 9 | 18 | 16 | 13 | 0 | 0 | 1 |
| 9 | 18 | 17 | 14 | 0 | 1 | 0 |

Every listed tuple directly satisfies every original scalar equation 和 bound, establishing the converse at the scalar level. The Lean attempt encodes this complete list in Support, reduces arbitrary Nat inputs to the eighty choices a:Fin10 和 h,k,j:Fin2, 和 uses kernel checking for the finite certificate 和 each converse case. No later-column or canonical assumption is hidden in this reduction.

The three z=9 rows have different next carry states. They must remain distinct for researcher92's third-column continuation. No listed row asserts a complete symmetric digit word, positive predecessor, or actual196 trajectory.
