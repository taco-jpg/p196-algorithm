# Five correlated older rows for [16,10,7+9B]

Status: complete Lean source draft with one source-review correction, not natively compiled. This is a necessary refinement of the SAME supplied physical history, not an orbit occurrence assertion.

Assume B <= 1 and five admissible sources with physical edges i -> h -> g -> f -> e -> c. If c starts [16,10,7+9B], the full25 theorem retains all original inputs and derives:

| source | prefix | low carries 1,2,3 | reflected carries 1,2,3 | total carry |
|---|---|---|---|---|
| e | [8,5,3+5B] | [0,0,0] | [0,0,1-B] | 0 |
| f | [4,2,11+3B] | [0,0,1] | [0,1,1-B] | 0 |
| g | [2,1,5+2B] | [0,0,0] | [0,0,1-B] | 0 |
| h | [1,0,12+B] | [0,0,1] | [0,1,1] | 0 |
| i | [10,9,2+B] | [1,1,0] | [0,0,H], H<=1 | 1 |

The first four edges preserve width, with every source width at least four. The final edge grows: LH=LI+1 and LI>=4. The last reflected carry remains free.

For a nongrowing coefficient with incoming low carry zero and outgoing reflected carry zero, the high quotient forces source X<=9 and outgoing low carry K=0. If the output is 2A+J, J a bit, parity fixes X=A and the incoming reflected carry to J. If the outgoing reflected carry is one and output R<=8, K=0 would force X=9, reflected incoming carry1, and R=9. Thus K=1; the exact equation R+20=2A+J again fixes X=A and the reflected carry J. These inversions keep B coupled to every row.

Target head16 excludes growth on e -> c. The even head and second10 give e.head8, e.second5, and zero first-two carry ports. Width three is impossible because e.second5 would be an odd center coefficient. This derives width>=4 even when B=1 gives c.head=c.third=16, where the unequal-head/third width lemma cannot be used directly. The third inverse gives e.third=3+5B.

The small-second obstruction forces f and g to be nongrowing. The two exact third inversions yield f.third=11+3B and g.third=5+2B. The h edge cannot grow: output head2 and second1 would require third>=9, while 5+2B<=7. Its third inverse yields12+B. Output head1 and second0 finally force i -> h to grow, giving i=[10,9,2+B] with the displayed ports.

The imported earlier [16,10,0] module supplies existing public row definitions. Seven private helper bodies are copied literally with explicit source provenance; one source-fit helper has a separate exact donor. Two adapted helper bodies have complete forward and inverse substitutions. No private declaration is treated as an admitted external API.

Independent source review identified one elaboration problem: an inequality involving free B was assigned ordinary decide after generalizing a numeric constant. Selected R1 changes only that tactic to omega. Initial source is preserved as unselected; audit and public statement remain unchanged. This correction is not a native compilation result.

Twelve scalar row records check both B cases and both final reflected-carry choices. These are local equation checks only. Actual-orbit attachment and native compilation remain separate obligations.
