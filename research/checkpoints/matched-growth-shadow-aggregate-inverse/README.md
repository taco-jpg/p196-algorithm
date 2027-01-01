# Matched strict growth-shadow aggregate inverse selectors

**Scope.** Exact finite-language exclusions for three specified aggregate carry-residue grammars under genuine decimal GFFF and strict matched folded carries. This does not exclude all GFFF orbits, all matched carries, or any general decimal Lychrel conjecture. It finds no infinite seed. The same-shadow representative freedom is used only at actual growths.

The corrected packet is `packet.json` (Git blob dcce734f45d2cde5e513c203c0c165d52e39a87d). Run `node verify.mjs` using Node.js. The sources and full receipts are embedded in the packet; root independently reran the exact three corrected sources and the literal integer verifier.

## Exact inverse

Write the ordinary raw folded sum as `q_i`. In the strict matched case the outward low and high carries are the same bit `e_i` and `q_i != 9`. The growth shadow is `s_i=q_i-9e_i`. For a true growth from ordinary shadow `s`, the next raw row begins with `s_0`, then `s_i+s_(i-1)`. An odd source additionally contributes terminal shadow `w=c-9κ`, where `c` is the doubled center digit and `κ=w mod 2`. An even source gives new doubled center `2s_last`. These endpoint formulas use the actual center.

For a stack of `h` flat clocks, let `E_i` concatenate the actual matched carry bits in chronological order, earlier bits most significant. Telescoping gives

    q_target_i = 2^h q_source_i + E_(i-1) + E_(i+1) - 20 E_i.
    q_target_i = r_i + 9 e'_i
    E_(i+1) = r_i + 9 e'_i - E_(i-1) + 20 E_i (mod 2^h).

The **+20 E_i term is essential**, including for h=3 or 4. Every intermediate source digit at remaining depth k is checked by the same expression using each E reduced modulo 2^k and dividing by 2^k. Integral values outside 0..18 or equal to 9 are rejected. For r in 1..8, the valid strict values automatically have the carry category given by the highest bit of the reduced E. The prior growth is inverted by `s_i=q_source_i-s_(i-1)`. The even terminal imposes E_next=E_last; the odd terminal is evaluated by its actual center recurrence. All three flat clocks must have a high source (bitwise OR of carry stacks, including the center, is 7); the growth source head is q=10. Thus every retained macro has only genuine nonpalindrome outputs.

## Three specific grammars and results

All target/source heads begin with shadow 1 and the mature second symbol is 4 or 5. Uniform coset restricts both ordinary words to 1 modulo 3 (1,4,7), and uses the aggregate E residue pattern (0,2,1). The left-shift variant allows ordinary symbols 1..8 and imposes E_i=a_i+k_i modulo 3, where a_i is the source shadow residue, k is 3-periodic and chosen from the actual two possible second-head symbols; the target residue is a_(i+1)+δ. The right-shift variant uses E_i=a_(i-1)+k_i, with k1=1 and the remaining two residues determined/allowed by the true-head relation. The target interior residue is a_(i-2)+δ. Their exact terminal variants are in the sources.

The backward-image operation constructs the target language of a valid preceding GFFF macro whose source belongs to the current DFA. At each round remove only missed words on accepting paths that visit a pumpable DFA state. Any infinite chain wholly in the original grammar eventually belongs to every retained language: once its predecessors lie in the previous language, its subsequent targets are in the image and cannot be removed. A finite retained language contradicts the unbounded true width of such an infinite chain. This reasoning requires neither arbitrary unrelated source words nor a width cap.

* Uniform: DFA states 5,13,10, then finite; images 12,7,7.
* Left shift: DFA states 5,152,17, then finite; images 150,8,8.
* Right shift: DFA states 5,274,51, then finite; images 263,24,22.

Independent original BigInt enumeration of all 12,870 given source words through five ordinary columns produces 1,706 genuine safe matched GFFF macros. Exact qualifying target languages at the corresponding finite widths contain respectively 2, 63, and 237 distinct words (literal multiplicities 2,63,251). The compiled inverse-image languages agree exactly, with no missing or extra word. These finite literal checks audit the formulas; the infinite-language exclusion is the separate finite automata argument above.

No wider alphabet, carry-period, or width scan is claimed. The all-width negative result is restricted to the stated aggregate grammars.
