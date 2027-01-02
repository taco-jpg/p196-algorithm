# Minimal calendar-free scalar head / true terminal robust safety controller

A scoped finite game obstruction. No fixed actual calendar is assumed. Interior carry choices are deliberately adversarial and independent; a winning state would yield an actual finite decimal Lychrel seed, but the actual game is empty. This does NOT exclude actual trajectories with correlated interior carry histories, or larger/other abstractions.

## State and exact physical projection

Restrict any actual positive decimal number to width at least eight, so its first folded pair and last two ordinary folded pairs are disjoint (width never decreases). Extract the state (q,z,a,b), with head raw sum q in 1..18, terminal ordinary raw sums a,b in 0..18, and true unpaired center digit z in 0..9 if odd width, or z=none if even. This has 18·19²·11=71478 states. Every such state is realized by some literal number: choose folded labels [q,5,a,b], split each raw pair into valid digits with positive leading digit, and use the literal center if present.

At the head let h in {0,1} be the actual inward high carry; the true growth bit is g=floor((q+h)/10). For F the next head raw sum is 2q+h, and the new two literal endpoint digits differ iff h=1. For G the next head raw sum is 1+(q mod10), with literal leading1 and units q mod10, a mismatch iff q≠11.

At the terminal, take an arbitrary actual incoming low carry l in {0,1}. Propagate low carries through the last two ordinary labels. At the even center the high carry entering the innermost ordinary pair equals the final low carry. At an odd center it is floor((2z+final low)/10), and the actual center output digit is the remainder modulo10. Backward propagate high carries through both ordinary cells. Obtain actual emitted low/high digits d0,d1 and e0,e1, and actual odd center output c if present.

For F the next terminal pair labels are [d0+e0,d1+e1], with center c if odd. A terminal mismatch is witnessed iff either pair differs in its two emitted digits.

For G even→odd the next last two ordinary labels are [d0+p,d1+e0], where p is the high output of the preceding ordinary cell (adversarial 0..9); the new center digit is e1. A terminal mismatch is witnessed on those emitted ordinary pairs.

For G odd→even there is one extra actual innermost pair from the old center. Keeping only the new last two labels gives [d1+e0,c+e1], no center. The unobserved preceding high digit affects only a discarded outer terminal pair; ignore it even as a potential safety witness. The two known pairs witness a mismatch iff d1≠e0 or c≠e1.

These formulas include the real shift of pair alignment at growth and the literal center. Every actual next projected state is included among these adversarial choices, without any requirement that independent choices could arise from one common finite interior. The attached adapter sanity checker validates the formulas and safety witness on 1000 deterministic actual integer additions (widths8..14). The general justification is the actual carry equations and index projection above.

## Greatest safe set and finite-seed criterion

A state survives if for every allowed head inward bit, terminal low bit, and relevant pending high digit, at least one emitted head or terminal pair witnesses nonpalindromicity, AND the successor is in the surviving set. Start with all states and iterate this monotone greatest-fixed-point deletion.

Had any state survived, realize it by the literal finite number described above. By induction every actual successor remains in the set and is nonpalindromic, because its real independent/correlated carry choices are among the adversarial options. If the original realization happens to be palindromic, take its first actual successor as the positive seed. This would be a genuine existence proof without fixing a periodic cap/calendar or requiring the adversarial choices to be realizable.

The terminal size two is minimal to get a robust mixed-category terminal mismatch: a single ordinary pair at an even terminal can always be made an equal emitted pair in an F by choosing the matching low incoming carry (choose low0 for strict-low, low1 for strict-high, either for q9). No larger-state sweep was performed.

## Exact result

The complete greatest-set counts are

    71478, 53322, 22080, 11396, 3122, 270, 0.

All states die by round six; work557875 successor membership checks, no resource cap, no witness. Independent replay of the exact checker matched. This rules out this particular minimal robust two-ended abstraction only. In particular a head choice sequence allowed independently of the interior may itself be unrealizable, and an actual safe trajectory can depend on those excluded correlations. No decimal Lychrel existence proof or general no-go follows. This is not a Lean kernel certification.
