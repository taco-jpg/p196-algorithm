# SAME seven-six-nine incoming profile

## Statement and scope

The single public endpoint has eleven explicit callers. It assumes a canonical actual row at time k, k >= 2, width W >= 5, a bit b <= 1, and prefix [7,6,9+5*b]. It returns the SAME canonical predecessor at k-1 with the complete column join, admissibility, growth clock, width, prefix and carry cuts. It is a necessary cover. Neither an occurrence nor a contradiction for the whole family is claimed.

The new module directly imports the public actual196_three_thirteen_impossible endpoint from the separately reviewed SevenSix provider. That provider is native pending when this packet is authored; original-object custody for this consumer is not established. Its public proof is not copied. All twelve copied private declarations have literal complete source bodies and immutable origins in REUSE_AND_DEPENDENCY_BINDINGS.json.

## Canonical predecessor and nongrowing branch

The copied canonical adapter selects one predecessor a at time k-1 and width L, with L >= 4 and a whole-column equality against the supplied target d. Every later cell and carry assertion refers to this same a and L.

If the predecessor is nongrowing, L=W. The copied first and second cell lemmas give the predecessor prefix [3,13]. Since k >= 2, that row has positive time; since L=W, its width is at least five. The exact imported public obstruction applies to this SAME canonical row. No independent witness or free clock is substituted.

## Growing branch and retained third-cell wrap

The remaining clock is one, so L+1=W. Existing exact head and second-cell proofs give prefix [16,9], low cuts1=1 and2=1, and reflected cuts1=0 and2=0.

Let x be the old third column, l the low3 carry, and h the reflected3 carry. Their actual constraints are:
- l=(x+1)/10;
- 0=(x+h)/10;
- (x+1)%10+9=9+5*b;
- x<=18 and l,h,b are bits.

For b=0, x+h<=9 and the remainder is zero. Hence x+1=10, giving x=9, l=1 and h=0. This wrap case is retained explicitly. For b=1 the remainder is five, giving x=4 and l=0, with either h=0 or h=1. Together these are x=9-5*b, l=1-b and h<=b.

This is the only new scalar implication. Its diagnostic evaluated 152 bounded assignments once, found three antecedents and no failure. That diagnostic is distinct from a Lean proof check or an actual-orbit claim. R126 separately hand-checked this implication; the assistance is disclosed and is not counted as independent full-source review.

## Shared-cut width constraints

The returned low cuts are [0,1,1,1-b]; the reflected cuts are [1,0,0,h].

At L=4, reflected cut2 is the same physical carry as low2, whose established values are zero and one. Therefore L>=5 and W>=6.

At L=5, reflected cut3 equals low2=1. Together with h<=b<=1, this forces b=1 and h=1.

At L=6, reflected cut3 equals low3=1-b. Together with h<=b<=1, this forces b=1 and h=0.

Thus b=0 excludes L=5 and L=6, yielding L>=7 and W>=8. No stronger unconditional width is asserted. The b=1 branch [16,9,4] is a potential later caller of corrected Sixteen at u=4, only with its stronger clock guard. The b=0 branch [16,9,9] remains open.

## Exact interface and evidence

API_BINDINGS.json preserves the complete raw and trimmed public type, literal imported audit, all eleven arguments, both paired origins and hashes. The raw source and audit types are identical. SOURCE_ASSEMBLY.json reconstructs the entire source. ADAPTATION_FRAMES.json records full before/after/inverse guide-declaration frames.

The author checker authenticates the exact donor source, audit and genuine R126 report; compares twelve whole private declarations; checks source assembly, full API/audit maps, cuts and guards; and records dependency status. Its 67 assertions are static checks, not native acceptance. Reproduction reruns only these static assertions and reads the saved scalar result without repeating the enumeration.

The current fixed six-module native selection is unchanged. This packet performs no native execution, original endpoint request, binary read, intake, production validator invocation or ref mutation.
