# Zero-arm incoming obstructions

Status: actual Lean source and complete imported audits are saved, but neither compiled nor independently accepted yet. These statements are not established results.

## [10,13,14,0]

For a nongrowing predecessor, successive folded scalar cells force first columns5 and6, with low carries0,0 and reflected carries0,1. The third output14 then forces predecessor column17, low carry1 and reflected carry0. The fourth output0 is incompatible with a scalar cell having low carry1 and reflected carry0: its equality is10a=2x+1+b with a=(x+1)/10 and b<=1.

For a growing predecessor, outer output10 forces predecessor head9, low carry0 and reflected carry1. The second output is then a single decimal remainder, so it cannot equal13.

The actual lift chooses the immediately preceding canonical row at k-1, using the existing width-growth and representation theorems. WidthW>=5 ensures the predecessor has at least four columns. No local witness is substituted for that orbit row.

## [1,6,12,U]

Outer1 excludes the nongrowing case. The growing predecessor head is10 with low carry1. Let a,b,c be the actual reflected carries at L-1,L-2,L-3. The second output6 forces predecessor second column5+9a; its low carry is a. The third output12 forces predecessor third column7+9b; its low carry is b. The fourth output is therefore
`(p3+b)%10 + (7+9b+c)%10`.
The first remainder is at most9; the second is at most8, hence U<=17. This excludes [1,6,12,18] and yields the stronger actual fourth-column bound.

## Correlated zero-arm consequence

For an actual row [10,13,5+9b,9c], with b,c binary and the already retained relation c<=b, inequality b!=c would force b=1,c=0. That is the forbidden row [10,13,14,0]. Thus b=c.

The longer proposed [10,13,5,11] backward chain remains unformalized and receives no theorem credit in this packet. Root owns that continuation. v1 separately owns the [1,6,15/16] incoming obstruction.

## Continuation

Run genuine source/API review and strict compilation with the accepted Foundation/PrefixObstruction providers. Preserve exact complete imported statements. Any Lean error must be repaired before acceptance. These files are outside the verified main Lean tree.
