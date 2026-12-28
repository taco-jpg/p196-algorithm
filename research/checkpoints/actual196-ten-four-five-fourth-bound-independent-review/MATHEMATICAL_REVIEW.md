# Independent [10,4,5] fourth-bound review

Source/API review passed; native compilation remains pending. Parent Task22 is not upgraded by this review.

## Full physical and actual scope

The physical endpoint assumes an admissible input of width L>=4 with only next-column prefix [10,4,5], and concludes fourth<=17. The actual endpoint assumes a canonical orbit196 row at width W>=5 with that prefix; it adds no exact fourth hypothesis.

## Nongrowing paired carries

The first three complete NgCell equations yield source[5,2,2], low carries[0,0,0,0] and reflected carries[0,0,0,1]. The fourth cell is NgCell x 0 1 y a b with both quotient equations and x<=18.

## The x9 wrap is retained

The saved old diagnostic contains [x,y,a,b]=[9,9,0,1]. For x>=10, a=1 and y+20=2x+b<=37, so y<=17. The source uses the complete abstract cell rather than discarding the wrap; the existing19-row census was read, not regenerated.

## Growing head and second source column

Head output10 forces source head9, low carry1=0 and reflected carry1=1. Second output4 and the reflected quotient force source second14 and low carry2=1. Both possible next reflected bits remain.

## Growing third column and bit relation

With a=(x+b)/10 and output5=(x+1)%10+(14+a)%10, the proof derives x=9a and a<=b. Independent isolated arithmetic checks find exactly (x,a,b)=(0,0,0),(0,0,1),(9,1,1); these diagnostics supplement source review and are not Lean acceptance.

## Growing fourth cap

The low fourth incoming carry is a. The reflected fourth contribution (9a+b)%10 is at most1, while the other remainder is at most9. Therefore this entire growing branch has fourth output<=10, implying the public common bound17.

## Actual lift keeps the same predecessor

Canonical width bounds establish a positive clock. The existing immediate-predecessor helper supplies its complete pointwise nextColumns join; the physical bound is applied to that same predecessor and transported at index3. No witness or clock is substituted.

## Same-q width and exclusion

The parent keeps W>=6, so its same q@((k-1)-1),W-1 has width>=5. Under u=1, existing guards give a=0 and b<=c. Unequal bits force b=0,c=1, making that same q prefix[10,4,5,18], contradicting its newly proved actual fourth<=17.

## Complete interface extension

The entire2355-byte parent raw type is a literal prefix of the2387-byte result. The exact32-byte suffix adds only u=1 -> b=c inside the retained q/a/b/c/t scope. All eleven callers, both complete joins, carries, quotient equations and u=0 alternatives remain.

## Reuse and verification limits

Eleven private utilities match the full a71ec donor literally. R134's donor genuine102/0 is separately attributed. The immediate parent Task22 has author checks but its own genuine/native review is still pending. This packet reviews its consumed whole interface and same-witness attachment, without upgrading the parent's status. No new source correction or Lean acceptance is claimed.
