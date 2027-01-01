# Mixed FGF extreme-stock birth and growth-nine inverse grammar (2027-01-01)

Status: paper proof of unrestricted local grammar and actual finite parameter-uniform births; independently executed integer controls; no Lean kernel run and no all-time witness. Original definitions in lean/P196/Foundations/LychrelDigitSums.lean unchanged. Read current main 43653645e2a438e8cd17893c12000a21a41fc2f3, repository README (unresolved), affine-run-existence-20261231 (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), and correlated-extreme-birth-grammar-20270101 (blob 729a65acc512e043668c7ef67336fd6f20afa960). This checkpoint extends the latter's FF construction to a mixed calendar, and derives the full ordinary growth-nine inverse grammar. Novelty relative to all parallel research is not asserted.

## Exact G-nine grammar, arbitrary width

Use ordinary folded input q in 0..18 and state (q,l,h), where l is low-side incoming and h high-side incoming (from center). C(q,c)=floor((q+c)/10), D(q,c)=(q+c)%10. A neighboring state (r,u,v) is physically compatible iff u=C(q,l), h=C(r,v). Under G the ordinary output at the latter column is D(r,u)+D(q,h). These equations exclude the special overflow and true-center positions, which are handled separately below.

For q != 9 let b(q)=1 if q>9, else 0, and s(q)=q-9*b(q). Then C(q,c)=b(q), D(q,c)=s(q)-b(q)+c for either bit c. Thus when both coefficients differ from 9, the G output equals s(q)+s(r) exactly, because u=b(q), h=b(r). The following four cases are disjoint and exhaustive for a compatible pair producing 9:
- q,r != 9: s(q)+s(r)=9.
- q=r=9: l!=h, and compatibility forces (u,v)=(l,h).
- q=9,r!=9: l=h and r=18*l.
- q!=9,r=9: u=v and q=18*u.

For the third case, h=b(r) and u=l. If h=0, D(q,h)=9, so D(r,l)=0 implies r=0,l=0. If h=1, D(q,h)=0 and D(r,l)=9 implies r=18,l=1. The fourth case follows by reversing the two columns and swapping low/high bits, or by the identical calculation. The second case follows from D(9,c)=9 if c=0, 0 otherwise. This proves the grammar without any width bound.

Consequences for a path of consecutive G output nines (including the one predecessor column on its left):
1. If any coefficient is nonzero mod 9, every coefficient is in the same nonzero residue pair {s,9-s} modulo 9. Residues alternate exactly and each column independently chooses its lift by adding 0 or 9. The entire path is locally admissible with the corresponding reset ports; the end ports must still be supplied physically.
2. The zero-residue component uses only 0,9,18. Adjacent non-nine columns alternate 0 and 18; a 9 with equal incoming bits can touch only the extreme 18 times that bit, and cannot touch another 9. A 9 with opposite incoming bits forces an entire path of 9s with identical ports.
3. In particular a homogeneous extreme input cannot directly create a long G-nine stock. Heterogeneous alternating residues or an existing opposite-port nine stock are necessary, except for the just-described extreme/9 component. This is an unrestricted local ancestry condition, not an obstruction to longer contact renewal.

There are exactly 146 compatible G-nine directed arcs among the 76 local states (128 nonzero-residue arcs and 18 zero-residue arcs). The included executable checks all 5,776 ordered pairs against the formula. Unlike finite-width testing, the proof by concatenation applies to any length.

## Genuine simultaneous G,F birth with independently correlated stocks

For n,m>=1 let A consist of 2n+1 coefficients with alternating residues 8,1,8,...,8, and B consist of 2m+1 coefficients with alternating residues 2,7,2,...,2. At every interior position independently choose either residue or residue+9. Fix the two endpoints of A to 8, and the two endpoints of B to 2. The two classes are genuinely different.

The full folded source and successive rows are:
- Q0 = [11] A [11] B [10], true odd center digit 0.
- Q1 = [2,10] 9^(2n) [10,4] 9^(2m) [3,1], even.
- Q2 = [5,1] 0^(2n) [1,9] 18^(2m) [6,2], even.

All three actual rows are safe. To realize Q0 choose left digit min(q,9), right digit max(0,q-9) at each pair, preserving actual central digit 0. The first pair is (9,2), hence positive and nonpalindromic. The terminal q=10 resets the low carry to 1 entering center; 2*0+1=1 emits center digit 1 and high carry 0. The first q=11 therefore gives overflow 1, least significant digit 1, and high-side digit 1 (the next q=8 resets the high incoming bit to 0). The new head pair is (1,1); the next actual pair is (high digit 1, low digit 9), witnessing nonpalindromicity despite the head equality. The endpoints of each alternating stock are fixed, so all transitions across guards are independent of the lifts. In order, ordinary boundary G output coefficients are 10,10,4,3; the final pair is 1+0=1 from the emitted center and high-side digit of q=10. The grammar gives all the interior 9s. This proves Q1 with the genuine even center; the old center is paired rather than retained.

For Q1 the head coefficient 2 receives high carry 1 from the guard 10; low incoming is 0. Thus no overflow, outer emitted digits 3 and 2 differ, and the new head sum is 5. The first nine stock has both ports 1 and becomes all zero; the second has both ports 0 and becomes all 18. Direct guard arithmetic yields Q2. Terminal coefficient 1 resets the carry to zero across the actual even central cut. Hence the formula is exact for the entire orthant n,m>=1 and all 2^(2n+2m-2) independent lift choices.

## Additional actual F predecessor: exact FGF birth

One selected lift family above is itself the image of a positive physical source, without any formal virtual guard:
- P = [5,14] (4,14)^n [5,1] (8,1)^m [5], true odd center 0.
- F(P) = Q0 with A=[8](10,8)^n and B=[2](16,2)^m, true odd center 0.
- G(F(P)) = Q1; F(G(F(P))) = Q2.

Here the notation F/G denotes the actual width-flat/width-growing step, not a freely selectable operation. An exact port-state decomposition for P, using (q,l,h), is
(5,0,1), (14,0,0), [(4,1,1),(14,0,0)]^n, (5,1,0), (1,0,0), [(8,0,0),(1,0,0)]^m, (5,0,0).
The adjacent low/high ports match by C. The terminal column sends low carry 0 into true center 0, emitting 0 and sending high carry 0 back. The first column sends no overflow and emits unequal digits 5,6. Flat output labels are 11,8,(10,8)^n,11,2,(16,2)^m,10, exactly Q0. Realize P by the same canonical split; its first pair is (5,0), so P is nonpalindromic. Q0 is safe both as a realization and as this actual output (first pair 6,5). Thus all four actual rows are nonpalindromic for independent, unbounded n,m.

This is a three-clock genuine stock-birth theorem, not a recurrence. The previous FF birth Q1 head [3,13] cannot be an immediate G output: new head sum 3 forces old q=12 (old q=2 cannot grow). Its high digit is at most 3, and the second output pair has other digit <=9, hence sum <=12. The new mixed family avoids that obstruction by using [2,10]. This is a global physical two-pair exclusion for that particular prior template, not for arbitrary stock birth.

## Decisive remaining obligation

The long output reserves in Q2 are 0 and 18, whereas the input P stocks are heterogeneous. The G-nine grammar proves they cannot recharge directly through a single homogeneous-to-nine growth edge. One must find physical contact(s) that reconstruct alternating residues (or the extreme/9 component with appropriate ports), and restore P or another closed FGF-compatible family with nondecreasing stock parameters. The previous isolated-wall erosion result prevents simply assuming arbitrary finite reserves survive all time. This work does not provide that contact or DecimalLychrelExistence. No Serotine registration attempted. No Lean executable locally; no Lean theorem or kernel verification asserted.

## Reproducible JavaScript audit

The following standalone Node script checks the exact pair grammar and two full-integer constructions. It uses ordinary integer reverse-and-add, without using the local carry model to generate actual outputs.

```js
const V=[];for(let q=0;q<19;q++)for(let l=0;l<2;l++)for(let h=0;h<2;h++)V.push([q,l,h]);
const C=(q,c)=>Math.floor((q+c)/10),D=(q,c)=>(q+c)%10;
function rule(a,b){let [q,l,h]=a,[r,u,v]=b;if(C(q,l)!==u||C(r,v)!==h)return false;
if(q!==9&&r!==9)return q-9*+(q>9)+r-9*+(r>9)===9;
if(q===9&&r===9)return l!==h;
if(q===9)return l===h&&r===18*l;
return u===v&&q===18*u;
}
let pairs=0,arcs=0;for(let a of V)for(let b of V){let [q,l,h]=a,[r,u,v]=b;let x=C(q,l)===u&&C(r,v)===h&&D(r,u)+D(q,h)===9;if(x!==rule(a,b))throw Error(JSON.stringify([a,b]));pairs++;arcs+=+x}
function fold(s){return Array.from({length:s.length>>1},(_,i)=>+s[i]+ +s[s.length-1-i])}
function stock(s,n,bit){return Array.from({length:2*n+1},(_,i)=>(i%2?9-s:s)+9*(i===0||i===2*n?0:bit()))}
function realize(q){return BigInt(q.map(x=>Math.min(x,9)).join("")+"0"+q.slice().reverse().map(x=>Math.max(0,x-9)).join(""))}
let state=123456789;function rnd(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n}
let rows=0,clocks=0;for(let j=0;j<2000;j++){let n=1+rnd(70),m=1+rnd(70);let A=stock(8,n,()=>rnd(2)),B=stock(2,m,()=>rnd(2));let Q=[[11,...A,11,...B,10],[2,10,...Array(2*n).fill(9),10,4,...Array(2*m).fill(9),3,1],[5,1,...Array(2*n).fill(0),1,9,...Array(2*m).fill(18),6,2]];let z=realize(Q[0]);for(let t=0;t<3;t++){let s=z.toString(),r=[...s].reverse().join("");if(s===r||s.length!==2*Q[t].length+(t===0?1:0)||fold(s).join()!==Q[t].join()||(t===0&&s[s.length>>1]!=="0"))throw Error(JSON.stringify([j,t,s,Q[t]]));rows++;if(t<2){z+=BigInt(r);clocks++}}}
console.log({pairs,arcs,rows,clocks});
function rep(a,b,n){return Array.from({length:2*n},(_,i)=>i%2?b:a)}
rows=0;clocks=0;for(let n=1;n<=40;n++)for(let m=1;m<=40;m++){
let Q=[[5,14,...rep(4,14,n),5,1,...rep(8,1,m),5],[11,8,...rep(10,8,n),11,2,...rep(16,2,m),10],[2,10,...Array(2*n).fill(9),10,4,...Array(2*m).fill(9),3,1],[5,1,...Array(2*n).fill(0),1,9,...Array(2*m).fill(18),6,2]];
let z=realize(Q[0]);for(let t=0;t<4;t++){let s=z.toString(),r=[...s].reverse().join("");if(s===r||s.length!==2*Q[t].length+(t<2?1:0)||fold(s).join()!==Q[t].join()||(t<2&&s[s.length>>1]!=="0"))throw Error(JSON.stringify([n,m,t,s,Q[t]]));rows++;if(t<3){z+=BigInt(r);clocks++}}}
console.log({rows,clocks});
```

Executed results (two independent JS calls):
```
{pairs:5776, arcs:146, rows:6000, clocks:4000}
{rows:6400, clocks:4800}
```
These are controls, not the basis for the all-width paper argument.
