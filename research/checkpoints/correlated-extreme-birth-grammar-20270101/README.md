# Exact correlated extreme-stock birth grammar (2027-01-01)

Status: unrestricted paper argument and executed independent arithmetic controls. No Lean 4.19 kernel run, no all-time witness. Original reverse10, step, orbit, IsLychrel and DecimalLychrelExistence in lean/P196/Foundations/LychrelDigitSums.lean unchanged. Read affine-run-existence-20261231 and normalized-extreme-wall-erosion-20270101. Main recent commit observed 97dc87d8557b0a128e58bd6d643e653e0575df0a; repository README still reports unresolved. Prior extreme birth work includes centered-stock-relay/dual-birth-gates.md and free-guard-double-extreme-birth. The contribution here is the exact inverse grammar and independent correlated source, not a claim that stock birth itself is new.

## Ordinary physical column model

Folded coefficients q_i are sums of actual paired digits, in 0..18, exterior to center. The low carry l_i enters from exterior and high carry h_(i+1) from center. Let
lo_i=(q_i+l_i)%10, hi_i=(q_i+h_(i+1))%10,
l_(i+1)=floor((q_i+l_i)/10), h_i=floor((q_i+h_(i+1))/10).
Ordinary F output is lo_i+hi_i; ordinary G output is lo_i+hi_(i-1). Restrict the statements below to ordinary paired columns, not the overflow or true-center closure. For the explicit full physical construction below width is even and both clocks are F; high incoming carry at the last coefficient equals the low outgoing carry there.

## Exact extreme-run ancestry, arbitrary widths

A double-zero column (lo_i=hi_i=0) has precisely three possible coefficient/incoming/outgoing port patterns:
q=0, both incoming 0, both outgoing 0;
q=9, both incoming 1, both outgoing 1;
q=10, both incoming 0, both outgoing 1.
Two adjacent double-zero columns require the rightward outgoing carry of the left to equal the right incoming low carry, and the leftward outgoing carry of the right to equal the left incoming high carry. The only compatible ordered pairs are (0,0) and (9,9). Hence any chain of at least two double-zero columns is homogeneous 0 with 00 ports, or homogeneous 9 with 11 ports.

For F, any output zero run of length r>=2 has precisely such a chain of length r at the same positions. For G, an output zero run on [a,b] of length r>=3 forces double-zero input columns [a,b-1], length r-1, because its outputs require lo_i=0 and hi_(i-1)=0. The remaining edge constraints are hi_(a-1)=0 and lo_b=0; with those, the chain is sufficient. For output 18, complement q->18-q and all carry bits; emitted digits become 9 minus the old digit. Thus replace 0 with 18 and interchange port bits. These are exact unrestricted statements. In particular, immediate creation of a long extreme reserve at a contact must use an already homogeneous extreme or a sufficiently long 9 precursor; an arbitrary heterogeneous collision cannot directly create one. This is not an exclusion of longer-time regeneration or of new stocks near the true center.

## Complete inverse grammar for a flat nine stock

Fix an arbitrary nonempty interval of q with genuine external low/high bits L,H. The F output is all 9 if and only if the following grammar accepts.

1. Every q is 4,9,14. Each has different incoming low and high bits (directly from the digit-sum equation).
2. Remove the 9s. Encode 4 as bit0 and 14 as bit1, and prepend L, append H. Call this sequence b_0,...,b_(s+1).
3. Every interior non-nine bit b_j satisfies b_(j-1) != b_(j+1).
4. Every nonempty removed 9 gap between adjacent bits (including the virtual boundary bits) requires those bits to differ.

Proof: 4 resets both outgoing carries to zero; 14 resets both to one; 9 transmits either bit unchanged. The low/high incoming bits at every non-nine position are therefore exactly its neighboring reset bits, and for every nine gap they are exactly the bits at its ends. All incoming pairs must differ, which proves necessity and sufficiency. With no non-nine positions the single gap requires L!=H. In particular the non-nine skeleton obeys b_(j+2)=1-b_j, so it is a truncation of a period-four skeleton, but the nine gaps can vary independently and nonperiodically. This is a whole-word characterization with disjoint coefficient/port regimes, not a bounded scan.

For two consecutive F clocks, any ordinary final zero run of length >=2 has an intermediate run identically 0 or 9. Its first predecessor is consequently either a homogeneous double-zero chain or the above nine grammar with the correct two-clock ports. Complement gives the analogous 18 result. This is a necessary and locally sufficient two-clock contact renewal target when the external physical ports and shared clocks are supplied.

## Actual simultaneous two-stock birth for arbitrary independent lengths

For bit b define W_b from k>=1 copies of [a,d,d,a], a=4+10b, d=18-a, inserting arbitrary numbers of 9s independently at each of the two a/d switches per copy. No insertion at equal-bit gaps. Its boundary bits b,b satisfy the grammar. For any n>=4 there is such a word of length n (take k=1 and put n-4 nines in the first switch); the source can also have arbitrary k and correlated skeletons.

Choose independently A=W_1, B=W_0 of lengths n,m. The following complete even-width folded rows occur under two actual flat clocks:
q0 = [1,16] A [16,2] B [2,16]
q1 = [3,13] 9^n [13,5] 9^m [5,13]
q2 = [7,7] 0^n [7,11] 18^m [11,7].

Realize q0 with left digit min(q,9) and right digit q-min(q,9), in their true mirrored positions. The first digit is 1 and last 0, so it is positive and nonpalindromic. The first A and B guards reset both directions to 1 and 0 respectively. The initial even center is exactly between the two digits of the terminal coefficient 16, which sends carry 1 across the central cut. Direct guard arithmetic gives q1; the outer coefficient 1 emits digits 1 and 2, and has no overflow. At the next clock both A guards 13 reset to 1, both B guards 5 reset to 0, so their entire nine stocks become 0 and 18 respectively. The terminal coefficient 13 sends carry1 across the true even central cut. Direct guard arithmetic gives q2. The outer coefficient 3 emits digits3 and4, without overflow. Hence both outputs are safe in the original ordinary sense and both parameter domains are unrestricted n,m>=4. There is no chosen or virtual center.

This is a genuine all-width finite stock-birth family, not a recurrence. After birth the two stocks have the exact connector [7,11]; their later physical interaction is not controlled by this proof. The previous isolated-wall erosion result shows why they cannot simply be assumed to survive forever. The useful new target is a contact that reconstructs the inverse grammar with sufficiently long alternating reset skeleton and correctly paired boundary ports, or returns to a different known safe family. No such return has been established. Large independently chosen source lengths alone cannot imply an actual finite Lychrel seed.

## Reproducible checks

Execute the following JavaScript as a standalone Node script. It enumerates short local words and port pairs to check the grammar and extreme ancestry; the proof above, rather than that bound, provides unrestricted scope. It separately constructs genuine integers and applies n+reverse(n) for two clocks, including both true even centers, independently variable nine gaps and exact output folds.

```js
function audit(){
  function ports(q,l,h){let n=q.length,L=[l],H=Array(n+1),lo=[],hi=[];H[n]=h;
    for(let i=0;i<n;i++){let x=q[i]+L[i];lo[i]=x%10;L[i+1]=Math.floor(x/10)}
    for(let i=n-1;i>=0;i--){let x=q[i]+H[i+1];hi[i]=x%10;H[i]=Math.floor(x/10)}
    return {lo,hi,L,H}}
  function grammar(q,l,h){if(q.some(x=>![4,9,14].includes(x)))return false;
    let pos=[-1],b=[l];for(let i=0;i<q.length;i++)if(q[i]!==9){pos.push(i);b.push(+(q[i]===14))}
    pos.push(q.length);b.push(h);
    for(let j=1;j<b.length-1;j++)if(b[j-1]===b[j+1])return false;
    for(let j=0;j<b.length-1;j++)if(pos[j+1]-pos[j]>1&&b[j]===b[j+1])return false;
    return true}
  let words=0,extremeIntervals=0,grammarPositive=0;
  function go(q,n){if(n){for(let i=0;i<19;i++)go([...q,i],n-1);return}
    for(let l=0;l<2;l++)for(let h=0;h<2;h++){
      let {lo,hi}=ports(q,l,h),F=q.map((_,i)=>lo[i]+hi[i]),G=q.map((_,i)=>i?lo[i]+hi[i-1]:-1);words++;
      let yes=F.every(x=>x===9);if(yes!==grammar(q,l,h))throw Error("grammar");grammarPositive+=+yes;
      for(let g=0;g<2;g++){let y=g?G:F;
        for(let a=g;a<q.length;a++)for(let b=a+(g?2:1);b<q.length;b++){
          let e=y[a];if((e!==0&&e!==18)||y.slice(a,b+1).some(x=>x!==e))continue;
          let u=q.slice(a,b+1-g);if(![e,9].includes(u[0])||u.some(x=>x!==u[0]))throw Error("ancestry");
          extremeIntervals++}}
    }}
  for(let n=1;n<=4;n++)go([],n);
  function make(bit,k,s){let a=bit?14:4,b=18-a,w=[];for(let j=0;j<k;j++)w.push(a,...Array(s()).fill(9),b,b,...Array(s()).fill(9),a);return w}
  function realize(q){return BigInt(q.map(x=>Math.min(x,9)).join("")+q.slice().reverse().map(x=>Math.max(0,x-9)).join(""))}
  function fold(s){return Array.from({length:s.length>>1},(_,i)=>+s[i]+ +s[s.length-1-i])}
  let state=1729;function rnd(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n}
  let actualRows=0,actualClocks=0;for(let i=0;i<1000;i++){
    let A=make(1,1+rnd(12),()=>rnd(12)),B=make(0,1+rnd(12),()=>rnd(12)),n=A.length,m=B.length;
    let rows=[[1,16,...A,16,2,...B,2,16],[3,13,...Array(n).fill(9),13,5,...Array(m).fill(9),5,13],[7,7,...Array(n).fill(0),7,11,...Array(m).fill(18),11,7]];
    let x=realize(rows[0]);for(let t=0;t<3;t++){let s=x.toString(),r=[...s].reverse().join("");if(s===r||s.length!==2*rows[t].length||fold(s).join()!==rows[t].join())throw Error("actual "+t);actualRows++;if(t<2){x+=BigInt(r);actualClocks++}}
  }
  return {words,grammarPositive,extremeIntervals,actualRows,actualClocks}
}
console.log(JSON.stringify(audit(),null,2));
```

Executed result:
```json
{
  "words": 550240,
  "grammarPositive": 58,
  "extremeIntervals": 4658,
  "actualRows": 3000,
  "actualClocks": 2000
}
```

No Lean theorem is asserted. No changes to the original definitions. No agent registration attempted. Next decisive obligation: use the complete inverse grammar to identify an actual contact whose output has two sufficiently long reset skeletons and feeds physical FF with the required ports, with an affine nondepleting parameter update and safe intermediate rows. Alternatively, prove that a stronger correlated macro covers all parameter contact faces and closes. This checkpoint does not establish DecimalLychrelExistence.
