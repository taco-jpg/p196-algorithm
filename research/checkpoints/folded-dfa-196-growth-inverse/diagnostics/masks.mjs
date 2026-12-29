function checkMasks() {
  function check(b) { if (!b) throw new Error("certificate arithmetic mismatch") }
  function digits(n) { return [...String(n)].map(Number) }
  function step(n) { return n + BigInt([...String(n)].reverse().join("")) }
  function fold(a) { return a.map((x,i) => x+a[a.length-1-i]) }
  function update(q) {
    let d=[],c=0;
    for (let x of q) {d.push((x+c)%10); c=+(x+c>=10)}
    if (c) d.push(c);
    return fold(d)
  }
  let a=196n, z=[];
  for (let i=0;i<=17;i++,a=step(a)) z.push(fold(digits(a)));
  const alphabet=[];
  for (let colors of [[8,7,7],[8,4,6,3,7,7]]) {
    for (let b=0; b<2**colors.length; b++)
      alphabet.push(colors.map((x,i) => x+9*((b>>i)&1)));
  }
  let count=0;
  for (let u of alphabet) for (let v of [[],...alphabet]) {
    let p=[16,...u,...v,18,14,1];
    check(z[16].join()==="16,18,14,1,0,1,14,18,16");
    check(z[17].join()==="7,16,14,6,1,1,6,14,16,7");
    let q=[...p,0,...p.slice().reverse()];
    const target=w=>w.length===0?[]:w.length===3?[15,15,14]:[15,12,10,9,10,14];
    let y=[7,...target(u),...target(v),16,14,6,1];
    check(update(q).join()===[...y,...y.slice().reverse()].join());
    let d=0n;
    for (let x of q) d=d*10n+BigInt(x);
    // d is the first ordinary sum of the symmetric coefficients.
    for(let i=1;i<4;i++) d=step(d);
    check(String(d)===[...String(d)].reverse().join(""));
    count++;
  }
  return {distinctBlocks:new Set(alphabet.map(w=>w.join())).size,checkedProducts:count};
}
console.log(JSON.stringify(checkMasks(), null, 2));
