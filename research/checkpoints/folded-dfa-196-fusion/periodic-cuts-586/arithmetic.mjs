// Run with node arithmetic.mjs. This is a bounded cross-check independent of Lean.
function requireFact(p) { if (!p) throw new Error("arithmetic mismatch") }
function reverse(n) { return BigInt(String(n).split("").reverse().join("")) }
function step(n) { return n + reverse(n) }
function fold(n) {
  const digits = [...String(n)].map(Number)
  const a = []
  for (let i=0; i<Math.floor(digits.length/2); ++i) {
    a.push(digits[i] + digits[digits.length-1-i])
  }
  const c = digits.length % 2 ? 2 * digits[(digits.length-1)/2] : null
  return {a,c}
}
// Coefficients encode one entire addition before carrying.
function fromPairs(a,c) {
  const all = a.concat(c === null ? [] : [c], a.slice().reverse())
  requireFact(all[0] > 0 && all.every(x => 0<=x && x<=18))
  requireFact(c === null || c % 2 === 0)
  return all.reduce((n,x)=>10n*n + BigInt(x), 0n)
}
const orbit = [196n]
for (let t=0;t<14;t++) orbit.push(step(orbit[t]))
for (const [t,x,a,c,d] of [[13,2,[2,2,6,14],16,6],[14,4,[4,4,13,9],14,5]]) {
  requireFact(JSON.stringify(fold(orbit[t])) === JSON.stringify({a,c}))
  for (let k=1;k<=100;k++) {
    let m=fromPairs(Array(k).fill(x).concat(a),c)
    for(let i=0;i<d;i++) m=step(m)
    requireFact(m===reverse(m))
  }
}
const alphabet = [0,1,2,3,10,11,12]
function* words(n) {
  if (!n) { yield []; return }
  for (const x of alphabet) for(const w of words(n-1)) yield [x,...w]
}
let count=0
requireFact(JSON.stringify(fold(orbit[2])) === JSON.stringify({a:[6,13],c:null}))
for (let i=1;i<=3;i++) for(let j=1;i+j<=4;j++) {
  for(const u of words(i)) if(u[0]>=10) for(const v of words(j)) {
    const m=fromPairs([...u,6,...v,13],null)
    const z=fold(m)
    requireFact(z.c===8 && z.a.every(x=>x<=9))
    const p=step(m)
    requireFact(p===reverse(p))
    ++count
  }
}
console.log("PASS: 200 power insertions and "+count+" two-block insertions")
