// Run with node reproduce-ranks.mjs. The printed rows are untrusted.
// HighTailQRank checks every complete predecessor row in Lean.
const initial = [[4,15,4,9,14,0],[4,15,4,9,14,4],[4,15,4,14,13,10],[4,15,4,14,13,14]]
const growing = [[18,1,9,0,8,2],[18,1,9,0,8,11],[18,1,9,0,17,2],[18,1,9,0,17,11]]

function predecessors(p) {
  const candidates = []
  function visit(i, low, high, previous, w) {
    if (i === p.length) {
      if (previous === null || [0,1].some(d => Math.floor((previous + d)/10) === high))
        candidates.push(w)
      return
    }
    for (let s = i === 0 ? 1 : 0; s <= 18; ++s) {
      for (const d of [0,1]) {
        const v = previous === null ? s : previous
        if (Math.floor((v+d)/10) !== high || (s+low)%10 + (v+d)%10 !== p[i]) continue
        visit(i+1, Math.floor((s+low)/10), d, previous === null ? null : s, [...w,s])
      }
    }
  }
  visit(0,0,0,null,[])
  if (p[0] >= 1 && p[0] <= 10) {
    const s = p[0] === 10 ? 9 : p[0]+9
    visit(1, Math.floor(s/10), 1, s, [s])
  }
  return candidates
}
function collect(roots) {
  const rows = new Map(), visiting = new Set()
  function rank(w,depth) {
    const k = w.join(',')
    if (rows.has(k)) return rows.get(k).rank
    if (depth === 0 || visiting.has(k) || rows.size >= 500) throw Error('incomplete '+k)
    visiting.add(k)
    const parents = predecessors(w)
    const r = Math.max(0,...parents.map(v => 1+rank(v,depth-1)))
    visiting.delete(k)
    rows.set(k,{word:w,rank:r,parents})
    return r
  }
  const ans=roots.map(w => rank(w,12))
  return {ans,rows:Array.from(rows.values())}
}
const lowRoots = growing.flatMap(w => predecessors(w).filter(v => v[2] === 9))
const result = collect([...initial,...lowRoots])
if (result.rows.some(({word:w})=>w[0]===w[5] && w[1]===w[4] && w[2]===w[3]))
  throw Error('short-width conflict missing')
console.log(JSON.stringify(result))
