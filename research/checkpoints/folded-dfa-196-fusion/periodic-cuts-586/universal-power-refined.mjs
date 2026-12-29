// Constructive check of the cubic universal-power argument.
// The input records colors at every block boundary, including both ends.
// The returned indices of retained copies must increase strictly.
function check(condition) {
  if (!condition) throw Error('Universal power witness failed')
}

function subsequence(colors, k, n) {
  const m = colors.length - 1
  const reserve = k * (k - 1) ** 2
  check(k >= 1 && n >= reserve && m >= n)
  check(colors.every(c => Number.isInteger(c) && c >= 0 && c < k))
  for (let i = 1; i <= k; ++i) check((m - n) % i === 0)
  const loops = Array.from({ length: k + 1 }, () => [])
  for (let start = 0; start < reserve; start += k) {
    const seen = new Map()
    for (let i = start; i <= start + k; ++i) {
      const c = colors[i]
      if (seen.has(c)) {
        const j = seen.get(c)
        loops[i - j].push(j)
        break
      }
      seen.set(c, i)
    }
  }
  const d = k === 1 ? 1 : loops.findIndex(row => row.length >= k - 1)
  check(d > 0)
  let target = m - n
  const buffer = []
  let next = reserve
  while (target >= k * d) {
    while (buffer.length < k * d) {
      check(next < m)
      buffer.push(next++)
    }
    const seen = new Map()
    let removed = false
    for (let i = 0; i <= k * d; ++i) {
      const c = i === 0 ? colors[reserve] : colors[buffer[i - 1] + 1]
      const key = c * d + i % d
      if (seen.has(key)) {
        const j = seen.get(key)
        check((i - j) % d === 0 && i - j <= target)
        buffer.splice(j, i - j)
        target -= i - j
        removed = true
        break
      }
      seen.set(key, i)
    }
    check(removed)
  }
  check(target % d === 0 && target / d < k)
  const drop = new Set()
  for (const j of loops[d].slice(0, target / d)) {
    for (let i = j; i < j + d; ++i) drop.add(i)
  }
  const keep = []
  for (let i = 0; i < reserve; ++i) if (!drop.has(i)) keep.push(i)
  for (const i of buffer) keep.push(i)
  for (let i = next; i < m; ++i) keep.push(i)
  return keep
}

// Independently validate the painted subsequence and both endpoints.
let cases = 0
function verify(colors, k, n) {
  const keep = subsequence(colors, k, n)
  check(keep.length === n)
  let end = 0
  for (const edge of keep) {
    check(end <= edge && edge + 1 < colors.length)
    check(colors[end] === colors[edge])
    end = edge + 1
  }
  check(colors[end] === colors[colors.length - 1])
  ++cases
}

let seed = 586
function random(k) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0
  return Math.floor((seed / 4294967296) * k)
}

for (const p of [0, 2, 4, 6, 8, 10, 12, 14]) {
  const m = 2 + p
  for (let mask = 0; mask < 2 ** (m + 1); ++mask) {
    verify(Array.from({ length: m + 1 }, (_, i) => (mask >>> i) & 1), 2, 2)
  }
}
for (let p = 0; p < 8; ++p) verify(Array(p + 1).fill(0), 1, 0)
const exhaustive = cases
const gcd = (a, b) => b === 0 ? a : gcd(b, a % b)
let period = 1
for (let k = 1; k <= 10; ++k) {
  period = (period / gcd(period, k)) * k
  for (let j = 0; j < 60; ++j) {
    const n = k * (k - 1) ** 2 + j % 4
    const m = n + (1 + random(4)) * period
    verify(Array.from({ length: m + 1 }, () => random(k)), k, n)
    const d = 1 + j % k
    verify(Array.from({ length: m + 1 }, (_, i) => i % d), k, n)
  }
}
console.log({ exhaustive, other: cases - exhaustive, cases })
