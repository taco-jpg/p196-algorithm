// Exact finite suffix diagnostics. Run with node control.mjs.
// No claim for arbitrary k or for unrestricted automata.
function diagnose(k, allowFlat) {
  const powers = 19 ** k
  const total = powers * 11
  const depth = new Uint16Array(total)
  const chosen = new Uint8Array(total)
  const nextDepth = new Uint32Array(total)
  const digits = new Uint8Array(2*k+2)
  const input = new Uint8Array(2*k+1)
  function check(b) { if (!b) throw new Error('physical replay failed') }

  // Slot zero means no center. Slot one means center coefficient zero.
  function unpack(i) {
    const c = Math.floor(i / powers)
    const n = 2*k + (c > 0 ? 1 : 0)
    if (c > 0) input[k] = 2*(c-1)
    let z = i % powers
    for (let j=0; j<k; ++j) {
      input[j] = input[n-1-j] = z%19
      z = Math.floor(z / 19)
    }
    return n
  }
  function normalize(n, a) {
    for (let j=0; j<n; ++j) {
      const d = input[j] + a
      digits[j] = d % 10
      a = Math.floor(d/10)
    }
    return a
  }
  function out(n, grow, v) {
    digits[n] = v
    const len = n+grow
    const t = Math.floor(len/2)
    let i = len%2 ? powers*(digits[t]+1) : 0
    let f = 1
    for (let j=t-k; j<t; ++j) {
      const x = digits[j]+digits[len-1-j]
      i += f*x
      f *= 19
    }
    return i
  }
  let count = 0
  for (let i=0; i<total; ++i) {
    const n = unpack(i)
    let low = true
    for (let j=0; j<n; ++j) low = low && input[j] <= 9
    if (low) { depth[i]=1; ++count }
  }
  const cumulative = [count]
  while (count < total) {
    let size=0
    for (let i=0; i<total; ++i) {
      if (depth[i]) continue
      const n=unpack(i)
      let code=0
      for (let a=0; a<=1 && !code; ++a) {
        normalize(n,a)
        // At odd input width, the new outermost pair is cropped.
        for (let v=0; v<(n%2 ? 1 : 10) && !code; ++v)
          if (depth[out(n,1,v)]) code=1+10*a+v
        if (!code && allowFlat && depth[out(n,0,0)]) code=21+a
      }
      if (code) {
        chosen[i]=code
        nextDepth[size++]=i
      }
    }
    if (!size) break
    count+=size
    cumulative.push(count)
    for (let j=0; j<size; ++j) depth[nextDepth[j]]=cumulative.length
  }
  // Replay every chosen edge with literal decimal integers at two widths.
  // The proof of arbitrary-width access is a separate Lean result.
  let tested=0
  function normalizedString(a) {
    let z=0n
    for (let i=a.length-1; i>=0; --i) z=10n*z+BigInt(a[i])
    return String(z)
  }
  for (let i=0; i<total; ++i) {
    if (!depth[i]) continue
    const n=unpack(i)
    const inner = Array.from(input.slice(0,n))
    for (const m of [3,9]) {
      if (depth[i] === 1) {
        const p = Array(m).fill(1)
        const s = normalizedString([...p,...inner,...p])
        check(s === Array.from(s).reverse().join(''))
        ++tested
        continue
      }
      const code = chosen[i]
      const grow = +(code<=20)
      const a = grow ? Math.floor((code-1)/10) : code-21
      const v = grow ? (code-1)%10 : 0
      const h = normalize(n,a)
      const x = 9*a+(v+10-(9*a+h)%10)%10
      const p = grow ? [...Array(m-2).fill(18),18*a,x]
                     : [...Array(m-1).fill(1),18*a]
      const full = [...p,...inner,...p.reverse()]
      const s = normalizedString(full)
      check(s.length===full.length+grow)
      const t = Math.floor(s.length/2)
      let actual = s.length%2 ? powers*(Number(s[t])+1) : 0
      let f=1
      for (let j=t-k; j<t; ++j) {
        actual += f*(Number(s[j])+Number(s[s.length-1-j]))
        f *= 19
      }
      check(actual===out(n,grow,v))
      check(depth[actual]+1 === depth[i])
      ++tested
    }
  }
  return {k,allowFlat,total,cumulative,tested}
}
for (const k of [1,2,3]) {
  for (const flat of [false,true]) console.log(JSON.stringify(diagnose(k,flat)))
}
