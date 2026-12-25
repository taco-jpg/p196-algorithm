function createLinkedChecker() {
  "use strict";

  // SOURCE ONLY: no invocation is authorized by this file.
  // All observations are arbitrary Nat values. Decimal strings and BigInt
  // preserve exact arithmetic beyond Number.MAX_SAFE_INTEGER.
  const PINS = Object.freeze({
    linkedSourceBlob: "c8a21826ed7d5e4493c9a2654bc31bd4ad0da251",
    linkedSourceSha256: "3ad46cd5357c7301366812bf6b9cdbda65712368bc6bf4c856c625614a26316f",
    oldBodySourceBlob: "992ad5107d8445dfcfe784dfb566fa8ccc1912ef",
    oldBodySourceSha256: "ea00fb3fdc35a647371be68124338c591de604f899a90432a8f425f25e410746",
    gapSourceBlob: "9041b8889b8b95ec76db0ca441e84a6fbe4bfdf9",
    gapSourceSha256: "d16b12cb69614fbf5a4b417818d5204817028fba5883ebaa88128c43f495a2f4"
  });

  const PAIRS = [];
  for (let v = 0; v < 19; ++v) {
    for (let k = 0; k < 2; ++k) PAIRS.push(Object.freeze({ v, k }));
  }
  Object.freeze(PAIRS);

  function nat(x) {
    if (typeof x === "bigint" && x >= 0n) return x;
    if (typeof x === "number" && Number.isSafeInteger(x) && x >= 0) {
      return BigInt(x);
    }
    if (typeof x === "string" && /^(0|[1-9][0-9]*)$/.test(x)) {
      return BigInt(x);
    }
    throw new TypeError("Expected a nonnegative exact integer or canonical decimal Nat string");
  }

  function vector(x, length, label) {
    if (!Array.isArray(x) || x.length !== length) {
      throw new TypeError(label + " must contain exactly " + length + " entries");
    }
    return Array.from(x, nat);
  }

  function ports(input) {
    if (input === null || typeof input !== "object") {
      throw new TypeError("Expected {a:[6 Nats], l:[5 Nats], h:[5 Nats]}");
    }
    return {
      a: vector(input.a, 6, "a"),
      l: vector(input.l, 5, "l"),
      h: vector(input.h, 5, "h")
    };
  }

  function small(x, bound) {
    return typeof x === "number" && Number.isInteger(x) && 0 <= x && x < bound;
  }

  function pairBound(p) {
    return p !== null && typeof p === "object" && small(p.v, 19) && small(p.k, 2);
  }

  function quotient(p) { return Math.floor((p.v + p.k) / 10); }
  function residue(p) { return (p.v + p.k) % 10; }

  function inInterval(left, right) {
    const r = residue(left);
    return r <= right.v && right.v <= r + 9;
  }

  function oddValue(p, high) {
    return residue(p) + Number((BigInt(p.v) + high) % 10n);
  }

  function evenValue(a, low, predecessor, high) {
    return Number((a + low) % 10n) +
      Number((BigInt(predecessor.v) + high) % 10n);
  }

  function oddGuards(v1, v2, v3) {
    if (10 <= v1 && v1 <= 14 && v2 === 2 * (v1 - 10) &&
        !(2 * (v1 - 10) + 1 <= v3)) return false;
    if (4 <= v1 && v1 <= 8 && v2 === 2 * v1 + 2 &&
        !(v3 <= 2 * v1 + 1)) return false;
    return true;
  }

  function gapGuard(v0, v1, v2, v3, k1) {
    const a = v0 < 9 ? v0 : v0 - 9;
    const b = Math.max(0, v1 - a);
    if (!(1 <= a && 6 <= b && b <= 9 &&
          10 <= v1 && v1 <= 13 && k1 === 0)) return true;
    return v2 + Math.max(0, 2 * b - 10) <= v3 && v3 <= v2 + 10;
  }

  // Literal translation of all sixteen old WitnessBody conjuncts.
  // No observed middle-odd equation is added.
  function oldBody(a, low, high, p) {
    if (p.length !== 5 || !p.every(pairBound)) return false;
    for (let i = 0; i < 5; ++i) {
      if (low[i] !== BigInt(quotient(p[i]))) return false;
    }
    for (const i of [0, 2, 4]) {
      if (a[i + 1] !== BigInt(evenValue(a[i], low[i], p[i], high[i]))) {
        return false;
      }
    }
    return inInterval(p[0], p[1]) &&
      p[2].v === oddValue(p[1], high[1]) &&
      inInterval(p[2], p[3]) &&
      p[4].v === oddValue(p[3], high[3]) &&
      oddGuards(p[1].v, p[2].v, p[3].v);
  }

  // These scan the SAME complete set of 38 bounded pairs.
  function evenPairs(a, next, low, high) {
    return PAIRS.filter(p =>
      low === BigInt(quotient(p)) &&
      next === BigInt(evenValue(a, low, p, high)));
  }

  function oddPairs(low, high, next, before) {
    return PAIRS.filter(p =>
      low === BigInt(quotient(p)) &&
      next === oddValue(p, high) &&
      inInterval(before, p));
  }

  function lowPairs(low, before) {
    return PAIRS.filter(p =>
      low === BigInt(quotient(p)) && inInterval(before, p));
  }

  function witnessShape(w) {
    return w !== null && typeof w === "object" &&
      Array.isArray(w.v) && w.v.length === 6 && Array.from(w.v).every(x => small(x, 19)) &&
      Array.isArray(w.k) && w.k.length === 5 && Array.from(w.k).every(x => small(x, 2)) &&
      Array.isArray(w.n) && w.n.length === 5 && Array.from(w.n).every(x => small(x, 19)) &&
      Array.isArray(w.j) && w.j.length === 5 && Array.from(w.j).every(x => small(x, 2));
  }

  // Full predicate check, independent of the pruning order.
  function linkedBody(input, w) {
    if (!witnessShape(w)) return false;
    const v = w.k.map((k, i) => ({ v: w.v[i], k }));
    const n = w.j.map((k, i) => ({ v: w.n[i], k }));
    if (!oldBody(input.a, input.l, input.h, v)) return false;
    if (!gapGuard(w.v[0], w.v[1], w.v[2], w.v[3], w.k[1])) return false;
    // Use the full H, not H mod 10, before taking this quotient.
    const linkedHigh = v.map((p, i) => (BigInt(p.v) + input.h[i]) / 10n);
    if (!oldBody(w.v.map(x => BigInt(x)), w.k.map(x => BigInt(x)), linkedHigh, n)) return false;
    return gapGuard(w.n[0], w.n[1], w.n[2], w.n[3], w.j[1]);
  }

  function verifyWitness(input, witness) {
    return linkedBody(ports(input), witness);
  }

  function* enumerate(input) {
    const x = ports(input);
    // Necessary consequences of the bounded witnesses, not extra premises.
    if (x.l.some(v => v > 1n) ||
        [1, 3, 5].some(i => x.a[i] > 18n)) return;

    const v0s = evenPairs(x.a[0], x.a[1], x.l[0], x.h[0]);
    const v2s = evenPairs(x.a[2], x.a[3], x.l[2], x.h[2]);
    const v4s = evenPairs(x.a[4], x.a[5], x.l[4], x.h[4]);

    for (const p0 of v0s) {
      for (const p2 of v2s) {
        for (const p1 of oddPairs(x.l[1], x.h[1], p2.v, p0)) {
          for (const p4 of v4s) {
            for (const p3 of oddPairs(x.l[3], x.h[3], p4.v, p2)) {
              const outer = [p0, p1, p2, p3, p4];
              if (!oldBody(x.a, x.l, x.h, outer) ||
                  !gapGuard(p0.v, p1.v, p2.v, p3.v, p1.k)) continue;

              const v = outer.map(p => p.v);
              const k = outer.map(p => p.k);
              const g = outer.map((p, i) => (BigInt(p.v) + x.h[i]) / 10n);
              const n0s = evenPairs(BigInt(v[0]), BigInt(v[1]), BigInt(k[0]), g[0]);
              const n2s = evenPairs(BigInt(v[2]), BigInt(v[3]), BigInt(k[2]), g[2]);

              for (const q0 of n0s) {
                for (const q2 of n2s) {
                  for (const q1 of oddPairs(BigInt(k[1]), g[1], q2.v, q0)) {
                    for (const q3 of lowPairs(BigInt(k[3]), q2)) {
                      if (!oddGuards(q1.v, q2.v, q3.v) ||
                          !gapGuard(q0.v, q1.v, q2.v, q3.v, q1.k)) continue;
                      const n4 = oddValue(q3, g[3]);
                      // n4 is forced; only its binary inlet remains free.
                      for (let j4 = 0; j4 < 2; ++j4) {
                        const q4 = { v: n4, k: j4 };
                        if (BigInt(quotient(q4)) !== BigInt(k[4])) continue;
                        // v5 is forced by the final even inner equation.
                        const v5 = residue(p4) + Number((BigInt(n4) + g[4]) % 10n);
                        const w = {
                          v: [...v, v5],
                          k: k.slice(),
                          n: [q0.v, q1.v, q2.v, q3.v, n4],
                          j: [q0.k, q1.k, q2.k, q3.k, j4]
                        };
                        if (linkedBody(x, w)) yield w;
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }

  function findFirst(input) {
    for (const witness of enumerate(input)) {
      return {
        status: "SUPPORTED_WITH_EXACT_WITNESS",
        supported: true,
        witness,
        exhaustedAllBranches: false,
        mathematicalStatus: "COMPUTATIONAL_ONLY_PENDING_LEAN"
      };
    }
    return {
      status: "UNSUPPORTED_AFTER_COMPLETE_FINITE_SEARCH",
      supported: false,
      witness: null,
      exhaustedAllBranches: true,
      mathematicalStatus: "COMPUTATIONAL_ONLY_PENDING_LEAN"
    };
  }

  return Object.freeze({ pins: PINS, enumerate, findFirst, verifyWitness });
}
