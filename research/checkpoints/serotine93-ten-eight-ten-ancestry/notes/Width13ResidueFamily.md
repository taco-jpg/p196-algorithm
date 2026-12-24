# Width13 residue family

Status: exact finite arithmetic exploration; not Lean-verified. No new control module, native process, or accepted-proof replay was used.

## Scope

The only paired words examined were

    [4,14,12,3,a,b,2h,b,a,3,12,14,4]

with 0 <= a,b <= 18, h = (1-a+b) mod 11, and 0 <= h <= 9.

For every physical realization, the residue identities are

    n mod 11 = (-1+a-b+h) mod 11
    n mod 9  = (33+a+b+h) mod 9.

One canonical realization is the decimal concatenation

    4993 | min(9,a) | min(9,b) | h | max(0,b-9) | max(0,a-9) | 0350.

Changing the physical split preserves both residues 和 the numeric orbit from step1 onward. The paired column3 equals3, so the initial value cannot be a palindrome under any physical split.

## Result

All328 allowed parameter pairs were examined exactly once:220 with nonzero residue modulo3, followed by the other108.

There was no candidate with all requested properties:
- growth clock00111000;
- first palindrome at ordinary time8;
- paired prefix(10,8,10) at time4;
- residue0 modulo11;
- nonzero residue modulo3.

Without the last restriction, exactly one parameter triple met the other conditions:

    (a,b,2h) = (6,3,18)
    seed = 4993639000350
    seed mod 11 = 0
    seed mod 9 = 6
    seed mod 3 = 0

Its exact trace is

    4993639000350
    5523648364344
    9958286827599
    19915573656198
    109081211208189
    1090883323389090
    2000716557269991
    4000344113439993
    7999687227869997

The postgrowth paired word at time5 is

    [1,9,9,9,16,11,6,5,5,6,11,16,9,9,9,1].

This result concerns only the specified family. It is not a generic residue exclusion or an actual196 orbit-avoidance theorem.

## Reproduction source

The two original passes separated n%3!=0 from n%3==0. Their union is the following single finite computation:

~~~javascript
const reverse = n => BigInt(n.toString().split("").reverse().join(""));
const columns = n => {
  const d = n.toString().split("").reverse().map(Number);
  return d.map((x, i) => x + d[d.length - 1 - i]);
};
const hits = [];
for (let a = 0; a <= 18; a++) {
  for (let b = 0; b <= 18; b++) {
    const h = ((1 - a + b) % 11 + 11) % 11;
    if (h > 9) continue;
    const digits = "4993" + Math.min(9, a) + Math.min(9, b) + h
      + Math.max(0, b - 9) + Math.max(0, a - 9) + "0350";
    let n = BigInt(digits);
    if (n % 11n !== 0n) throw Error("Residue identity failed");
    const trace = [n], growth = [];
    for (let t = 0; t < 8; t++) {
      const m = n + reverse(n);
      growth.push(m.toString().length - n.toString().length);
      trace.push(m);
      n = m;
    }
    const first = trace.findIndex(x => x === reverse(x));
    const target = columns(trace[4]).slice(0, 3).join(",");
    if (growth.join("") === "00111000" && first === 8
        && target === "10,8,10") {
      hits.push({
        a, b, c: 2 * h, seed: digits,
        mod9: Number(trace[0] % 9n),
        mod3: Number(trace[0] % 3n),
        trace: trace.map(String),
        postgrowth: columns(trace[5])
      });
    }
  }
}
~~~
