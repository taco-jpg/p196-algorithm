# Replay instructions

Run from this directory with a C++17 compiler.

```sh
for x in controlled center synchronize physical exterior; do
  g++ -O3 -std=c++17 "$x.cpp" -o "$x"
done
./controlled 4
./controlled 5
./exterior 4 90 1200 3
./center 4 5 0 2000000
for k in 1 2 3 4; do ./synchronize "$k"; done
./physical 4 6122 1000000000
./physical 5 6122 10000000 104729
```

Intermediate graphs are written to /tmp. The character encoding of a
folded coefficient is ASCII 48+q. Center -1 is even width. The final
stride-based width-five scan is deliberately partial: 10,000,000 starting
roots, 13,429,149 visited states out of 181,406,832, no cycle found.
This is not an exhaustive width-five exclusion. The capped center graph
and period-five exterior runs likewise do not exclude larger families.
No claimed Lean compilation or existence certificate.
