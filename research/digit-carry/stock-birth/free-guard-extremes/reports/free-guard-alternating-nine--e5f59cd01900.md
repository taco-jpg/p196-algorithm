# Free-guard alternating-extreme to nine relay

**Finite result only.** This extends the free-guard triple-stock birth by a fifth independent stock. The actual eight-clock GFFF GFFF path has true centers none,8,16,12,4,none,none,none,none and a high coefficient different from 11 at every row. It does not yet give an all-time cycle.

For independently arbitrary u,v,w,j,k, the exact endpoint shapes proved in the Lean source have these stock sequences (finite caps given as C*_* in the source):
- source: 9^(u+22), 9^(v+22), 9^(w+22), (0,18)^(j+11), (0,9)^(k+2);
- after four clocks: 9^(u+23), 18^(v+21), 0^(w+23), [1,8], 9^(2j+21), [11,16], 9^(2k+17), center4;
- after eight clocks: 9^(u+22), 18^(v+20), 0^(w+22), [15,9,4], 9^(2j+20), [18,14,17], 0^(2k+17), even.

The first G genuinely converts the independently pumpable (0,18) body into a long nine stock, retained through the eight clocks. Independently, the terminal (0,9) body becomes nine and then centered zero. The three singleton and two period-two full-port loops and true terminals are certified by the unchanged BlockCutMacro provider. This is a finite stock-regeneration mechanism; the target differs from the source.

The exact search marked an additional alternating-to-nine interior loop in the bidirectional guard graph, rather than fixing a cap width. The packet contains the actual 526-digit representative and all nine original arithmetic numerals and physical rows. 
