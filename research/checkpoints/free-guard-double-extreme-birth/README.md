# Free-guard double extreme-stock birth

Verified finite nine-clock path **GFFF GFFF G**, with five independent arbitrary natural parameters (u,v,w,j,k). This is a genuine two-18/two-zero birth mechanism in the original physical decimal reverse-add transducer, not an all-time recurrence.

At the even source, the exact finite caps in `shape0` enclose three nine stocks, then (18,0)^(j+10), then (0,9)^(k+7). The five independent pump loops are three singleton and two period-two cuts, at 57,130,205,229,249.

- At age4, the raw stocks are 9^(u+23),18^(v+21),0^(w+23),9^(2j+22),9^(2k+18), with guards [1,12,2] and [15], true odd doubled center4.
- At age8, they are 9^(u+22),18^(v+20),0^(w+22),9^(2j+21),0^(2k+18), with guards [9,14,6,0] and [7,8], true even center. The extra nine stock has both carry bits 0 at the G checkpoint, as certified by `tile_births`.
- At age9, they are 9^(u+21),18^(v+19),0^(w+21),18^(2j+20),0^(2k+17), with guards [10,4,11,6,9] and [16,15,8], true odd doubled center0. The inward second18 is a genuine new birth on the final G while the older first18 and both zero stocks retain their independent parameters.

Every one of the ten physical rows has a high coefficient different from 11. Both the source and endpoint shapes are proved for all five independent exponents with `BlockCutMacro.step_of_valid`. The new guard was obtained by an exact bidirectional physical product which also tracked the final left and right carry bits at the marked extra stock.

**Remaining gap:** the two18/two-zero endpoint still has different caps and stock types from the source. No repeatable physical reset or decimal Lychrel number is established. A concrete 530-digit representative and all ten exact integer rows are provided in the receipt.

## Files
- `FreeGuardDoubleExtremeBirth.lean`: final exact original Lean proof, 25 printed endpoints.
- `arithmetic-and-port-receipt.json`: original decimal seed and arithmetic rows, exact physical states and search witness.
- `polarity-guard-product.js`: finite actual guard search, including chosen matched00 row8 port.
- `dependencies.json`, `verification.txt`: unchanged original providers and independent strict/kernel/arithmetic receipt.
