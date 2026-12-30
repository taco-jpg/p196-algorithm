# Candidate original20 seven-prefix obstruction

Status: manually checked symbolic continuation only. No Lean source, compiler, solver, census or native verification is claimed for this new obstruction. Existing complete A1 backward source4a37fcc5 remains unchanged.

## Intended generic target

Original caps 和 independent b=0/80/160 appear to exclude actual20.take7=[12,15,9,3,12,9,2]. This would remove the first retained A1 prior from4a37fcc5, after an actual20 adapter derives that prefix. No A3 branch is used.

## Existing original16–19 core

The complete13994 source has a reusable original16–19 core before its fourth13 specialization. From target20 first three[12,15,9], the same rows give19second7/H19(2)=1 和19third9/14 withH19(3)=1. Its accepted moving16 regular-nine argument retains the two correlated histories:
19third9,18=[1,15,12,...],17=[10,7,6,...]/H17(3)=0;
or19third14,18=[1,15,17,...],17=[10,7,8,...]/H17(3)=1.
The original16 second2/11 和 third5/14 choices remain paired with those same rows. No old fourth13 conclusion can be reused for the new target20fourth3.

## New19 inversion

Target20fourth3 gives19fourth11, withH19(4)=1 in the19third9 branch 和0 in the19third14 branch. Target20fifth12 then gives19fifth15/H19(5)=1 or5/H19(5)=1 respectively.

Target20sixth9 和 seventh2 leave:
A:19=[6,7,9,11,15,14,0],H19(6)=0,H19(7)=1;
B:19=[6,7,14,11,5,9,11],H19(6)=1,H19(7)=0;
C:19=[6,7,14,11,5,14,10],H19(6)=1,H19(7)=1.
The19sixth9/H19(6)=1 crossing is retained in B.

## Excluding A 和 C using18

A has18third12. Target19fourth11 forces18fourth8/17, then target19fifth15 forces18fifth7/16, then target19sixth14 forces18sixth7/16. Its next high summand is at least6, contradicting target19seventh0.

B/C have18third17. Target19fourth11 forces18fourth3/12, then target19fifth5 forces18fifth2/11. The next output is at most12, so target19sixth14 in C is impossible. B survives and further fixes18sixth7/16 from target19sixth9, then18seventh4/13 from target19seventh11.

Thus only B remains. Since actual19seventh11 differs from all three scalar19 tails16/10/4, width7 is impossible. The original target20.take7 supplies width>=7, so width>=8 is derived internally.

## Closing B with17 和16

The surviving core fixes17third8/H17(3)=1. Actual17→18 then maps18fourth3/12 to17fourth11/H17(4)=1 or16/H17(4)=0. Original moving16 has second2/11,third5/14,fourth3/12 from target17third8; its next output is at most13. Therefore17fourth16 is impossible, leaving17fourth11 和18fourth3. The same16 equation fixes16fifth8/17.

Target18fifth2/11 gives17fifth10/H17(5)=1 or15/H17(5)=0. If17fifth10, target18sixth7/16 gives17sixth13/H17(6)=0 or17/H17(6)=1. But the same16 fifth-coordinate inversion gives16sixth2/11, whose next output is at most12. This removes17fifth10.

Therefore17fifth15/H17(5)=0 和18fifth11. The same16 inversion gives16sixth7/16, so its next output is at least6. Target18sixth7/16 would give17sixth3/H17(6)=0 or7/H17(6)=1; only7 remains, with18sixth16.

Finally target18seventh4/13 gives17seventh12/H17(7)=0 or16/H17(7)=1. But original16→17sixth7 forces either16seventh0 with H16(6)=0 and H16(7) still unspecified, or16sixth16,16seventh9/H16(7)=1. In the former case the next high summand is H16(7)<=1, so the whole next output17seventh is at most10. In the latter the next high summand is(9+1)%10=0, so the output is at most9. Both contradict12/16.

## Ports 和 pending work

All high carries in this argument denote the actual original row at the displayed depth. The final source16 low carry is0 in its seventh0 branch 和1 in its seventh9 branch. The zero branch retains both H16(7) bits and has upper10; the ninth crossing gives upper9 in the other branch. No regular/dual theorem is newly applied at odd17/19, no arbitrary inlet is selected, 和 no extra public width premise is needed. The only nine-tail theorem proposed is the already-present original16 depth4 core from13994.

Formalization must copy/credit the complete existing core, replace only the downstream fourth-coordinate adapter, prove the displayed scalar domains, derive width8 from original19 tail, 和 retain every original source/carry correlation.

Historical note: initial symbolic blob86c76dd9eef30d67544c082745bda171e9960bf1 incorrectly named H16(7)=0 in the final seventh0 branch. The forced zero is H16(6); H16(7) remains bounded but unspecified. The corrected final upper10 still contradicts the required12/16. The initial blob is preserved, not a reviewed theorem.
