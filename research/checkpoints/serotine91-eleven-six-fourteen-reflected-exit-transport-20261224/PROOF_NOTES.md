# Generic SAME-row reflected exit transport

Status: authored Lean source only; independent review and original native acceptance pending.

The three next reflected bits are the actual carries eta, theta, and phi. The source does not existentially replace them or assert that every local alternative is globally realizable.

For Ui<=5 the two U emission remainders do not wrap, giving Ti=2Ui+1+eta. The actual T reflected carry is1, so Ti+theta>=10. With eta,theta<=1 this forces Ui>=4. The existing nine transport handles Ui=9 without reproving that case.

| SAME coefficient case | T_i | R_i | Further reflected relation | Next low U/T |
| --- | --- | --- | --- | --- |
| U_i=9 | 9 | 9 | eta=0,theta=1,Rback_i=phi | 1/0 |
| U_i=4,eta=0 | 9 | 9 | theta=1,Rback_i=phi | 0/0 |
| U_i=4,eta=1 | 10 | theta | Rback_i=0 | 0/1 |
| U_i=5 | 11+eta | 2+2eta+theta<=5 | Rback_i=0 | 0/1 |

The two non-nine exits use the exact same U/T no-overflow emissions and R reflected recurrence. In the last two rows phi remains the actual next R carry; no relation phi=Rback_i is added. Only the first two rows preserve that relation.

The generic result has no actual196, future-palindrome, index10 or width18 claim. Root owns its subsequent actual attachment. No finite transition census or trajectory evaluation is used.
