# Strict U5 return to the SAME-selected finite boundary

## Scope

The complete `selected_odd_one_ten_terminal_departures` result 和 all 29 original arguments remain the first conjunct of the new selected theorem. The extension concerns only its existing strict U5 stop. The U4 branch, the U6 terminal at SAME selected with Q10, all previous equality arms, 和 every original finite-stop record remain available.

Let the existing stop be `p`, with `j=p+1`, `k=j+1`, 和 `n=k+1`. The original growing row is `e`, the current row is `u`, their widths satisfy `L=E+1`, 和 the three unchanged-width descendants are `T`, `R`, 和 `Q`. All reflected carries below refer to those actual rows. No new future-Q premise, room premise, free carry bit, or U9 premise is added to the 29-argument caller.

## The immediate selected equality is retained

The old `OddFiveTerminalFollowing` conclusion already returns the complete point at `j`, its matched ancestor, 和 this alternative:

* `j<selected`, `u j=10`, `Q j=9`; or
* `j=selected`, `u j=11`, `Q j` equal to 10, 11, or 14.

The second alternative is returned directly. The full old following predicate stays in the result, so its correlated T/R values, inward carries, outgoing carries, 和 E7/E16 alternatives are preserved rather than reduced to the displayed Q values.

## The strict row fixes the next mask

For `j<selected`, the old four-row predicate 和 `u j=10` give the unique supplied row

| Column | U | T | R | Q | U inward | T inward | R inward |
|---|---:|---:|---:|---:|---:|---:|---:|
| j | 10 | 1 | 4 | 9 | 1 | 1 | 1 |

Its actual outgoing carries are `(1,0,0)`. Therefore `k=j+1` has low mask `100` 和 reflected mask `111`. The old matched E relation gives

\[
e_j=6+9\alpha,\qquad c_e(k)=\alpha,
\]

where `alpha` is the actual E reflected carry at `j`.

Strictness gives `k≤selected<E`; no additional physical room is assumed. The exact growing-column identity is

\[
u_k+10\alpha=d_k+(6+9\alpha)+\beta.
\]

Since `d_k≤9` 和 `beta≤1`, this implies `u k≤16`.

## Reuse of the old scalar does not change the actual Q mask

The literal private `bounded_low_one_zero_one_scalar` is copied from the saved SeventeenNineFollowing source. Its U/T equations 和 three reflected carries match the new point, but its final Q expression uses R-low 1. The actual new point has R-low 0.

The copied scalar is therefore instantiated with the explicit auxiliary value

\[
q_{\mathrm{aux}}=(R_k+1)\bmod10+(R_k+\phi)\bmod10.
\]

Its final equation is reflexivity. No public point with the wrong R-low premise is called. The scalar yields `R k=9`, `theta=phi=1`, 和 the two correlated alternatives below. The actual Q is derived separately from its own low-zero emission:

\[
Q_k=R_k\bmod10+(R_k+\phi)\bmod10=9.
\]

| U | T | R | Actual Q | U inward | T inward | R inward | Next low mask |
|---:|---:|---:|---:|---:|---:|---:|---|
| 14 | 9 | 9 | 9 | 0 | 1 | 1 | 100 |
| 16 | 14 | 9 | 9 | 1 | 1 | 1 | 110 |

The new physical point retains both rows. The DATA program checks these supplied rows directly; it performs no scalar assignment census.

## Actual ancestor history removes U16

Both rows have actual `Q k=9`. With `k≤selected` 和 the unchanged selected-Q exit cover, this forces `k<selected`. Thus `n=k+1≤selected<E`, with equality at `n` retained.

If `u k=16`, the same growth identity 和 `d_k≤9` force `alpha=0`, `beta=1`, 和 `d_k=9`. The actual E column equation 和 bound `e k≤18` then force `e k=9` 和 E next-low 0. The reflected E equation forces E inward carry 1. These facts are proved by a small arithmetic lemma from the actual equations; they are not free scalar hypotheses in the public theorem.

At `n`, the exact E growth balance has previous coefficient 9 和 previous reflected carry 1. It gives `u n≤9`. But the U16 row supplies actual U-low 1, U-back 1, 和 T-back 1 at `n`. The existing nine-argument public theorem `actual_one_low_two_reflected_carries_lower_fourteen` gives `14≤u n`. This is the required contradiction. Its public API needs no T-low, R-low, or future-Q cover.

## U14 returns to the existing finite corridor

The remaining row is `U/T/R/Q=(14,9,9,9)` with inward `011`. The literal matched-incoming helper uses previous base 6 和 current offset 8. It gives both aliases

\[
(e_k,\beta,c_e(n))=(8,0,0)\quad\text{or}\quad(17,1,1).
\]

The actual outgoing low mask at `n` is `100`; its reflected mask is `011`. Together with the matched E history, these are exactly the eight fields of `Frame e u E L n 8`.

The new result explicitly retains `n≤selected`, `n<E`, 和

\[
selected-n<selected-p.
\]

The existing public `first_non_nine_reduced` theorem is applied once, with its complete 20-argument contract, the SAME selected index, 和 the original Q-prefix restricted to the new cursor. The new `OddFiveReturnFrontier` definition is the literal complete result of that supplier. It includes the first departure witness, full prefix, matched frame, all correlated BoundaryRows, 和 all three reduced alternatives:

* a strict base-8/U8 departure;
* a strict base-1/U4 departure;
* U8 at SAME selected.

This supplies a finite return with a smaller SAME-selected distance. It does not assert a closed global induction or occurrence of every locally necessary row.

## Source/API 和 evidence status

The source has three public endpoints with 15, 18, 和 29 explicit arguments. The audit contains complete literal type examples for all three, followed by their three axiom queries. Every named predicate is expanded with capture-avoiding renaming, including both binders in `exists j b`.

Fifteen private declarations are copied exactly with source/declaration pins: thirteen from the immediate parent, one from its current OneTen R1 dependency, 和 one from the saved SeventeenFollowing source. The NoTen lower bound 和 FirstDeparture finite proof are reused through their existing public APIs.

The current parent dependency is the genuine OneTen R1 source `46f00954d43d47ce075155c2f9c2d01e85b59efd`, bound by the preserved `61a6ba70` API record. The parent's genuine 533+23 source review is retained for its exact original source. Neither record is relabeled as native acceptance of this new source.

Only source construction, direct checks of supplied rows, full-type reconstruction, 和 DATA reproduction are executed here. Native compilation, same-object kernel replay, imported-audit execution, 和 final admission remain with Root.
