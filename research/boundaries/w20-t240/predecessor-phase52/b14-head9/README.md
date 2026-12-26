# Terminal48B14Head: separate continuation beyond frozen18/23

## Verification boundary

This is a complete excluded Lean source candidate. No compiler, official kernel replay, axiom audit, native query, solver or census was run for this packet. Frozen18 and frozen23 sources are unchanged. The direct imports Terminal48B14Back and Terminal44B14Boundary remain source-reviewed candidates; their acceptance is not assumed. MovingNineTail is reused from its accepted proof.

The one proposed registered endpoint is:

    caps_phase48_b_fourteen_forces_head_nine
      (width : Nat) (rows : List (List Nat))
      (hc : capsB width rows = true)
      (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
      (h48 : (rows.getD (b + 48) []).take 5 = [7,12,5,1,14]) :
      (rows.getD (b + 45) []).getD 0 0 = 9

There is no condition on row49 or53, no global width premise, and no independent guessed carry.

## Novelty and reuse audit

The accepted HeadDomains module's caps_head_domain gives only the head alternatives4/9 at45. The existing PrefixWindow45Data definition domain45 explicitly retains all four head4 prefixes listed below; PrefixWindowForward definition forwardDomain at45 aliases that unchanged table. Its membership is a necessary restriction, not an extension certificate. The current ExceptionalPrefix results concern different47..53 saved prefixes. The pending B14Back actual history stops its earlier inverse information at46. Terminal44B14Boundary already excludes [4,7,13,1], and its endpoint is used directly.

A scoped repository search for the new B14/phase45 implication returned no matching existing theorem. This is a statement-level audit of the directly relevant sources, not a claim about every historical mathematical argument.

The private moving/stationary-output, list, guard and caps projections are credited copies of existing proof patterns. The accepted nine-tail induction is not duplicated.

## Full symbolic argument

Write Qs for the actual row at b+s and Hs(j), Ls(j) for that row's actual high and low normalization carries.

B14Back applied to Q48.take5=[7,12,5,1,14] gives width≥6 and Q46 first four [9,15,u,v], where u=6 or15 and v=4 or13. HeadDomains gives Q45[0]=4 or9.

Assume the head4 case. Let Q45.take4=[4,a,z,x] and c=H45(4). The actual45 prefix edge retains this same c. All coefficients are≤18 and c≤1. Its four output equations are:

    9  = 5 + (4 + (a + (z + (x+c)/10)/10)/10) %10
    15 = a%10 + (a + (z + (x+c)/10)/10) %10
    u  = (z + a/10)%10 + (z + (x+c)/10)%10
    v  = (x + (z + a/10)/10)%10 + (x+c)%10

The first two force a=7 and the high carry entering z's predecessor to be1. The third then gives (z,(x+c)/10)=(13,0) or(17,1). The fourth and v∈{4,13} give exactly:

    (z,x,c)=(13,1,1),(13,6,0),(17,11,1),(17,16,0).

These are symbolic arithmetic cases, not a rerun of the prefix census.

The first case is rejected by the existing actual-cap44 boundary theorem.

For third17, write Q44.take5=[3,a,b,c,d] and k=H44(5). The first two moving outputs4,7 force a∈{1,10} and b∈{6,15}. The third output is

    (c+(b+a/10)/10)%10 + (b+(c+(d+k)/10)/10)%10.

The first summand is at most9; the second is at most7, because b is6 or15 and its high inlet is a bit. Thus this output cannot be17.

For Q45.take4=[4,7,13,6], the existing13-bound first gives Q44 fourth7 or16. Fourth7 contributes a high digit at least7 to the last output and is impossible. Fourth16 forces (d+k)/10=0 and (d+1)%10=0, hence d=9 and k=0. Actual low normalization through [3,a,b,16,9] at the original44 low inlet0 has exit1. Therefore:

    Q44[4]=9, L44(5)=1, H44(5)=0, H45(4)=0.

The genuine full edge44→45 is recovered directly from capsB, with its actual original times and scalar endpoints. The accepted moving_nine_tail_impossible endpoint at d=5 yields False. No scalarCarry value is imposed.

Every head4 alternative is impossible, leaving head9.

## Limits and continuation

The existing complete nine-edge head9 control remains a compatible local example, not a full cap witness. This result strengthens necessary actual history only. It does not exclude B14 globally or decide P196.

The one new file is excluded as .lean.txt. The registry is a one-module/one-endpoint preview, not an active registration. Canonical compilation, same-object official replay and allowed-axiom audit remain required before the proposed endpoint is called established.
