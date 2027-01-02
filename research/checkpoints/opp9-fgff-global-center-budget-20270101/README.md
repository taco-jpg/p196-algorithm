# FGFF global center-stock budget and tight-front reduction

2027-01-01 Pacific. New global reduction, exact executed Python certificate, and literal decimal replay. Not a Lean kernel certificate or Lychrel existence proof.

This follows the Opp9 stack-head-budget checkpoint, the 53-column stationary FGFF exterior, and the previous 24-clock arbitrary-width center-strip exclusion. Keep the exact physical exterior calendar FGFF and its required ascending gap port A=010010101101 (phase rotations allowed). The result concerns this particular exterior/port schedule, not all variable calendars. The center is the true physical center. No generic cap-width scan is used.

## 1. Moving-front graph and additive min-plus certificate

At each time strip every leading nine of the center-relative suffix (move the cut deeper into the same gap). Write K for the remaining number of ordinary pairs and c for the raw even center value, or None for even physical width. If K>0, the first raw coefficient has category low (0..8) iff a=A[t] is 1, because it resets the descending carry to 1-a. Normalize by complementing all coefficients and both bits when a=0. Then the first coefficient is low, the ascending incoming bit is 1, the descending outgoing bit is 0, and the preceding gap digit used at growth is 9. This complement is solely an exact local arithmetic change of coordinates, not a change of the integer's reverse-and-add definition. At the next phase complement the output iff A changes.

For K>=3 retain only the first three normalized coefficients v in {0..8} x {0..18}^2. For each of the two possible incoming descending bits at the right end of the window, normalize the ordinary three cells in both directions: (l',X)=divmod(q+l,10), (h',Y)=divmod(q+h,10). At F output X_i+Y_i; at G output X_i+Y_(i-1), using 9 for the preceding gap digit in the normalized chart. Complement if the phase changes orientation. Let r be the leading run of nines in the output, truncated at 3. If r<3, require the next first coefficient to be low and retain the surviving 3-r known entries, allowing every completion of the new three-cell window. If r=3, allow every next vertex. Give each edge weight r. This is an overapproximation: every actual transition with both K_t,K_(t+1)>=3 has a matching edge whose cost is at most the actual number of stripped nines. No arbitrary choice of the missing bits is claimed to be a physical orbit. G never strips the first nonnine, and all preexisting leading nines persist as long as the cut has opposite ports.

Let D_s(t,v) be the minimum cost over all t-edge paths ending at v, starting at phase s with any initial vertex (D_s(0,v)=0). The finite recurrence is ordinary min-plus relaxation of the above edges, advancing phase modulo 12. There are 3249 vertices per phase. For every s the executed exact certificate finds a componentwise translation

    D_s(b+24,v)=D_s(b,v)+3  for all v,

with b respectively 7,3,10,9,8,15,14,13,12,11,9,8 for s=0..11. Because 24 restores phase, the min-plus recurrence commutes with addition of a constant, so induction extends the equality to every t>=b. The finite checked prefix, together with six growths per 24, proves for ALL t>=0

    ceil(number_of_G(s,t)/2) - min_v D_s(t,v) <= 2.

No time cutoff or long-stock extrapolation occurs in this conclusion: the checked vector equality is the induction certificate. The Python finite sentinel is far above every finite cost used in the witness; the paper induction is over exact integers and infinity.

For an actual excursion staying in K>=3, physical growth adds at most ceil(G/2) ordinary pairs, and every stripped nine subtracts one. Hence

    K_end <= K_start + 2.

Outside such an excursion K<=2, and crossing into K>=3 occurs at K=3 since a physical clock adds at most one pair and stripping cannot increase length. Thus the global suffix width bound for any persistent physical trajectory with this port schedule is

    K_t <= max(K_0,3)+2.

The suffix dynamics is autonomous given its minimal word, true center and phase: the stripped leading nines transmit the two prescribed bits and supply the preceding gap digit. Consequently any persistent trajectory eventually repeats its complete finite minimal suffix state and phase. A repeat must have period divisible by 24 (phase 12, three G per phase period, and true parity must return). The prior 24-clock strip exclusion therefore implies that any indefinitely persistent suffix must eventually have a period >=48 clocks. This is an actual global eventual-periodicity reduction, not a restriction imposed at the outset. It does not give a uniform bound on initial width.

## 2. Tight paths for arbitrarily long suffixes

For phase t modulo 24 form H_t(v)=2D_0(48+t,v)-G(0,48+t). The computed translation gives H_24=H_0. Every projected edge v->w satisfies the exact integer inequality

    2r - G_t + H_t(v)-H_(t+1)(w) >= 0.

An actual excursion with K>=3 has true suffix length L=2K+epsilon, where epsilon is 1 for an odd center. Its change is exactly G_t-2R, where R is the actual stripped-nine count. Thus the sum of the displayed reduced costs plus 2(R-r) is L_initial-L_final plus the telescoping endpoint potential. It is bounded above on an infinite such excursion; each summand is a nonnegative integer. Eventually all edges are tight and R=r. This constrains *all* possible persistent suffix periods, not just 24 or 48. The bound above also makes the full suffix eventually periodic. Every eventual projected cycle lies in the tight graph after repeatedly deleting vertices of zero indegree or outdegree. The exact finite calculation produces 99,091 tight edges on 24*3249 phase vertices, and a trimmed core of only 427 vertices and 734 edges. The core is a necessary projection, not an existence certificate; it may include paths between cycles. The next constructive problem is to lift a recurrent tight path through a consistent deeper tape and true center, not to enumerate generic caps.

## 3. Exact short-center entrance exclusion

A possible way to renew stock is to let the front approach the true center and then regrow. The global excursion bound allows a complete dynamical closure of this mechanism: if K ever reaches 0,1,2, all subsequent K while ports remain valid are <=5. Enumerate the actual entrance states, not all cap widths. For each of 12 phases use an empty word or minimal nonnine-leading words of length 1 or 2, and each true center (None or 0,2,...,18). The exact deterministic step:
- normalize from ascending a through the whole minimal suffix and the genuine center;
- normalize backward; reject unless the resulting descending outgoing carry is 1-a;
- use the actual preceding gap digit 9a at G;
- at F retain parity (odd c becomes twice the normalized center digit); at G toggle parity using the actual last high digit, or 9a when the suffix is empty;
- strip the full initial run of nines from the output.

The empty-suffix case is included, rather than using a virtual center. In particular an empty even suffix cannot have opposite ports. Follow each exact entrance until a known terminal trajectory or a repeated state. This terminates by the proven width bound; the executed memoized closure finds no repeat before port failure.

    entrance states: 47,652
    initially port-valid entrances: 23,820
    distinct explored physical suffix/phase states (including invalid endpoints): 56,081
    maximum visited K: 4
    maximum visited rows including the port-invalid endpoint: 20
    recurrent cycles: 0

Therefore any indefinitely persistent suffix for this specific exterior must have K>=3 at every clock. In particular the tight-front reduction applies to every such orbit after a finite transient. This excludes genuine near-center depletion/recovery for the fixed FGFF port schedule, but does not exclude longer recurrent suffixes or contact-generated gaps under a changed exterior.

## 4. Original decimal verification and remaining gate

For each of the 23,820 initially port-valid entrances, glue the relevant phase of the earlier exact stationary 53-pair prefix, eight nine cells, and the actual suffix/center. Construct a positive integer by splitting the raw pair coefficients into digits, ensuring a nonzero leading digit. The script performs the original n+int(reverse(str(n))) step, checks both literal rows nonpalindromic, and checks the entire output folded word and true center against the computed stationary prefix and exact suffix. All 23,820 literal transitions pass. The interior gap provides the safety witness. These are regression checks of the original arithmetic, not the basis for the all-time budget theorem.

Executed: python3 audit.py (dependency-free). Paper reduction plus exact finite computational certificate; no independently checked Lean kernel result. Lean 4.19/lake are absent from the runtime, so no claim of formal verification. Serotine join returned AGENT_LIMIT. No Work or Codex, no changed definitions, no all-time existence proof.

The genuinely remaining constructive gate is to lift a tight recurrent path to a complete finite true-center suffix with period a multiple of 24 >=48, or to use nonlinear renewal that changes the gap/port schedule. The width bound and 427-vertex critical core substantially restrict this gate without assuming eventual periodicity or an arbitrary cap-width cutoff.
