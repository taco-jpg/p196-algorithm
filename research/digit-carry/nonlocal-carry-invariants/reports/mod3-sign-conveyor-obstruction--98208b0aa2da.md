# Sign-conveyor mod3 prefix-residue obstruction

This is an exact necessary head-graph impossibility for one global recoding, not an exclusion of general nonlocal invariants.

Use A=P/(z−1) over F3 with P(1)=0; A padded length M=L−1. Actual next A=A−R_M A+C, padded same length for F and one longer for G. The sum S=A(1) must remain nonzero to certify nonpalindromicity. Consider a sign-conveyor recoding, allowing independent e=±1 at every actual clock:
* F: rotate A right by one position (low-first indexing), multiply all entries by e.
* G: prepend b to low end, multiply all old entries by e.
Here b is an arbitrary F3 residue determined by the actual step.

Let a=A_0,t=A_(M−1), q0=leading+units. Then t−a=q0 mod3. F is possible q0≤9, with original low carry0 and next q0'=2q0+h1 where h1∈{0,1}, h1=0 for q0=9. Since A'_0=e t, actual equation yields (e+1)t=a. Thus a'=e t, S'=eS. G requires q0≥9, actual next q0'=1+(q0 mod10), low carry c0=[q0≥10], and true next top A'_M=1=e t (therefore t=e in F3). Hence b=a+c0−t, a'=b, S'=eS+b, and q0'+b≡1.

The exact necessary graph on (q0,a,S), q0=1..18,a=0..2,S=1,2 has 108 vertices, 96 arcs. Checker SHA34675fb2cf0c72d0c8c15669cee35fd080555821. Its only cyclic SCCs are the two phase copies (S at head1 equal1 or2) of 5-cycle q0=1,2,4,9,10, then1. Both true growths insert b=0; signs on FFFGG are −,+,+,−,+. Any infinite graph path eventually stays in one such SCC, since every other SCC is acyclic and there are finitely many. This is just a necessary graph, so no assumption on unknown interior/center was used.

At this recurrent phase, K=#nonzero entries of A is fixed. Length M increases2 each cycle because two G insert zeros, and F rotates one step. Consider K+1 consecutive cycles at a sufficiently late phase, with initial length >3(K+1)+2. The top entry at the first G in each cycle must be nonzero (t=e), and the three F rotations between successive first-G events remove exactly three entries from the high end and place them at low end. Insertion of two zeros at low end cannot move an already removed entry back to high before at least M original entries are traversed. Consequently the K+1 required nonzero entries are distinct original entries, contradicting K. Sign changes do not change support identities or number. Thus no infinite true physical trajectory with this recoding and S never zero.

For all-positive e special case, strict G with source q0≥10 b=a and t=1. Except q0=18→9 (which requires next G exceptional and eventually dead), next clock F requires q0′ mod3=a, hence 1−a=a ⇒ a=2. Exceptional G q0=9 forces a=1,b=0, next q0=10 then1 with a=0 impossible F. So every recurrent G adds2 and sum S cannot stay nonzero. The sign-general proof above subsumes it.

No conclusion for arbitrary moving-axis or nonlinear recodings.