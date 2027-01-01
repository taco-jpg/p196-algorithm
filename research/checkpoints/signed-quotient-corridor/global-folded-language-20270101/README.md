# Global folded quotient language: exact preimage/image, induction test, and stock coalescence

**Status: original decimal arithmetic, mathematical proof and reproducible finite-state code. No Lychrel witness, no Lean kernel acceptance.** Independent of the local staggered-wall graph. Prior checkpoint d0c384a524a19522b45249c5908c39fd1d463bca; latest root checkpoint a033abc43e0c83d2391d6a10f8927a311edf2a64 still reports P196 OPEN.

## 1. No-shrink strengthening and intrinsic global gate

Use the actual padded quotient width M=width(11K)-1, not an assumed quotient digit width. Write a_i for the padded quotient digits in little endian, a_{-1}=a_M=0. Multiplication carries c_0=0, c_{i+1}=floor((a_i+a_{i-1}+c_i)/10). The genuine product-width condition is 1<=a_{M-1}+c_M<=9, so c_{M+1}=0. The signed normalization is b_0=0, q_i=a_i+a_{M-1-i}, b_{i+1}=floor((q_i-9c_{M-i}+b_i)/10), d_i=q_i-9c_{M-i}+b_i-10b_{i+1}. It is exact for K'=K+rev(11K)/11, including possible extra digit b_M in {0,1}. Put T_i=b_i+b_{M-i}, B=sum b_i.

**No virtual shrink.** If every T_i>=0, actual width(K')>=M. If source K has actual width M this follows from K'>K. Otherwise a_{M-1}=0 and c_M=1. A shrink requires b_M=0 and d_{M-1}=0. Since c_1=0, the last normalization gives 0=a_0+b_{M-1}, hence a_0<=1 and b_{M-1}<=0. But the first normalization gives b_1=floor((a_0-9)/10)=-1. This contradicts T_1>=0. (M=1 cannot shrink a positive integer.) Thus only delta=width(K')-M in {0,1} survives.

This makes the gate intrinsic on the output quotient with a single width-branch bit. For virtual output digits d_0...d_{M-1}, set S_i=sum_{j<i}(d_j-d_{M-1-j}). By the prior signed-corridor telescope S_i congruent b_M-T_i mod9 and T_i in [-2,2]. Therefore:
- delta=0: b_M=0, all T>=0 iff every S_i mod9 belongs to {0,8,7}.
- delta=1: b_M=1, remove the added true leading1 before forming S_i; all T>=0 iff every S_i mod9 belongs to {1,0,8}.
- delta=-1 cannot satisfy the gate.

Also B>=0; B=0 implies every T_i=0, b_M=0, and the genuine output quotient is near-palindromic (paired digits equal or 0/9). Combining this with the prior 120-state near-pal prefix rank obstruction and its mathematical original arithmetic adapter gives a necessary condition: on a gate-safe path of quotient width>=4, no block of 12 consecutive transitions can have B=0. Positive total signed compensation must recur. This does not prove existence.

## 2. Exact whole-word regular language (not a prefix-only graph)

Fold the M padded quotient digits into outer-to-inner symbols x_i=10*a_i+a_j, j=M-1-i, for i<j. The terminal is E for even M or C(a_i) for odd M. The 100 pair symbols and 11 terminal choices represent the entire finite integer, including the actual center.

L0 recognizes exactly valid positive padded quotients with a multiplication carry. Its validity check uses the genuine product-width condition above; positive charge is equivalent to at least one adjacent digit sum >=10 (first creation of a multiplication carry). A DFA can read the low carry forward and compose the high-side binary carry transfer functions until the actual center. Transfer functions are identity, constant0, constant1.

Define a finite transducer R which emits the exact folded K' if and only if source charge is positive and every reflected signed carry sum is nonnegative. The target is always intersected with the genuine padded-width/positive-charge language L0. Here are the full transition rules.

At input cut i, j=M-1-i, retain
(lp,hp,cl,ct,bl,bh,e,pending,ch,first)
= (a_{i-1}, a_{j+1}, c_i, c_{j+2}, b_i, b_{j+1}, actual product growth e, withheld high output digit, seen multiplication charge, initial flag).
The three initial states have lp=hp=cl=ct=bl=0, ch=false, first=true, and (e,bh,pending)=(0,0,0),(1,0,0),(1,1,1).

For pair (a,h), let q=a+h, cl1=floor((a+lp+cl)/10). Guess ct1 in {0,1} such that floor((hp+h+ct1)/10)=ct; on the first pair impose 1<=h+ct1<=9. Then low signed normalization gives bl1=floor((q-9ct1+bl)/10), dl=q-9ct1+bl-10bl1. Guess bh1 in {-1,0,1} such that floor((q-9cl1+bh1)/10)=bh; dh=q-9cl1+bh1-10bh. Require bl1+bh1>=0. Update lp,hp,cl,ct,bl,bh to a,h,cl1,ct1,bl1,bh1, update ch with cl1 or ct1. For e=0 emit (dl,dh). For e=1 emit (dl,pending) and replace pending with dh. Each pair produces exactly one output pair.

True terminal checks, not arbitrary center ports:
- Even source: require bl=bh and floor((hp+lp+cl)/10)=ct, and seen charge. If e=0 output E; if e=1 output C(pending).
- Odd source center x: compute cl1=floor((x+lp+cl)/10), require floor((hp+x+cl1)/10)=ct, and seen charge or cl1. Normalize center r=2x-9cl1+bl; require floor(r/10)=bh, set y=r-10bh. For e=0 output C(y); for e=1 output final pair (y,pending), then E.

The center checks close both complete carry streams. Low multiplication and signed carries are uniquely determined by their initial zero conditions; the guessed high streams must agree with those exact carries at center. Source top validation enforces true width. The emitted numeric quotient is exactly K', and target L0 enforces true product width, so only the physically correct growth e is accepted. Conversely genuine good arithmetic uniquely supplies the guesses and a valid accepting path. No infinite word, arbitrary padding, or missing center is admitted.

For n>=0, define L_(n+1)=Pre_R(L_n), with L0 as above. This is exactly the set of finite positive K with n original good transitions and positive multiplication charge at times 0,...,n. Preimage is determinized over (transducer state,target DFA state), with exact terminal acceptance. Regular image is the dual determinization over (transducer state,source DFA state), intersected with L0. These are full-word operations.

**Actual induction criterion:** Any nonempty regular D satisfying D subset L1 and Image_R(D) subset D gives a finite positive decimal Lychrel seed N=11K by the previous checkpoint's all-width palindrome-exclusion criterion. A nonempty L_n=L_(n+1) is a special case. A finite union of exact image phases with a final return inclusion likewise works. There is no inference from long finite survival. The supplied code implements these tests. This is a global constructive route, not another local wall graph.

## 3. Executed exact whole-word construction

C++17 subset determinization, exact signature minimization (hashes accelerate but every collision is compared):
- L0: 135 minimized states.
- L1: 11,120 reachable subset states, 1,949 minimized.
- L2: 98,948 reachable subset states, 33,302 minimized.
- L3: all 1,509,945 reachable subset states enumerated (maximum subset size 10, total subset entries 5,741,766); minimization did not finish within execution time. Do not treat this as a minimized count or a fixed-point test.

Independent big-integer original reversal plus binary carry interval validation for each completed L0/L1/L2: 99,999 exhaustive K=1,...,99999 and 10,000 deterministic random K at 5,10,20,40,80 digits; accepted counts 92,622 / 34,662 / 17,709; zero disagreements. This is a consistency check, not the proof of whole-word correctness (section 2).

## 4. Exact all-parameter periodic family failure, with a two-stock coalescence

A full-word structured search produced promising K_r = decimal concatenation 99 (1269 repeated r times) 12680. Do not mistake its 19 good transitions for an invariant. Both r parities for r>=6 were verified by exact regular images and direct transducer pumping.

For base r=6 and r=7, the fixed outer-to-inner cut i=11 and period length4 give an identical COMPLETE transducer state before and after the four paired columns at every one of the first 19 genuine transitions. The output L0 DFA state also returns at that cut. Hence the loop can be repeated any additional number of times in every phase, inserting eight physical digits and preserving exact carries, true widths, actual center, T>=0, and source/target multiplication charge. The certificate records the 19 full cut states and input/output tiles. This is an all-r argument, not interpolation from finitely many lengths.

The periodic stock is annihilated at transition 16->17 (output tile [0,0,0,0]). At time 19:
K_19(r)=12009412133 (0 repeated 4r-7 times) 12313049102.
Thus N_19=132103533463 (0 repeated 4r-8 times) 135443540122, and the next genuine reverse-add gives
N_20(r)=353148877994 (0 repeated 4r-8 times) 499778841353.
The two nonzero caps are exact reversals, so every r>=6 hits a palindrome at time20. The terminal multiplication charge is zero.

More importantly, a naive two-independent-stock repair collapses to the same family in ONE original clock. In folded pair-symbol notation, let
A=[88,11,11,88], B=[96,69,21,12],
W(r,s)=[0,89] A^r [69,21,12] B^s [96,69,21] E, r>=3,s>=1.
These are true finite padded quotients. Their entire exact one-step image language equals that of K_R with R=2+2(r+s) (all even R>=10). Independent automata inclusion in BOTH directions succeeded; both languages have 26 minimized states before/after the step. There is also a direct pump proof: for the base r=3,s=1, the complete arithmetic carry state loops at cuts6->10 on A and cuts17->21 on B. The respective emitted loops [66,33,33,66] and [66,66,33,33] are rotations of the same period and join into the identical one-stock output. Pumping either loop gives the same output for the same total r+s; true width remains unchanged. The single stock then follows the exact annihilation and palindrome formula above. Thus simply combining these two phase stocks cannot preserve charge.

A larger whole-word template search (including paired insertions and repeated tile compression) found no candidate growing return; this is only a heuristic search result, not an exclusion theorem. The exact useful result is the full-word transducer and induction test, together with the all-parameter family/coalescence obstruction.

## 5. Reproduction / remaining task

Compile quotient_language.cpp with g++ -O3 -std=c++17, run with arguments 2 500000 OUTPUT_DIR for the completed automata. Binary DFA files contain uint32 state count and root, followed by uint32 terminal mask and 100 successor state numbers per state. Run verify_language.py OUTPUT_DIR, regular_image.py OUTPUT_DIR, multi_stock.py OUTPUT_DIR, and pump_certificate.py OUTPUT_DIR. For the full raw L3 enumeration, run with depth3 cap2000000; minimization is resource intensive. All computation uses integer operations, exact finite-state comparisons, and original decimal reverse-add.

Next use the small-candidate regular-image induction test rather than brute-force whole L_n minimization. Seek a different multi-stock or nonperiodic regular family whose whole-word image returns, including all true carries and center. The two displayed stocks are not independent renewable resources. No actual finite all-time seed has been found. No Lean 4.19 executable in this container; no new kernel theorem claimed. No Work/Codex or paid credits used.
