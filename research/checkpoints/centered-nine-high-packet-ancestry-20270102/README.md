# High 9/18 contact packet: safe rank family and exact ancestry ceiling (2027-01-02)

Status: unrestricted paper theorem with exact local carry-table certificate and independent integer controls. No all-time witness and no new Lean kernel run. Read current main affine-run-existence-20261231/README.md (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), centered-nine-master-debt-contact-20270102/README.md (19a0802d3939cc01fe3033342fd18502a76b8cef), contact-immediate-rebirth-20270102/README.md, centered-nine-immediate-return-obstruction-20270102/README.md (e4163b47bcea2e402409494811d44f1c0e7f49dc), original lean/P196/Foundations/LychrelDigitSums.lean (8a865176625283648a8a20dd2411ed77670eb0a2), lean/lean-toolchain v4.19.0. Recent commits through 8b4384cdde09a382e5e8fed605a8bd0364985982 reviewed. In particular peer b2dbe8f0dcfa4ff09689e32827ea415a3db40f38 already proves the long LOW (0,9) packet forces a prior palindrome (and reports independent local Lean replay); do not duplicate that lane. Here use a distinct HIGH (9,18) branch of the exact contact carry graph. Public search found no verified new decimal existence proof. Repository-wide novelty not claimed.

## Theorem

For every k>=0 define folded raw rows, with the actual center after the semicolon:

    Q_k = [4,7,(17,3,17,8)^k,17,3,17; 4]
    P_k = [8,15,(14,8,14,18)^k,14,8,14; 9]
    N_k = [17,11,(9,18)^(2k+1),9; 9].

Every physical realization of Q_k executes FFGF, with its final literal numeral

    Y_k = 902 9^(8k+6) 308.

Every positive-time state of this relay is nonpalindromic. In particular a canonical realization of Q_k gives an all-safe four-clock relay. For even k=2u, a further exact flat antecedent exists with folded row

    R_u = [2,3,18,11,8,(4,8,11,18,3,18,11,8)^u; 2].

A canonical realization of R_u gives an all-safe five-clock relay FFFGF into 902 9^(16u+6) 308, with u>=0; u=10 mod 11 yields actual seeds divisible by 11. Unlike the previous low packet, no forced prior palindrome occurs along this whole path.

Nevertheless the ancestry ceiling is exact: in any positive orbit N_k can occur only at age at most 2 for odd k, or 3 for even k. Consequently this particular high packet cannot supply a late regenerative bridge, even if prior palindrome visits are allowed. This excludes only the specified packet and its exact ancestry, not the cap family Y, other mixtures of the high and low contact phases, or general decimal Lychrel existence.

## Physical inverse equations and arbitrary rank proof

For a flat transition, at a pair use outside cut (l,h): low incoming carry l and high outgoing carry h. The predecessor raw q in 0..18 and high incoming carry b in {0,1} satisfy

    floor((q+b)/10)=h,
    w=(q+l)%10+(q+b)%10,
    next cut=(floor((q+l)/10),b).

The initial cut is 00. At the odd true center, input digit e must satisfy floor((2e+l)/10)=h and (2e+l)%10=c for desired output center c. Thus an odd output F has an odd input, and a genuine G predecessor of an odd output has even input. For that G case add pending high digit z to the cut; initial state (0,1,1) includes the physical growth leading digit 1. The emitted folded symbol is z+(q+l)%10, and next state is (floor((q+l)/10),b,(q+b)%10). These equations follow directly from ordinary original decimal column addition with the actual pairing shift; no padded-width substitution of the orbit is used.

The following inverse F block relations are exhaustive (initial cut, emitted word -> terminal cut, predecessor raw word):

    00 [17,11]       -> 11 [8,15]
    11 [9,18,9,18]   -> 11 [14,8,14,18]
    11 [9,18,9]      -> 01 [14,8,9] or 11 [14,8,14]
    00 [8,15]        -> 01 [4,7]
    01 [14,8,14,18]  -> 01 [17,3,17,8]
    01 [14,8,14]     -> 10 [17,3,17].

For the first tail only the 11 terminal can produce center9 (e=9). The last tail 10 produces center9 from e=4. The block loops prove, by induction on k, the unique folded flat antecedents P_k of N_k and Q_k of P_k. Conversely the displayed physical cuts give valid original forward transitions with no width growth, and the same folded input determines its exact literal step independent of how each q is split into digits.

The high contact construction N_k -> W_k uses the real old center9, and inward-to-outward initial state (1,1,9) in the established contact graph. Each (9,18) loop is (1,1,9) -> (1,1,0) -> (1,1,9), with all intermediate low choices 1. The last odd 9 terminates at (1,1,0), having emitted 4k+3 contact raw nines. The next outer raw11 with incoming low1 takes the state to (1,1,2) and emits 2; the outermost raw17 with actual low inlet0 emits 10 and reaches (0,1,7). The leading growth digit1 pairs with pending units7 to give 8. Thus W_k is the genuine even-width contact with raw row [8,10,2,9^(4k+3)]. It is stock-free (the innermost literal digits in this path are 0 and 9). The next flat clock emits 902 9^(8k+6) 308 exactly: low carries in the head are 0,1,0, and the full stock is emitted with carry0.

## Exact older ancestry

N_k starts with raw17, impossible in a G output (leading1 plus any units digit is at most10). For P_k, the G inverse fails on prefix [8,15,14,8,14], for Q_k on [4,7,17], and for R_u on [2,3,18]. Explicitly for P the possible pending high digit after its fourth symbol8 is at most2, hence its fifth folded symbol is at most11, contradicting14. For Q and R, after the first two symbols the pending high digit is at most4 and2 respectively, so their third symbols cannot reach17 and18. The precise finite prefix equations are included in the executable audit. These are local carry contradictions, not bounded rank exclusions.

For the remaining F antecedence of Q_k the exhaustive blocks are

    00 [4,7,17,3,17] -> 00 [2,3,18,11,8]
    00 [8,17,3,17]   -> 10 [4,8,11,18]
    10 [8,17,3,17]   -> 00 [3,18,11,8].

The repeat toggles cuts00 and10, giving terminal00 exactly when k even. The actual output center4 requires low inlet0 and thus terminal00 or01; terminal10 is impossible. When k=2u the unique predecessor row is exactly R_u with actual center2, as claimed. The initial three emitted symbols [2,3,18] of R_u have no F inverse (00 -> 00 -> 01 then no 18 edge), so R_u has no positive predecessor at all. Together with the genuine G prefix exclusions and unique F blocks, this proves the ancestry ceiling for ANY literal realization of N_k, by counting backwards from the visit in an actual positive orbit.

## Safety and divisibility

The canonical positive realization uses left min(q,9), right q-min(q,9). Its outermost digits differ for Q and R. A flat reverse-add output is palindromic only if all source raw columns are <=9: equality of mirrored emitted digits forces equal binary incoming carries, and the outside cut00 then propagates 00 inward and excludes any q>=10. This is also the carry-free case of the original palindrome criterion. Every source of a flat step in the displayed relay has a raw >=10, so each flat output is safe. W_k begins1 and ends7, hence is safe too. This proves safety of the whole finite relay for arbitrary rank, not merely the tested ranks. For R_u its odd-width alternating digit sum is 12+23u, so u=10 mod11 makes the canonical seed divisible by11. This modular property does not imply a positive predecessor; indeed the exact obstruction is stronger.

## Executed verification and next obligation

audit.py, commit d486885b27ea6fd4458b24fd48fb94de3ea7862d, executed locally in Python:
    PASS 13 unrestricted local block/prefix certificates; 365 literal transitions

The 13 assertions enumerate only binary carry bits and one raw column in 0..18, then compose finite local blocks that repeat exactly at arbitrary rank. Literal tests cover both parity cases and validate ordinary reverse/add, actual centers, safety, and modulo11. They do not constitute a Lean proof or an all-time invariant. No local lean or lake executable found. No new Lean result, axiom, sorry, admit, native_decide, or definition change. Serotine not used to avoid displacing peers.

Next decisive obligation: abandon both homogeneous low and high alternating packets as a route to late immediate births. Exploit the branching of the exact contact graph (switching between 0/9 and 9/18 phases) to obtain arbitrary temporal ancestry with a closed FORWARD regeneration, or pivot to a longer stock-free bridge. Another fixed repeated packet with a fixed finite ancestry budget cannot yield the required closure. DecimalLychrelExistence remains unproved.
