# Verified canonical publication

Both exact Lean sources are now published at main commit 7ecde82274b2655effdda373f6751d84b83120c6. The source-bound receipt at reports/research/W20ScalarT240FourthPhysical/verification.json records two builds, two fresh official kernel replays, four endpoint audits, and no errors. Canonical files byte-match this checkpoint. The source hashes below are unchanged. The prior draft status is preserved historically below; the finite/closed-walk layer remains a separate coordinated package.

---

# W20/T240 fourth-column projection

Status: DRAFT_UNVERIFIED. Complete Lean proof terms are preserved; no compiler, kernel replay, or solver was launched by this lane. Root owns the combined gate.

The exact premise is original capsB width rows=true, explicit 4<=width, and t<240. The suffix U++[y,z,x,scalar t] is projected to the original successor at (t+1)%240, without identifying rows twelve apart.

The witness b is the actual carry after U. The definitions retain a=(y+b)/10, l=(z+a)/10, h=(x+scalarCarry t)/10, k=(z+h)/10, f=(x+l)/10 through all output equations. Odd phases reuse the proved scalar-tail carry. Moving even phases use the actual drop-one crop. Stationary phases retain the scalar guard and the same predecessor v,d through b=(v+d)/10 and yy=(y+b)%10+(v+(y+k)/10)%10.

For nonempty U, v is its last coefficient and d is its actual preceding carry. For empty U (width4), penult_width_two_boundary supplies the exact W20 predecessor and low carry; the original high-exit guard supplies its high carry. No detached arbitrary boundary digit is substituted.

fourthStep_third reuses the same y,b to imply the existing ThirdStep. Canonical normalization, scalar-tail, odd-tail-carry, index, and boundary helpers are reused. No unconditional width-four theorem or existing result is reproved. No producer cut is active.

Dependency base: 4901050eb671f0c420a08b306067d17a4a545f8f.
ThirdRelation blob: 19e8c700499fe807a9e7657497ecbce65872e77a.
ThirdPhysical blob: c58f8a4f93ef988ce7c5c2e63f4e6e3fb698c3c4.
Penult blob: 38bdd996a18b2324006845bbc8ba5c9d7600cc5f.
Tail blob: 97668da27ed54afada5cd9f98cce6cf5fdbc9d4f.

FourthRelation.lean SHA256: e6ce6c5857f1fcb6b11c0224853815fe18eea8f00d9c96f01f1907e802c9c6c1.
FourthPhysical.lean SHA256: e5e9e50f748a50e808ae3de379ef1d0d33b9bf112c0a13526c5bf8379f297c0d.

Endpoints in W20ScalarT240: fourthStep_third, fourthB_of_step, edge_fourth_of_scalar_tails, caps_fourth_step. Actual elaboration/replay remains pending. Route owns finite domains with state (y,z,x), code 361*x+19*z+y, initial thirdDomain 4 support. Root owns the actual240 closed-walk consumer and canonical gate. No cap witness or P196 verdict is asserted.
