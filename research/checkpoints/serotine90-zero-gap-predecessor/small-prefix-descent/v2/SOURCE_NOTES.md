{
  "status": "PASS_SOURCE_API_REVIEW_NATIVE_PENDING",
  "source": "4713bdc0e9426c9aa9152440eb83decdb8c36d95",
  "preserved_source": "43de91186f7b97e9be1cf00bce4a29ca329935ec",
  "proof_block": "295b0c66e66b572916d0004aef9106b98a7284df",
  "delta": "bcb86335664a22dbc12804fbb6c744246dbc6fe5",
  "endpoint": "eighteen_zero_nine_predecessor_not_low",
  "type": "(a : Nat → Nat) (L : Nat) (ha : Admissible L a) (he : EighteenZeroNineEntry a L) : ¬ (∀ i, i < L → a i ≤ 9)",
  "proof": [
    "Assume the complete low bound on the SAME a.",
    "Reuse DecimalCarry.small_digit_sums_give_palindrome with q=a,c=DecimalDigits.carry a,s=DecimalDigits.output a, admissible symmetry, actual column_equation, and carry0=rfl.",
    "Its first conclusion gives carry a i=0 for every i<=L.",
    "EighteenZeroNineEntry's tenth field gives carry a(L-3)=1. Nat.sub_le L3 bounds that literal cut.",
    "The equalities yield0=1; Nat.zero_ne_one closes. No carry induction, table or scalar classification is reproved."
  ],
  "clock": "In a→b→c→d→p, the four-run's final SOURCE is d (prefix9,0,4), not earliest a (prefix1,2,10). Apply the corollary to that SAME d,D. Its required earlier-frontier hlow is false.",
  "limit": "This blocks the proposed earlier-first-hit descent; it does not contradict hlow on the original later frontier's different source or prove original196 exclusion. SixParity centre carry1 independently gives same-row non-lowness but is not imported.",
  "preservation": "Delete the one inserted theorem block and appended fifth audit to recover43de byte-exact. Sole import/options/predicates/four old theorem types and bodies/moved f47/full7efa/original audit order are unchanged.",
  "original_review": "077d413ce8df74c2e3f4ab055587b934f4550a69",
  "narrow_review": "5e25d2f674eb2b110c109f643b398d78e8ebefaa",
  "ordered_audits": [
    "eighteen_zero_nine_predecessor_entry",
    "four_ten_one_predecessor_entry",
    "two_five_zero_predecessor_entry",
    "four_predecessors_of_eighteen_zero_nine_are_nongrowth",
    "eighteen_zero_nine_predecessor_not_low"
  ],
  "combined_scope": {
    "fresh": 3,
    "replays": 3,
    "audits": 8
  },
  "execution": {
    "native": 0,
    "replay": 0,
    "payload_downloads": 0,
    "ref_mutations": 0
  }
}
