{
  "schema": "p196-two-eleven-clock-source-notes-v1",
  "status": "COMPLETE_SOURCE_ONLY_PEER_AND_NATIVE_PENDING",
  "source": "24c6ad4bf66b1ed2fc15c7118f5565a06141844c",
  "api": "547ff072b0814c1988de22f60868cf5c5dd0d2cf",
  "full_audit": "b7b7f77ed07dd32bf82a457e7a04bbf610d06658",
  "types": "97b6801f8b2af142162bb0acf931cfd1f6ee5b2b",
  "creation": "d258cf800e41f8c7098df1a4f8566ba7bfb1e655",
  "public_arguments": [
    6,
    11
  ],
  "copied_helpers": 4,
  "new_scalar_queries": 0,
  "source_reasoning": [
    {
      "statement": "No actual next paired prefix11/18 ofwidth>=2",
      "growing": "The exact outer equation and actual one-bit lowcarry imply nextouter<=10.",
      "nongrowing": "Outer11 forces input5, low1=0 and reflected1=1. The next18 contradicts the two actual mod10 emissions and coefficient<=18."
    },
    {
      "statement": "Two incoming edges into2/11 with targetwidth>=4 force oldestG/nearestNG",
      "growing_nearest_elimination": "Growing2/11 forces nearestinput11/18. Its supplied earlier edge contradicts the first public theorem.",
      "nongrowing_nearest": "Actual folded identities force intermediate1/5, lowcuts0/0, reflectedcuts0/1.",
      "derived_width": "Intermediate Q>=4. Q=4 identifies reflectedQ−2 with lowcut2, contradicting1vs0. HenceQ>=5. The earlieredge grows, givingV+1=Q andV>=4.",
      "oldest_head": "Growing output1/5 forces input10 and correlated second alternatives(4,low2=0,ref1=0)/(13,1,1)."
    }
  ],
  "usage": "Apply public full11 to SAME v→c→b for each surviving nongrowing10599 SecondTail. No extra predecessor or width premise is added.",
  "qualifications": [
    "No Lean compilation yet.",
    "Parentprivate helpers are copiedsource provenance; imports onlyacceptedFoundation.",
    "No actual196 occurrence or global palindrome exclusion."
  ],
  "independent_peer": "strip_states_review"
}
