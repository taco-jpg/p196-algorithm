{
  "schema": "p196-independent-phase45-survivor-review-v1",
  "status": "PASS_COMPLETE_SOURCE_MATHEMATICS_AND_CALLED_API_UNCOMPILED",
  "source": {
    "git_blob": "34180b8aa783fff2fb5da28904b0f15c3354c04c",
    "bytes": 4583,
    "sha256": "0ff3637745cc9f2645ef8cf675044bc8660f20bcf0252bb5056b41f8f5f42eca"
  },
  "comparison": {
    "git_blob": "b6907e50fcb1c163248b40e063f17521d95b016b",
    "bytes": 62770,
    "sha256": "81377d0c509c79ecc5056e7f2287c5a654a8d45930ed32f1cd08c8ec4453cdf4"
  },
  "endpoints": [
    {
      "name": "caps_phase20_low_twelve_phase45_survivor",
      "complete_type": "theorem caps_phase20_low_twelve_phase45_survivor\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw11 : 11≤width)\n    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])\n    (hA : (rows.getD (b+20) []).getD 4 0=3)\n    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨\n      (rows.getD (b+20) []).getD 5 0=14)\n    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨\n      (rows.getD (b+20) []).getD 6 0=11)\n    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨\n      (rows.getD (b+20) []).getD 7 0=16)\n    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,8])\n    (hN : (rows.getD (b+20) []).getD 8 0=15)\n    (h21 : (rows.getD (b+21) []).getD 8 0=12)\n    (h27 : (rows.getD (b+27) []).getD 6 0≠10)\n    (h36 : (rows.getD (b+36) []).getD 4 0=15) :\n    (rows.getD (b+36) []).getD 6 0=0 ∧\n    (rows.getD (b+45) []).take 4=[4,5,12,14] ∧\n    (rows.getD (b+49) []).take 3∈[[10,8,8],[10,8,9]] ∧\n    (rows.getD (b+53) []).getD 2 0≠6",
      "type": {
        "git_blob": "454f78cc062dc827f81cea8c0e3dff6021328fc8",
        "bytes": 973,
        "sha256": "c6a8ac9492b7667a45ce6da4fc1d9a26b76c464f611fcb26b3e3c5e3971a5ffb"
      }
    },
    {
      "name": "caps_phase20_low_twelve_correlated_survivor",
      "complete_type": "theorem caps_phase20_low_twelve_correlated_survivor\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw11 : 11≤width)\n    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])\n    (hA : (rows.getD (b+20) []).getD 4 0=3)\n    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨\n      (rows.getD (b+20) []).getD 5 0=14)\n    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨\n      (rows.getD (b+20) []).getD 6 0=11)\n    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨\n      (rows.getD (b+20) []).getD 7 0=16)\n    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,8])\n    (hN : (rows.getD (b+20) []).getD 8 0=15)\n    (h21 : (rows.getD (b+21) []).getD 8 0=12)\n    (h27 : (rows.getD (b+27) []).getD 6 0≠10)\n    (h36 : (rows.getD (b+36) []).getD 4 0=15) :\n    12≤width ∧\n    ((rows.getD (b+21) []).getD 9 0,\n      highCarry (b+21) (rows.getD (b+21) []) 10)=(5,1) ∧\n    (rows.getD (b+36) []).getD 5 0=15 ∧\n    (rows.getD (b+36) []).getD 6 0=0 ∧\n    (rows.getD (b+37) []).take 6=[12,11,4,7,12,6] ∧\n    (rows.getD (b+45) []).take 4=[4,5,12,14] ∧\n    (rows.getD (b+49) []).take 3∈[[10,8,8],[10,8,9]] ∧\n    (rows.getD (b+53) []).getD 2 0≠6",
      "type": {
        "git_blob": "d639bfb4482dc6cee9c0a51babafa2b64ddb1056",
        "bytes": 1187,
        "sha256": "af59a1405e6aacc74942541abb4417f1963f8f5327a9b45d5cdc0545b32fa31c"
      }
    }
  ],
  "findings": [
    "Both endpoints keep the original caps, b=0/80/160, width11, every LOW/N12 prefix hypothesis, and the explicit phase27/phase36 guards.",
    "The labeled supplier's exact alternatives are T=0 with either phase45 row, or T=5 with the ten-nine row. Applying the same-row ten-nine cut removes only that row and leaves T=0 and the twelve-fourteen equality.",
    "The two new twelve-fourteen calls use that exact Q45 equality to derive Q49.take3 membership and Q53 third≠6.",
    "The second endpoint calls the exact existing V5/K1 and width12 suppliers with the same original arguments. Its eight-component phase36 projection retains S15 and the final Q37.take6 equality.",
    "The only final transport substitutes actual T=0 in the final T+6 coordinate. It neither identifies distinct rows nor substitutes a free carry.",
    "All seven external called types are compatible; no new finite census, old-proof reconstruction, or expanded global claim occurs."
  ],
  "source_api_blockers": [],
  "execution_boundary": {
    "reviewer_execution": false,
    "subject_34180": "NOT_INVOKED_SOURCE_ONLY",
    "phase45_e7a0_9e926": "NOT_INVOKED_SOURCE_ONLY; separate full peer8995 closed",
    "labeled_27e82": "ORIGINAL_ATTEMPT_UNKNOWN",
    "official_acceptance": false,
    "object_adoption": false
  },
  "qualification": "This source/API approval preserves every native status; it is not a compile or a successful-run claim."
}
