# Checked actual196 strict-width return

Status: COMPILE_REPLAY_AUDIT_PASS. P196 remains UNDECIDED.

For every actual decimal196 orbit row with Canonical(orbit196 k)dW and W>=5, the folded pairs[12,9],[3,2],[6,4] are impossible. The central endpoint `actual196_twelve_nine_width_descent` gives another actual[12,9] row at exact clockk-3 and widthL with5<=L andL+1=W. The proof combines two nongrowing predecessors and one growing predecessor; the width4 overlap of low/high carry2 is impossible. Strong induction on width gives the exclusion for all widths, with no finite search bound.

The four endpoints are `actual196_twelve_nine_width_descent`, `actual196_twelve_nine_impossible`, `actual196_three_two_impossible`, `actual196_six_four_impossible`. Complete original public and imported types are retained. Original named imported_1..4 audits are mapped explicitly in ACCEPTANCE.json; no audit companion was used in this local run.

Original strict compile53.300463801s, official unchanged-object replay20.011688421s, full imported-type audit1.224349788s; all exit0. Four public and four imported axiom reports contain only propext,Classical.choice,Quot.sound. Object817864B/SHA355e2149b5f2fa5535f307a24a39d90e70aaaaeaafca7df9f9b6469c6aa6b546/Git6ec1b02bbe638c499862d64c7ae02dd9fbf5f114.

The actual failed first compile and exact three proof repairs are preserved at bb454f34672c7c41cb94dcc952c6a8d372139a78 under actual196-twelve-nine-strict-return-lean-repair1. All four public types and original audit remain literal. This native result applies to the corrected11877-byte source, not the rejected11700-byte version. All original stdout/stderr, stage starts/receipts, source/audit, runner and object are preserved here. Four accepted import pairs were reused exactly; no accepted proof was rebuilt or replayed. No GitHub Actions run identity is invented.
