# Original Lean replay: nonmonotone two-parity defect

- Exact source: ParityDefectRelay.lean (SHA 114dbc105dc9b5a7df1f67b4a110d7a4d8c52c09).
- Lean 4.19.0, unchanged original numeric reverse10, step, Palindrome and SafeComponent.Connected.
- Dependencies: research/checkpoints/compressed-rank-relay/CompressedRankBridge.lean and lean/P196/Foundations/SafeComponent.lean (original repository).
- Local strict replay exit 0; independent root strict and official lean4checker replay PASS all 17 printed endpoints. Axioms only propext, Quot.sound. No sorry/admit/native_decide.
- The normalized block carry proof covers arbitrary stock lengths A=a+2, B=b+3, C=c+4, with a,b,c natural. Its first, second, third and repick theorems are exact original steps. Five Full lemmas certify true decimal widths; widths proves +1 for row 2 and its repick. safe0/safe1/safe2/safeM/safe3 certify every vertex nonpal; connected proves original undirected safe-component membership from row0 to repick.
- The separate analytic mask construction realizes the even-parameter subfamily A=u-2, B=i-u-1, C=j-i-3. It identifies the parity repick as addition of a full even parity pal repunit in quotient99; the original Lean block proof verifies actual numerals for arbitrary stock parameters without relying on the analytic factor interpretation.
- Independent literal checker over 1,240 guarded triples / 6,200 safe rows: PASS (u>=4).
- Missing edge: no reciprocal transition connecting the wider repick to a genuinely larger parameter root has been found. This certificate is a finite safe width-changing component edge, not an unbounded component or proof of decimal Lychrel existence.
