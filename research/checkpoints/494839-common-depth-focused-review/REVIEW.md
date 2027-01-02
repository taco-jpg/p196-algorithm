# Common-depth boundary source review

Status: focused source/body review complete; full API 和 actual Lean qualification pending.

Source `ecdb87e27763ccf74b07d6e3663df714b081b4aa`, driver `d6644a2e9f8ceb060577597f28689509bf58beb9`, parent `76c327c4269e955bd9627e75431c8f639062f787` remain literal. The existing Lean theorem names are `packed_closed_middle_carry` 和 `common_depth_terminal` in `P196.OriginalMotifScalarCommonDepth`.

For an interior middle column, the original column sum is $2d$, with $d\in\{3,6\}$ 和 carry $u\in\{0,1\}$. Requiring the true next digit $9-d$ leaves exactly $(d,u)=(3,0)$ 和 $(6,1)$. Their successor carries are respectively $0$ 和 $1$. The argument applies at the first cut $S$. Positivity of $L$ then supplies the last middle index $S+L-1$; the original carry recurrence proves the closed endpoint $S+L$.

On a growth clock, $S+L$ lies in the next middle interval 和 still below the original width $W=S+L+S$, since $S>0$. The existing packed-edge equality therefore supplies the actual delayed output digit $d'$, with the same original column/carry family. For the path theorem, $M_t\ge7$ 和 $W_t-S=S+M_t$ identify the two required endpoints. No extra phase or calendar premise appears.

The review covers the complete new external proof body 和 both complete driver types. Root's authorship of the extracted PackedColumns parent is disclosed; its existing own source/API qualification is reused. Exact four-case arithmetic 和 the current qualification are recorded in `ROOT_BOUNDARY_REVIEW.json`.
