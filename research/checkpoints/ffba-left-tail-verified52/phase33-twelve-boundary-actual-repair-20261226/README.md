# Actual boundary-control repair

The original ac25 attempt failed at five bounded-list leaves and one false displayed vector coefficient. The five simp-only sets now normalize empty-list membership. The actual phase38 vector is [11,10,10,5,10,16]; its following reverse outlet remains one, so the full s=5 late condition rejects this local control.

The first endpoint type and both actual outlet assertions are unchanged. The second endpoint corrects the displayed coefficient15 to10. All other bytes are recovered by the six explicit inverse substitutions. Original source, full log, receipt, and the static review that missed these defects are preserved. No compiler, replay, or audit was run by the author of this repair.
