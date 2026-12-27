# Necessary seventeen-mask cover

Status: SOURCE_ONLY_NATIVE_PENDING.

The SAME six bits satisfy sa=0, five binary bounds, sb=1 -> sc=sd=0, sb=sc=sd=0 -> se+sf<=1, 和 sc=sd=1 -> sb=se=0. Define m=sa+2*sb+4*sc+8*sd+16*se+32*sf. The full15 theorem gives the explicit disjunction m in {0,2,4,8,12,16,18,20,24,32,34,36,40,44,50,52,56}.

The proof splits into five guarded cases. For sb=0: sc=sd=0 gives {0,16,32}; sc=0,sd=1 gives {8,24,40,56}; sc=1,sd=0 gives {4,20,36,52}; sc=sd=1 gives {12,44}. For sb=1, both middle bits vanish, giving {2,18,34,50}. All cases use only finite integer arithmetic; no backward-prefix computation is rerun.

This is a necessary cover. It does not construct any physical predecessor, prove any mask occurs, establish a return invariant, or resolve P196. The unchanged original18 caller requires a separate attachment through the physical supplier theorems.
