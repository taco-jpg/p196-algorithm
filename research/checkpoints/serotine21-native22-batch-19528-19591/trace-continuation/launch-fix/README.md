# Required prelaunch path repair

Apply this exact `check_batch.py` over the driver inside source checkpoint33335fc6 before the pending gate. Driver SHA256 is `7d8a34cc19286e1c6732126b7d41db52ab19017194133d3a29b791eed85db4ee`; the734-endpoint Lean source430dd036 is unchanged. No native stage ran for this repair.

Lean chooses the first search root containing the P196 package before checking a requested module. A target-only first root would shadow accepted imports. The repaired driver prepares a complete first namespace using198 source/object file aliases for the99 already accepted imports; it creates no binary copies. The new target object remains a regular compiler output. The official checker can therefore discover the target by its real path, while imports use their exact existing objects.

Independent Python-only path review5e3205ec verified all aliases, real directories, exact resolved files, unchanged source, 和 absence of any target object before compilation. The original driver56e158d3 remains in the preceding immutable archive. Original failed peer009 evidence is not relabeled as a new proof result. The same1thread/2GiB/1200s stage caps, exact frozen99 import map, strict compilation, official same-object replay, 和734 imported axiom audits remain.
