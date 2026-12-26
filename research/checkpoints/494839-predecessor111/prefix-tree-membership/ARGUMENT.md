# Prefix tree membership and actual-row transport

PrefixTree is either empty or a node with a left subtree, a List Nat value and a right subtree. The key folds coefficients by a -> 19*a+x. members flattens left ++ [value] ++ right. contains first checks exact list equality; only when equality fails does the key comparison select one subtree.

contains_mem is structural induction on the tree. Equality places the queried list at the current node. Either recursive branch supplies membership in the corresponding subtree, which implies membership in the full flattened tree. No ordering, balance, coefficient bound or key-injectivity premise is needed for this one-way soundness statement. The converse is not claimed.

treeStepClaim quantifies every Fin 2 carry and every source in the complete source list. It requires the actual partialEdgeB and target guard, and certifies contains=true for the full output after advance. caps_tree_forward_mem converts each successful tree check to list membership and calls the existing caps_guarded_forward_mem with the true source gate. All original width, independent-offset, phase, source-membership and actual-target-guard hypotheses remain explicit. There is no additional truncation and no independently selected carry.

The first qualified local Lean4.19 invocation passed in 1.9865760989996488 seconds. contains_mem reports [propext]; caps_tree_forward_mem reports [propext, Classical.choice, Quot.sound]. Full source, logs and original object bytes are retained. Compiler provenance remains qualified; no official replay, ledger adoption, old dependency compilation or state enumeration occurred. Independent full source review is pending.
