The original Gate Decidable instance failed synthesis. The sole change adds a scoped synthInstance.maxSize 4096 before that instance; finite certificate and public statements remain unchanged. Both first invocations are retained.

```diff
--- rejected_original
+++ successor
@@ -61,6 +61,7 @@
     ((row61 k x a b c d).getD 2 0) →
   Selection k x.val a.val ((row61 k x a b c d).getD 1 0)
     ((row61 k x a b c d).getD 2 0)
+set_option synthInstance.maxSize 4096 in
 private noncomputable instance (k : Nat) (x : Fin 19) (a b c d : Fin 2) :
     Decidable (Gate k x a b c d) := by
   unfold Gate PriorSeven PriorNine Terminal57SevenThird.Selection
```
