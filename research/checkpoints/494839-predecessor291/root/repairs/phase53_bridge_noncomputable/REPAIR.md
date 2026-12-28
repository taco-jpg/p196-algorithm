The original finite theorem had a clean kernel audit, but executable compilation of its Decidable instance failed. The sole change marks that proof-only instance noncomputable. The complete module successor passed its first native invocation; original failure is retained.

```diff
--- rejected_original
+++ successor
@@ -17,7 +17,7 @@
   row57 x a b c d=[8,7,4] ∧
     (row56 x a b c=[14,12,13,0] ∨ row56 x a b c=[14,12,13,9])
 
-private instance (x : Fin 19) (a b c d : Fin 2) :
+private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
     Decidable (Gate x a b c d) := by
   unfold Gate
   infer_instance
```
