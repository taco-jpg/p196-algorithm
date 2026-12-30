The original invocation exited -9 after 202.880744 seconds, with empty stdout/stderr. No cause is inferred. This successor replaces two broad omega calls with explicit disjunction cases; public statements are unchanged. All original bytes and logs are retained.

```diff
--- rejected_original
+++ successor
@@ -23,9 +23,10 @@
     (old : Terminal49FiveTwo.Selection y z r) (late : r∉[3,8]) :
     Selection y z r := by
   unfold Terminal49FiveTwo.Selection at old
-  unfold Selection
-  simp only [List.mem_cons,List.not_mem_nil,or_false] at old late ⊢
-  omega
+  rcases old with ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩
+  all_goals
+    simp only [List.mem_cons,List.not_mem_nil,or_false] at v late
+    simp [Selection] <;> omega
 
 /-- Both complete profiles use the identical original rows and base. -/
 def JoinedProfile (rows : List (List Nat)) (base : Nat)
@@ -69,8 +70,10 @@
     (rows.getD (base+53) []).getD 3 0∈[2,4,6,7,9] := by
   have h := caps_phase49_five_refined_selection width rows hc base hb hthird
   unfold Selection at h
-  simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
-  omega
+  rcases h with ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩
+  all_goals
+    simp only [List.mem_cons,List.not_mem_nil,or_false] at v ⊢
+    omega
 
 #print axioms refine_selection
 #print axioms caps_phase49_five_late_profile
```
