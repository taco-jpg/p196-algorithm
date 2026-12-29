import SparseFiberRank
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def profile226 : DFA (223*4) := join compact min1
def profileProject (x : Fin (223*4)) : Fin 223 := (unpack min1.positive x).1
abbrev ProfileNodes := 55
abbrev ProfileCells := 103
def profileNodeData : Array (JointCell (223*4)) := #[(0,0,0),(1,21,37),(1,26,45),(12,21,41),(12,26,49),(12,29,57),(12,25,65),(13,33,37),(24,37,9),(36,37,9),(37,41,13),(1,26,161),(1,25,37),(1,27,173),(1,27,217),(1,27,233),(2,165,13),(12,26,201),(12,25,41),(12,25,169),(12,27,41),(12,27,177),(12,27,221),(14,165,13),(23,89,37),(23,89,165),(23,101,165),(23,125,277),(24,37,13),(24,129,165),(32,161,77),(33,201,13),(34,89,41),(34,89,201),(34,113,249),(34,117,257),(42,61,73),(1,27,37),(1,27,461),(1,349,41),(12,25,37),(12,361,585),(14,373,77),(14,373,169),(23,91,37),(23,91,165),(33,377,165),(34,91,41),(34,91,201),(34,353,585),(13,385,37),(14,373,37),(23,649,257),(12,109,269),(44,161,201)]
def profileParentData : Array (Fin ProfileNodes × Nat × Nat) := #[(0,0,0),(0,5,10),(0,6,12),(0,5,11),(0,6,13),(0,7,15),(0,8,17),(0,9,10),(0,10,1),(0,10,1),(0,11,2),(2,9,18),(1,5,10),(2,1,2),(2,0,0),(2,5,10),(8,0,1),(4,9,9),(1,5,11),(1,0,1),(2,5,11),(2,1,3),(2,0,1),(8,0,1),(4,15,10),(4,10,0),(3,10,0),(5,16,12),(9,10,2),(7,10,0),(9,18,10),(8,9,0),(4,15,11),(3,14,9),(5,10,1),(5,11,3),(10,16,9),(13,5,10),(15,4,8),(26,5,11),(26,4,10),(27,2,6),(30,0,9),(29,0,1),(21,15,10),(21,10,0),(29,9,0),(21,15,11),(20,14,9),(35,12,6),(43,9,10),(46,0,10),(49,11,3),(52,4,10),(51,18,9)]
def profileMarkedData : Array Bool := #[false,true,false,true,false,false,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
def profilePredData : Array (Fin ProfileNodes × Nat × Nat) := #[(0,0,0),(39,5,10),(0,0,0),(39,5,11),(0,0,0),(0,0,0),(1,8,17),(0,0,0),(0,0,0),(0,0,0),(23,11,2),(11,9,18),(1,5,10),(37,1,2),(14,0,0),(38,5,10),(16,0,0),(17,9,9),(1,5,11),(1,0,1),(37,5,11),(37,1,3),(38,0,1),(16,0,0),(17,15,10),(40,10,0),(3,10,0),(41,16,12),(23,10,1),(50,10,0),(42,18,9),(28,9,0),(17,15,11),(3,14,9),(53,10,1),(41,11,3),(10,16,9),(13,5,10),(15,4,8),(26,5,11),(26,4,10),(27,2,6),(30,0,9),(29,0,1),(21,15,10),(21,10,0),(29,9,0),(21,15,11),(20,14,9),(35,12,6),(43,9,10),(46,0,10),(49,11,3),(52,4,10),(51,18,9)]
def profileNode (i : Fin ProfileNodes) := profileNodeData[i.val]!
def profileParent (i : Fin ProfileNodes) := profileParentData[i.val]!
def profileMarked (i : Fin ProfileNodes) := profileMarkedData[i.val]!
def profilePred (i : Fin ProfileNodes) := profilePredData[i.val]!
def profileArc (a b : JointCell (223*4)) (q o : Nat) : Prop := q<19 ∧ (b.1.val,o)∈stepRows a.1.val q ∧ profile226.step a.2.1 q=b.2.1 ∧ profile226.step a.2.2 o=b.2.2
instance decProfileArc (a b : JointCell (223*4)) (q o : Nat) : Decidable (profileArc a b q o) := inferInstanceAs (Decidable (q<19 ∧ (b.1.val,o)∈stepRows a.1.val q ∧ profile226.step a.2.1 q=b.2.1 ∧ profile226.step a.2.2 o=b.2.2))
def profileReachCheck (i : Fin ProfileNodes) : Prop := i.val=0 ∨ ((profileParent i).1.val<i.val ∧ profileArc (profileNode (profileParent i).1) (profileNode i) (profileParent i).2.1 (profileParent i).2.2)
instance decProfileReachCheck (i : Fin ProfileNodes) : Decidable (profileReachCheck i) := inferInstanceAs (Decidable (i.val=0 ∨ ((profileParent i).1.val<i.val ∧ profileArc (profileNode (profileParent i).1) (profileNode i) (profileParent i).2.1 (profileParent i).2.2)))
def profilePredCheck (i : Fin ProfileNodes) : Prop := profileMarked i=true → profileMarked (profilePred i).1=true ∧ profileArc (profileNode (profilePred i).1) (profileNode i) (profilePred i).2.1 (profilePred i).2.2
instance decProfilePredCheck (i : Fin ProfileNodes) : Decidable (profilePredCheck i) := inferInstanceAs (Decidable (profileMarked i=true → profileMarked (profilePred i).1=true ∧ profileArc (profileNode (profilePred i).1) (profileNode i) (profilePred i).2.1 (profilePred i).2.2))
theorem profile_origin : profileNode 0 = TerminalGraph.origin profile226 := by decide +kernel
#print axioms profile_origin
theorem profile_reach_cert_chunk0 : ∀ (a : Fin 15) , let i : Fin 55 := ⟨a.val+0,by have := a.isLt; omega⟩; profileReachCheck i := by decide +kernel
#print axioms profile_reach_cert_chunk0
theorem profile_reach_cert_chunk15 : ∀ (a : Fin 15) , let i : Fin 55 := ⟨a.val+15,by have := a.isLt; omega⟩; profileReachCheck i := by decide +kernel
#print axioms profile_reach_cert_chunk15
theorem profile_reach_cert_chunk30 : ∀ (a : Fin 15) , let i : Fin 55 := ⟨a.val+30,by have := a.isLt; omega⟩; profileReachCheck i := by decide +kernel
#print axioms profile_reach_cert_chunk30
theorem profile_reach_cert_chunk45 : ∀ (a : Fin 10) , let i : Fin 55 := ⟨a.val+45,by have := a.isLt; omega⟩; profileReachCheck i := by decide +kernel
#print axioms profile_reach_cert_chunk45
theorem profile_reach_cert : ∀ (i : Fin 55) , profileReachCheck i := by
  intro i 
  have hbound := i.isLt
  by_cases hh0 : i.val<15
  · have hh : i.val-0<15 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 55)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (profile_reach_cert_chunk0 ⟨i.val-0,hh⟩ )
  ·
    by_cases hh15 : i.val<30
    · have hh : i.val-15<15 := by omega
      have he : (⟨(i.val-15)+15,by omega⟩ : Fin 55)=i := Fin.ext (by change i.val-15+15=i.val; omega)
      simpa only [he] using (profile_reach_cert_chunk15 ⟨i.val-15,hh⟩ )
    ·
      by_cases hh30 : i.val<45
      · have hh : i.val-30<15 := by omega
        have he : (⟨(i.val-30)+30,by omega⟩ : Fin 55)=i := Fin.ext (by change i.val-30+30=i.val; omega)
        simpa only [he] using (profile_reach_cert_chunk30 ⟨i.val-30,hh⟩ )
      ·
        have hh : i.val-45<10 := by omega
        have he : (⟨(i.val-45)+45,by omega⟩ : Fin 55)=i := Fin.ext (by change i.val-45+45=i.val; omega)
        simpa only [he] using (profile_reach_cert_chunk45 ⟨i.val-45,hh⟩ )
#print axioms profile_reach_cert
theorem profile_pred_cert_chunk0 : ∀ (a : Fin 15) , let i : Fin 55 := ⟨a.val+0,by have := a.isLt; omega⟩; profilePredCheck i := by decide +kernel
#print axioms profile_pred_cert_chunk0
theorem profile_pred_cert_chunk15 : ∀ (a : Fin 15) , let i : Fin 55 := ⟨a.val+15,by have := a.isLt; omega⟩; profilePredCheck i := by decide +kernel
#print axioms profile_pred_cert_chunk15
theorem profile_pred_cert_chunk30 : ∀ (a : Fin 15) , let i : Fin 55 := ⟨a.val+30,by have := a.isLt; omega⟩; profilePredCheck i := by decide +kernel
#print axioms profile_pred_cert_chunk30
theorem profile_pred_cert_chunk45 : ∀ (a : Fin 10) , let i : Fin 55 := ⟨a.val+45,by have := a.isLt; omega⟩; profilePredCheck i := by decide +kernel
#print axioms profile_pred_cert_chunk45
theorem profile_pred_cert : ∀ (i : Fin 55) , profilePredCheck i := by
  intro i 
  have hbound := i.isLt
  by_cases hh0 : i.val<15
  · have hh : i.val-0<15 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 55)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (profile_pred_cert_chunk0 ⟨i.val-0,hh⟩ )
  ·
    by_cases hh15 : i.val<30
    · have hh : i.val-15<15 := by omega
      have he : (⟨(i.val-15)+15,by omega⟩ : Fin 55)=i := Fin.ext (by change i.val-15+15=i.val; omega)
      simpa only [he] using (profile_pred_cert_chunk15 ⟨i.val-15,hh⟩ )
    ·
      by_cases hh30 : i.val<45
      · have hh : i.val-30<15 := by omega
        have he : (⟨(i.val-30)+30,by omega⟩ : Fin 55)=i := Fin.ext (by change i.val-30+30=i.val; omega)
        simpa only [he] using (profile_pred_cert_chunk30 ⟨i.val-30,hh⟩ )
      ·
        have hh : i.val-45<10 := by omega
        have he : (⟨(i.val-45)+45,by omega⟩ : Fin 55)=i := Fin.ext (by change i.val-45+45=i.val; omega)
        simpa only [he] using (profile_pred_cert_chunk45 ⟨i.val-45,hh⟩ )
#print axioms profile_pred_cert
theorem profile_arc_succ {a b : JointCell (223*4)} {q o : Nat} (h : profileArc a b q o) : b ∈ TerminalGraph.succ profile226 a :=
  (TerminalGraph.succ_iff profile226 a b).2 ⟨q,h.1,(b.1.val,o),h.2.1,rfl,h.2.2.1,h.2.2.2⟩
theorem profile_node_reachable (i : Fin ProfileNodes) : TerminalGraph.Reach profile226 (profileNode i) := by
  have H : ∀ n : Nat, ∀ a : Fin ProfileNodes, a.val=n → TerminalGraph.Reach profile226 (profileNode a) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a he
      rcases profile_reach_cert a with hz|⟨hp,ha⟩
      · have hz' : a=0 := Fin.ext hz
        rw [hz',profile_origin]
        exact ProductTest.Saturate.Walk.start
      · exact ProductTest.Saturate.Walk.more (ih _ (by omega) _ rfl) (decide_eq_true (profile_arc_succ ha))
  exact H i.val i rfl
theorem profile_node_cofinal (i : Fin ProfileNodes) (hi : profileMarked i=true) : Cofinal profile226 (profileNode i) := by
  let P : JointCell (223*4) → Prop := fun a => ∃ j, profileMarked j=true ∧ profileNode j=a
  apply cofinal_of_predecessor profile226 P
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := ha
    exact profile_node_reachable j
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := ha
    obtain ⟨hm,hp⟩ := profile_pred_cert j hj
    exact ⟨profileNode (profilePred j).1,⟨(profilePred j).1,hm,rfl⟩,profile_arc_succ hp⟩
  · exact ⟨i,hi,rfl⟩
#print axioms profile_arc_succ
#print axioms profile_node_reachable
#print axioms profile_node_cofinal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
