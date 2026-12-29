import CofinalNodeChecks4A
import CofinalNodeChecks4B
import CofinalNodeChecks4
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem reach_cert : ∀ (i : Fin 527), reachCheck i := by
  intro i
  have hbound := i.isLt
  by_cases hh0 : i.val<40
  · have hh : i.val-0<40 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (reach_cert_chunk0 ⟨i.val-0,hh⟩)
  ·
    by_cases hh40 : i.val<80
    · have hh : i.val-40<40 := by omega
      have he : (⟨(i.val-40)+40,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-40+40=i.val; omega)
      simpa only [he] using (reach_cert_chunk40 ⟨i.val-40,hh⟩)
    ·
      by_cases hh80 : i.val<120
      · have hh : i.val-80<40 := by omega
        have he : (⟨(i.val-80)+80,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-80+80=i.val; omega)
        simpa only [he] using (reach_cert_chunk80 ⟨i.val-80,hh⟩)
      ·
        by_cases hh120 : i.val<160
        · have hh : i.val-120<40 := by omega
          have he : (⟨(i.val-120)+120,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-120+120=i.val; omega)
          simpa only [he] using (reach_cert_chunk120 ⟨i.val-120,hh⟩)
        ·
          by_cases hh160 : i.val<200
          · have hh : i.val-160<40 := by omega
            have he : (⟨(i.val-160)+160,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-160+160=i.val; omega)
            simpa only [he] using (reach_cert_chunk160 ⟨i.val-160,hh⟩)
          ·
            by_cases hh200 : i.val<240
            · have hh : i.val-200<40 := by omega
              have he : (⟨(i.val-200)+200,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-200+200=i.val; omega)
              simpa only [he] using (reach_cert_chunk200 ⟨i.val-200,hh⟩)
            ·
              by_cases hh240 : i.val<280
              · have hh : i.val-240<40 := by omega
                have he : (⟨(i.val-240)+240,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-240+240=i.val; omega)
                simpa only [he] using (reach_cert_chunk240 ⟨i.val-240,hh⟩)
              ·
                by_cases hh280 : i.val<320
                · have hh : i.val-280<40 := by omega
                  have he : (⟨(i.val-280)+280,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-280+280=i.val; omega)
                  simpa only [he] using (reach_cert_chunk280 ⟨i.val-280,hh⟩)
                ·
                  by_cases hh320 : i.val<360
                  · have hh : i.val-320<40 := by omega
                    have he : (⟨(i.val-320)+320,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-320+320=i.val; omega)
                    simpa only [he] using (reach_cert_chunk320 ⟨i.val-320,hh⟩)
                  ·
                    by_cases hh360 : i.val<400
                    · have hh : i.val-360<40 := by omega
                      have he : (⟨(i.val-360)+360,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-360+360=i.val; omega)
                      simpa only [he] using (reach_cert_chunk360 ⟨i.val-360,hh⟩)
                    ·
                      by_cases hh400 : i.val<440
                      · have hh : i.val-400<40 := by omega
                        have he : (⟨(i.val-400)+400,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-400+400=i.val; omega)
                        simpa only [he] using (reach_cert_chunk400 ⟨i.val-400,hh⟩)
                      ·
                        by_cases hh440 : i.val<480
                        · have hh : i.val-440<40 := by omega
                          have he : (⟨(i.val-440)+440,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-440+440=i.val; omega)
                          simpa only [he] using (reach_cert_chunk440 ⟨i.val-440,hh⟩)
                        ·
                          by_cases hh480 : i.val<520
                          · have hh : i.val-480<40 := by omega
                            have he : (⟨(i.val-480)+480,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-480+480=i.val; omega)
                            simpa only [he] using (reach_cert_chunk480 ⟨i.val-480,hh⟩)
                          ·
                            have hh : i.val-520<7 := by omega
                            have he : (⟨(i.val-520)+520,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-520+520=i.val; omega)
                            simpa only [he] using (reach_cert_chunk520 ⟨i.val-520,hh⟩)
#print axioms reach_cert
theorem pred_cert : ∀ (i : Fin 527), predCheck i := by
  intro i
  have hbound := i.isLt
  by_cases hh0 : i.val<40
  · have hh : i.val-0<40 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (pred_cert_chunk0 ⟨i.val-0,hh⟩)
  ·
    by_cases hh40 : i.val<80
    · have hh : i.val-40<40 := by omega
      have he : (⟨(i.val-40)+40,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-40+40=i.val; omega)
      simpa only [he] using (pred_cert_chunk40 ⟨i.val-40,hh⟩)
    ·
      by_cases hh80 : i.val<120
      · have hh : i.val-80<40 := by omega
        have he : (⟨(i.val-80)+80,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-80+80=i.val; omega)
        simpa only [he] using (pred_cert_chunk80 ⟨i.val-80,hh⟩)
      ·
        by_cases hh120 : i.val<160
        · have hh : i.val-120<40 := by omega
          have he : (⟨(i.val-120)+120,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-120+120=i.val; omega)
          simpa only [he] using (pred_cert_chunk120 ⟨i.val-120,hh⟩)
        ·
          by_cases hh160 : i.val<200
          · have hh : i.val-160<40 := by omega
            have he : (⟨(i.val-160)+160,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-160+160=i.val; omega)
            simpa only [he] using (pred_cert_chunk160 ⟨i.val-160,hh⟩)
          ·
            by_cases hh200 : i.val<240
            · have hh : i.val-200<40 := by omega
              have he : (⟨(i.val-200)+200,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-200+200=i.val; omega)
              simpa only [he] using (pred_cert_chunk200 ⟨i.val-200,hh⟩)
            ·
              by_cases hh240 : i.val<280
              · have hh : i.val-240<40 := by omega
                have he : (⟨(i.val-240)+240,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-240+240=i.val; omega)
                simpa only [he] using (pred_cert_chunk240 ⟨i.val-240,hh⟩)
              ·
                by_cases hh280 : i.val<320
                · have hh : i.val-280<40 := by omega
                  have he : (⟨(i.val-280)+280,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-280+280=i.val; omega)
                  simpa only [he] using (pred_cert_chunk280 ⟨i.val-280,hh⟩)
                ·
                  by_cases hh320 : i.val<360
                  · have hh : i.val-320<40 := by omega
                    have he : (⟨(i.val-320)+320,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-320+320=i.val; omega)
                    simpa only [he] using (pred_cert_chunk320 ⟨i.val-320,hh⟩)
                  ·
                    by_cases hh360 : i.val<400
                    · have hh : i.val-360<40 := by omega
                      have he : (⟨(i.val-360)+360,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-360+360=i.val; omega)
                      simpa only [he] using (pred_cert_chunk360 ⟨i.val-360,hh⟩)
                    ·
                      by_cases hh400 : i.val<440
                      · have hh : i.val-400<40 := by omega
                        have he : (⟨(i.val-400)+400,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-400+400=i.val; omega)
                        simpa only [he] using (pred_cert_chunk400 ⟨i.val-400,hh⟩)
                      ·
                        by_cases hh440 : i.val<480
                        · have hh : i.val-440<40 := by omega
                          have he : (⟨(i.val-440)+440,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-440+440=i.val; omega)
                          simpa only [he] using (pred_cert_chunk440 ⟨i.val-440,hh⟩)
                        ·
                          by_cases hh480 : i.val<520
                          · have hh : i.val-480<40 := by omega
                            have he : (⟨(i.val-480)+480,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-480+480=i.val; omega)
                            simpa only [he] using (pred_cert_chunk480 ⟨i.val-480,hh⟩)
                          ·
                            have hh : i.val-520<7 := by omega
                            have he : (⟨(i.val-520)+520,by omega⟩ : Fin 527) = i := Fin.ext (by change i.val-520+520=i.val; omega)
                            simpa only [he] using (pred_cert_chunk520 ⟨i.val-520,hh⟩)
#print axioms pred_cert

theorem arc_succ {a b : JointCell 223} {q o : Nat} (h : certArc a b q o) : b ∈ TerminalGraph.succ compact a :=
  (TerminalGraph.succ_iff compact a b).2 ⟨q,h.1,(b.1.val,o),h.2.1,rfl,h.2.2.1,h.2.2.2⟩
theorem node_reachable (i : Fin CNodes)  : TerminalGraph.Reach compact (node i) := by
  have H : ∀ n : Nat, ∀ a : Fin CNodes, a.val=n → TerminalGraph.Reach compact (node a) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a he
      rcases reach_cert a with hz|⟨hp,ha⟩
      · have hz' : a=0 := Fin.ext hz
        rw [hz',origin_node]
        exact ProductTest.Saturate.Walk.start
      · have hlt : (parent a).1.val<n := by omega
        exact ProductTest.Saturate.Walk.more (ih _ hlt _ rfl) (decide_eq_true (arc_succ ha))
  exact H i.val i rfl
theorem node_cofinal (i : Fin CNodes) (hi : marked i = true) : Cofinal compact (node i) := by
  let P : JointCell 223 → Prop := fun a => ∃ j, marked j=true ∧ node j=a
  apply cofinal_of_predecessor compact P
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := ha
    exact node_reachable j
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := ha
    obtain ⟨hm,hp⟩ := pred_cert j hj
    exact ⟨node (pred j).1,⟨(pred j).1,hm,rfl⟩,arc_succ hp⟩
  · exact ⟨i,hi,rfl⟩
#print axioms arc_succ
#print axioms node_reachable
#print axioms node_cofinal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
