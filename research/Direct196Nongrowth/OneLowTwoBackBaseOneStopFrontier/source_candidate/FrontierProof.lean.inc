private theorem existing_advanced_frontier
    (e u : Nat → Nat) (E L currentStop selected : Nat)
    (hAdvanced : BaseOneAdvancedComplete e u E L currentStop selected) :
    BaseOneSurvivingDeparture e u E L currentStop selected := by
  have hPosition := hAdvanced.1.1.2.2
  rcases hPosition with hStrict | hEqual
  · obtain ⟨hBefore,_hQ,hRows⟩ := hStrict
    rcases hRows with hFour | hSeven | hEight
    · exact Or.inl ⟨hBefore,hFour.1,hAdvanced.1.2 hFour.1⟩
    · exact Or.inr (Or.inl ⟨hBefore,hSeven.1,hAdvanced.2.1 hSeven.1⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨hBefore,hEight.1,hAdvanced.2.2 hBefore hEight.1⟩))
  · exact Or.inr (Or.inr (Or.inr hEqual))

private theorem existing_advanced_endpoint
    (e u : Nat → Nat) (E L currentStop selected : Nat)
    (hAdvanced : BaseOneAdvancedComplete e u E L currentStop selected)
    (hEndpoint : selected=E) :
    BaseOneEndpointDeparture e u E L currentStop selected := by
  have hFrontier := existing_advanced_frontier e u E L currentStop selected hAdvanced
  rcases hFrontier with hFour | hSeven | hEight | hEqual
  · exact Or.inl hFour
  · have hSaved : OddSevenFollowing e u E L currentStop selected := hSeven.2.2
    obtain ⟨_,_,hRoom,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hPosition⟩ := hSaved
    have hStrict : (currentStop+1)+1<selected := by
      rw [hEndpoint]
      exact hRoom
    have hValues : u ((currentStop+1)+1)=7 ∨ u ((currentStop+1)+1)=8 := by
      rcases hPosition with hBefore | hAt
      · exact hBefore.2.2
      · have hBad : ¬((currentStop+1)+1)=selected := Nat.ne_of_lt hStrict
        exact False.elim (hBad hAt.1)
    exact Or.inr (Or.inl ⟨hSeven.1,hSeven.2.1,hSeven.2.2,hStrict,hValues⟩)
  · have hSaved : OddEightFollowing e u E L currentStop selected := hEight.2.2
    obtain ⟨_,_,hRoom,_,_,_,_,_,_,_,_,_,_,_,_,_,hThirteen,_,_,_,_,hPosition⟩ := hSaved
    have hStrict : (currentStop+1)+1<selected := by
      rw [hEndpoint]
      exact hRoom
    have hNine : MirroredThirdRow u L ((currentStop+1)+1)=9 := by
      rcases hPosition with hBefore | hAt
      · exact hBefore.2
      · have hBad : ¬((currentStop+1)+1)=selected := Nat.ne_of_lt hStrict
        exact False.elim (hBad hAt.1)
    exact Or.inr (Or.inr
      ⟨hEight.1,hEight.2.1,hEight.2.2,hStrict,hThirteen,hNine⟩)
  · have hRoom : currentStop+1<E := hAdvanced.1.1.2.1.2.2.1
    have hAt : currentStop+1=E := hEqual.1.trans hEndpoint
    have hBad : ¬currentStop+1=E := Nat.ne_of_lt hRoom
    exact False.elim (hBad hAt)

