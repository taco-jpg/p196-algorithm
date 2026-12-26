function buildE17R3DeductiveRepair(r2Source){
 const start=r2Source.indexOf("private theorem scalar_mirrored_seven_rows\n"),end=r2Source.indexOf("\nprivate theorem values_to_incoming_profiles",start);if(start<0||end<0)throw Error("Exact scalar declaration missing");
 const block=r2Source.slice(start,end),split=block.indexOf(" := by\n");if(split<0)throw Error("Scalar proof delimiter missing");const header=block.slice(0,split+7);
 const proof=`  have hQLower : 9≤q := by
    rcases hAllowed with h9 | h10 | h11 | h14 <;> omega
  unfold MirroredSeventeenRows
  rcases hValues with hX | hX | hX | hX
  · have hEtaOne : eta=1 := by omega
    have hTNine : t=9 := by omega
    have hThetaZero : theta=0 := by omega
    have hRNine : r=9 := by omega
    have hPhiOne : phi=1 := by omega
    exact Or.inl ⟨hX,hTNine,hRNine,by omega,hEtaOne,hThetaZero,
      hPhiOne,by omega,by omega,by omega⟩
  · have hTBounds : 4≤t ∧ t≤5 := by omega
    have hRBounds : 9≤r ∧ r≤12 := by omega
    have hRNine : r=9 := by omega
    have hTFour : t=4 := by omega
    have hEtaZero : eta=0 := by omega
    have hThetaZero : theta=0 := by omega
    have hPhiOne : phi=1 := by omega
    exact Or.inr (Or.inl ⟨hX,hTFour,hRNine,by omega,hEtaZero,hThetaZero,
      hPhiOne,by omega,by omega,by omega⟩)
  · by_cases hEtaZero : eta=0
    · have hTSix : t=6 := by omega
      have hRBounds : 13≤r ∧ r≤14 := by omega
      have hRFourteen : r=14 := by omega
      have hThetaOne : theta=1 := by omega
      have hPhiOne : phi=1 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hX,hTSix,hRFourteen,by omega,
        hEtaZero,hThetaOne,hPhiOne,by omega,by omega,by omega⟩))
    · have hEtaOne : eta=1 := by omega
      have hTSeven : t=7 := by omega
      have hRValue : r=15+theta := by omega
      have hThetaZero : theta=0 := by
        rcases hAllowed with h9 | h10 | h11 | h14 <;> omega
      have hRFifteen : r=15 := by omega
      have hPhiCases : phi=0 ∨ phi=1 := by omega
      rcases hPhiCases with hPhiZero | hPhiOne
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hX,hTSeven,hRFifteen,by omega,hEtaOne,hThetaZero,
            hPhiZero,by omega,by omega,by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hX,hTSeven,hRFifteen,by omega,hEtaOne,hThetaZero,
            hPhiOne,by omega,by omega,by omega⟩))))
  · by_cases hEtaZero : eta=0
    · have hTEight : t=8 := by omega
      have hRValue : r=17+theta := by omega
      have hThetaZero : theta=0 := by
        rcases hAllowed with h9 | h10 | h11 | h14 <;> omega
      have hRSeventeen : r=17 := by omega
      have hPhiZero : phi=0 := by
        rcases hAllowed with h9 | h10 | h11 | h14 <;> omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hX,hTEight,hRSeventeen,by omega,hEtaZero,hThetaZero,
          hPhiZero,by omega,by omega,by omega⟩)))))
    · have hEtaOne : eta=1 := by omega
      have hTNine : t=9 := by omega
      have hThetaZero : theta=0 := by omega
      have hRNine : r=9 := by omega
      have hPhiOne : phi=1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hX,hTNine,hRNine,by omega,hEtaOne,hThetaZero,
          hPhiOne,by omega,by omega,by omega⟩)))))
`;
 const replacement=header+proof;if(header!==block.slice(0,split+7))throw Error("Header drift");const source=r2Source.slice(0,start)+replacement+r2Source.slice(end);
 return{source,old_block:block,new_block:replacement,old_proof:block.slice(split+7),new_proof:proof,header,changed_declaration:"scalar_mirrored_seven_rows",scope:"Only the private scalar proof body changes; actual seven rows, public33 arguments, public proof and complete full1 audit remain unchanged.",native:false};
}
