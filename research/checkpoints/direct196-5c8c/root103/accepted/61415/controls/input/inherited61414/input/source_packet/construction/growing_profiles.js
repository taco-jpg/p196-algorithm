function gProfile(name,v,B,C,y){
return `private theorem ${name}
    (q : Nat → Nat) (K Y : Nat) (ha : Admissible K q) (room : 4≤K)
    (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 4=[${v},${y},${y},Y]) :
    ∃ a j f : Nat, a<2 ∧ j<2 ∧ f<2 ∧
      wordPrefix q 3=[${v+9},${B}+9*a,${C}+9*j] ∧
      carry q 1=1 ∧ carry q (K-1)=a ∧
      carry q 2=a ∧ carry q (K-2)=j ∧
      carry q 3=j ∧ carry q (K-3)=f ∧
      SevenColumn.carry (${C}+9*j) f=j ∧
      OverflowTail [${y},${y},Y] (segment q 1 3) ${v+9} 1 1 := by
  have y1 : nextColumns q K 1=${y} :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=${y} :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,tail⟩ := growing_four_frame ${v} ${y} ${y} Y
    (by decide) (by decide) q K ha room one head
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0]
  let a := carry q (K-1)
  let j := carry q (K-2)
  let f := carry q (K-3)
  have abit : a<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
    change carry q (K-1)<2
    omega
  have jbit : j<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
    change carry q (K-2)<2
    omega
  have fbit : f<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    change carry q (K-3)<2
    omega
  have upper1 : carry q (K-1+1)=1 := by
    rw [show K-1+1=K by omega]
    exact one
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q K 1 ${v} ${B} 1
    ha (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 (by simpa using y1)
  have upper2 : carry q (K-2+1)=a := by
    rw [show K-2+1=K-1 by omega]
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance q K 2 ${B} ${C} a
    ha (by decide) (by omega) one (by decide) (by decide) abit
    (by simpa using q1) low2 upper2 (by simpa using y2)
  have back : SevenColumn.carry (${C}+9*j) f=j := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,q2] at h
    exact h.symm
  have source : wordPrefix q 3=[${v+9},${B}+9*a,${C}+9*j] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨a,j,f,abit,jbit,fbit,source,low1,rfl,low2,rfl,low3,rfl,back,tail⟩
`;
}
