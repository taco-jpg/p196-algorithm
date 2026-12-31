function ngProfile(name,ys,xs,lows,fars){
let s=`private theorem ${name}
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 3≤K)
    (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[${ys.join(",")}]) :
    wordPrefix q 3=[${xs.join(",")}] ∧
      carry q 1=${lows[0]} ∧ carry q (K-1)=${fars[0]} ∧
      carry q 2=${lows[1]} ∧ carry q (K-2)=${fars[1]} ∧
      carry q 3=${lows[2]} ∧ carry q (K-3)=${fars[2]} := by
`;
for(let i=0;i<3;i++)s+=`  have y${i} : nextColumns q K ${i}=${ys[i]} :=
    congrArg (fun xs : List Nat => xs.getD ${i} 0) head
`;
for(let i=0;i<3;i++){
const lo=i?lows[i-1]:0,hi=i?fars[i-1]:0;
s+=`  obtain ⟨q${i},far${i+1},low${i+1}⟩ := nongrowing_inverse_at q K ${i} ${ys[i]} ${lo} ${hi}
    ha (by omega) zero ${i?"low"+i:"rfl"} ${i?"far"+i:"(by simpa using zero)"} y${i}
    (by decide) (by decide) (by decide) (by decide)
  change q ${i}=${xs[i]} at q${i}
  change carry q (K-${i+1})=${fars[i]} at far${i+1}
  change carry q ${i+1}=${lows[i]} at low${i+1}
`;}
s+=`  have source : wordPrefix q 3=[${xs.join(",")}] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩
`;
return s;
}
