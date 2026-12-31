return function build(specs){
 const outputs={};
 for(const e of specs){const [a,b,c,d]=e.out;
 let s=`theorem ${e.name}
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[${e.out.join(",")}]) :
    False := by
  have head3 := first_three_of_four (columnSum d n) ${a} ${b} ${c} ${d} head
  have room := accepted141049Ten[actual_room_five_of_three]
    t n ${a} ${b} ${c} d can head3 (by decide) (by decide)
  have mode : ∀ q R, Admissible R q → 4≤R →
      wordPrefix (nextColumns q R) 4=[${e.out.join(",")}] → carry q R=0 := by
    intro q R ad roomR image
${e.mode}  obtain ⟨r,R,canR,width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t n ${e.out.join(" ")} d room can head mode
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change carry q R=0 at zero
  have image := (image_four q R n d (by omega) maps).trans head
`;
 for(let i=0;i<4;i++){const lo=i?e.low[i-1]:0,hi=i?e.far[i-1]:0;
 s+=`  have y${i} : nextColumns q R ${i}=${e.out[i]} :=
    congrArg (fun xs : List Nat => xs.getD ${i} 0) image
  have cell${i} := accepted141049Ten[ng_cell] q R ${i} ${lo} ${hi} ${e.out[i]} ad (by omega)
    zero ${i?"low"+i:"rfl"} ${i?"far"+i:"(by simpa only [Nat.sub_zero] using zero)"} y${i}
`;
 if(e.out[i]===9)s+=`  obtain ⟨q${i}raw,_low${i+1},_far${i+1}⟩ :=
    accepted141049Ten[ng_zero_zero_nine_bit] (q ${i}) _ _ 1 (by decide) cell${i}
  have q${i} : q ${i}=${e.inside[i]} := by simpa using q${i}raw
`;
 else{s+=`  obtain ⟨q${i}raw,${i===3?"_":""}far${i+1}raw,${i===3?"_":""}low${i+1}⟩ := accepted141049Ten[ng_old_inverse]
    (q ${i}) ${lo} ${hi} ${e.out[i]} _ _ cell${i} (by decide) (by decide) (by decide) (by decide)
  have q${i} : q ${i}=${e.inside[i]} := by simpa using q${i}raw
`;if(i<3)s+=`  have far${i+1} : carry q (R-${i+1})=${e.far[i]} := by simpa using far${i+1}raw
`;}
 }
 s+=`  have source : wordPrefix q 4=[${e.inside.join(",")}] := by rw [prefix_four,q0,q1,q2,q3]
  exact ${e.target} (t-1) R r canR source

`;
 if(e.name==="actual_fourteen_ten_four_nine_impossible")s=s.replace("    intro q R ad roomR image","    intro q R ad _roomR image");
 outputs[e.key]=s;
 }
 return outputs;
};
