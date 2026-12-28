(function build(prior,result){
"use strict";
const lit=xs=>"["+xs.join(",")+"]";
const triples=result.triples;
const prelude=prior.slice(0,prior.indexOf("private def firstImage"))
 .replaceAll("EightBulkWidthSevenUpperTailExclusion","EightBulkWidthEightUpperTailExclusion")
 .replaceAll("existingUpperSevenHighBound","existingUpperEightHighBound")
 .replace(/\/\-![\s\S]*?\-\//,`/-! A width-eight obstruction for the actual phase-nine upper-tail value ten.
The SAME positive 304*k return, exact width eight, and supplied suffix
[6,10,10,6] are retained. The actual phase-eight preimage and accepted
sixth-cell profile give twenty-one complete phase-nine caps. Every cap
fails a literal physical frame equation by edge twenty.

All finite preimage certificates and window equalities below use ordinary
Lean decision. The complete phase-fifteen crop, actual carry scans, and
right boundary are preserved. Fifth SOURCE03 has a successful native run
but its root semantic admission remains pending in this frozen package.
This new source is UNCOMPILED. No suffix occurrence or return is supplied.
-/`);
const defs=`private def firstImage (v u p z r : Nat) : Nat :=
  v%10+((v+(u+(p+(z+r)/10)/10)/10)/10)%10

private def secondImage (v u p z r : Nat) : Nat :=
  (u+v/10)%10+(v+(u+(p+(z+r)/10)/10)/10)%10

private def thirdImage (v u p z r : Nat) : Nat :=
  (p+(u+v/10)/10)%10+(u+(p+(z+r)/10)/10)%10

private def fourthImage (v u p z r : Nat) : Nat :=
  (z+(p+(u+v/10)/10)/10)%10+(p+(z+r)/10)%10

private def imageCover (a b q : Nat) : Prop :=
  ${triples.map(t=>"(a="+t[0]+" ∧ b="+t[1]+" ∧ q="+t[2]+")").join(" ∨\n  ")}

private def imageImplication (v u p z r : Nat) : Prop :=
  fourthImage v u p z r=10 →
  ((thirdImage v u p z r=13 ∧
      (secondImage v u p z r+(firstImage v u p z r+1)/10)/10=1) ∨
   (thirdImage v u p z r=14 ∧
      (secondImage v u p z r+(firstImage v u p z r+1)/10)/10=0) ∨
   thirdImage v u p z r=18) →
  imageCover (firstImage v u p z r) (secondImage v u p z r)
    (thirdImage v u p z r)

`;
let tables="";
for(let v=0;v<19;v++)tables+=`private theorem image_table_${v} : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication ${v} u.val p.val 1 r.val ∧
    imageImplication ${v} u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

`;
const bounded=`private theorem bounded_image_triple
    (v u p z r a b q y e : Nat)
    (hv : v≤18) (hu : u≤18) (hp : p≤18) (hr : r≤1)
    (hz : z=1 ∨ z=10)
    (ha : a=firstImage v u p z r)
    (hb : b=secondImage v u p z r)
    (hq : q=thirdImage v u p z r)
    (hy : y=fourthImage v u p z r)
    (he : e=(b+(a+1)/10)/10)
    (hten : y=10)
    (hsix : (q=13 ∧ e=1) ∨ (q=14 ∧ e=0) ∨ q=18) :
    imageCover a b q := by
  have ht : imageImplication v u p 1 r ∧ imageImplication v u p 10 r := by
    have hvCases : ${Array.from({length:19},(_,v)=>"v="+v).join(" ∨ ")} := by omega
    rcases hvCases with ${Array(19).fill("rfl").join(" | ")}
${Array.from({length:19},(_,v)=>"    · exact image_table_"+v+" ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩").join("\n")}
  have hy' : fourthImage v u p z r=10 := hy.symm.trans hten
  have hsix' :
      (thirdImage v u p z r=13 ∧
        (secondImage v u p z r+(firstImage v u p z r+1)/10)/10=1) ∨
      (thirdImage v u p z r=14 ∧
        (secondImage v u p z r+(firstImage v u p z r+1)/10)/10=0) ∨
      thirdImage v u p z r=18 := by
    rw [←ha,←hb,←hq,←he]
    exact hsix
  have result : imageCover (firstImage v u p z r)
      (secondImage v u p z r) (thirdImage v u p z r) := by
    rcases hz with rfl | rfl
    · exact ht.1 hy' hsix'
    · exact ht.2 hy' hsix'
  simpa only [←ha,←hb,←hq] using result

/-- The current-cell equations use full-row indices eight through eleven.
The following reverse scan is twelve, strictly inside the full width
sixteen. All low and high values are scans of this same actual row. -/
private theorem actual_phase_nine_triple
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) :
    imageCover (capCell k R 9 8) (capCell k R 9 7) (capCell k R 9 6) := by
  let Q := fun u => fullRow k R u
  let A := fun u i => cell (Q u) (8+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (8+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (8+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=16 := by
    have hword := (existingPhaseElevenPorts u).1
    have hwidth := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hword,hwidth,hw]
  have hcap (u i : Nat) (hi : i≤7) : A u i=capCell k R u (8-i) := by
    have hword : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hind : 8-(8-i)=i := by omega
    change (word u++periodicRow (304*k) R u).getD (8+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(8-i)) 0
    rw [hw,hind,←hword]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u) i
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (Q u) (hedge u).1 (8+i)
  have hH : H 8 4≤1 :=
    existingUpperEightHighBound (Q 8) (hedge 8).1 (rightFrameAt 8).highIn 12
      (by change 0≤1; decide)
  have low8 : L 8 0=0 := by rfl
  have low9 : L 9 0=1 := by rfl
  have low81 : L 8 1=A 8 0/10 := by
    have hs := existingPhaseElevenLowSucc (Q 8) (rightFrameAt 8).lowIn 8
      (by rw [hlen]; decide)
    change L 8 1=(A 8 0+L 8 0)/10 at hs
    simpa only [low8,Nat.add_zero] using hs
  have low82 : L 8 2=(A 8 1+A 8 0/10)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 8) (rightFrameAt 8).lowIn 9
      (by rw [hlen]; decide)
    change L 8 2=(A 8 1+L 8 1)/10 at hs
    simpa only [low81] using hs
  have low83 : L 8 3=(A 8 2+(A 8 1+A 8 0/10)/10)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 8) (rightFrameAt 8).lowIn 10
      (by rw [hlen]; decide)
    change L 8 3=(A 8 2+L 8 2)/10 at hs
    simpa only [low82] using hs
  have low91 : L 9 1=(A 9 0+1)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn 8
      (by rw [hlen]; decide)
    change L 9 1=(A 9 0+L 9 0)/10 at hs
    simpa only [low9] using hs
  have low92 : L 9 2=(A 9 1+(A 9 0+1)/10)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn 9
      (by rw [hlen]; decide)
    change L 9 2=(A 9 1+L 9 1)/10 at hs
    simpa only [low91] using hs
  have high83 : H 8 3=(A 8 3+H 8 4)/10 := by
    have hs := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn 11
      (by rw [hlen]; decide)
    change H 8 3=(A 8 3+H 8 4)/10 at hs
    exact hs
  have high82 : H 8 2=(A 8 2+(A 8 3+H 8 4)/10)/10 := by
    have hs := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn 10
      (by rw [hlen]; decide)
    change H 8 2=(A 8 2+H 8 3)/10 at hs
    simpa only [high83] using hs
  have high81 : H 8 1=(A 8 1+(A 8 2+(A 8 3+H 8 4)/10)/10)/10 := by
    have hs := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn 9
      (by rw [hlen]; decide)
    change H 8 1=(A 8 1+H 8 2)/10 at hs
    simpa only [high82] using hs
  have high80 : H 8 0=(A 8 0+(A 8 1+(A 8 2+(A 8 3+H 8 4)/10)/10)/10)/10 := by
    have hs := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn 8
      (by rw [hlen]; decide)
    change H 8 0=(A 8 0+H 8 1)/10 at hs
    simpa only [high81] using hs
  have first : A 9 0=firstImage (A 8 0) (A 8 1) (A 8 2) (A 8 3) (H 8 4) := by
    have hs := right_cap_interior_step 8 8 (Q 8) (Q 9) (hedge 8)
      (by decide) (by rw [hlen]; decide) (by change 0≤8; decide)
      (by change 8<(Q 9).length; rw [hlen]; decide)
    change A 9 0=(A 8 0+L 8 0)%10+(0+H 8 0)%10 at hs
    simpa only [low8,high80,Nat.add_zero,Nat.zero_add,firstImage] using hs
  have second : A 9 1=secondImage (A 8 0) (A 8 1) (A 8 2) (A 8 3) (H 8 4) := by
    have hs := right_cap_interior_step 8 9 (Q 8) (Q 9) (hedge 8)
      (by decide) (by rw [hlen]; decide) (by change 0≤9; decide)
      (by change 9<(Q 9).length; rw [hlen]; decide)
    change A 9 1=(A 8 1+L 8 1)%10+(A 8 0+H 8 1)%10 at hs
    simpa only [low81,high81,secondImage] using hs
  have third : A 9 2=thirdImage (A 8 0) (A 8 1) (A 8 2) (A 8 3) (H 8 4) := by
    have hs := right_cap_interior_step 8 10 (Q 8) (Q 9) (hedge 8)
      (by decide) (by rw [hlen]; decide) (by change 0≤10; decide)
      (by change 10<(Q 9).length; rw [hlen]; decide)
    change A 9 2=(A 8 2+L 8 2)%10+(A 8 1+H 8 2)%10 at hs
    simpa only [low82,high82,thirdImage] using hs
  have fourth : A 9 3=fourthImage (A 8 0) (A 8 1) (A 8 2) (A 8 3) (H 8 4) := by
    have hs := right_cap_interior_step 8 11 (Q 8) (Q 9) (hedge 8)
      (by decide) (by rw [hlen]; decide) (by change 0≤11; decide)
      (by change 11<(Q 9).length; rw [hlen]; decide)
    change A 9 3=(A 8 3+L 8 3)%10+(A 8 2+H 8 3)%10 at hs
    simpa only [low83,high83,fourthImage] using hs
  have preceding := returning_phase_nine_suffix_predecessor k R hk h
    (by omega) ha hb hc hd
  have zcases : A 8 3=1 ∨ A 8 3=10 := by
    simpa only [hcap 8 3 (by decide)] using preceding.2.2.2.2.1
  have hy' : A 9 3=10 := (hcap 9 3 (by decide)).trans hy
  have profile := returning_phase_nine_upper_sixth_profile k R hk h
    (by omega) ha hb hc hd
  have selected := (profile.1 hy).1
  have carry : sixthLastLowAtNine k R=L 9 2 := by
    change lowAt (Q 9) (rightFrameAt 9).lowIn (2+(R 0).length)=L 9 2
    rw [hw]
    rfl
  have selected' :
      (A 9 2=13 ∧ L 9 2=1) ∨ (A 9 2=14 ∧ L 9 2=0) ∨ A 9 2=18 := by
    simpa only [hcap 9 2 (by decide),←carry] using selected
  have result := bounded_image_triple (A 8 0) (A 8 1) (A 8 2) (A 8 3) (H 8 4)
    (A 9 0) (A 9 1) (A 9 2) (A 9 3) (L 9 2)
    (hA 8 0) (hA 8 1) (hA 8 2) hH zcases
    first second third fourth low92 hy' selected'
  simpa only [hcap 9 0 (by decide),hcap 9 1 (by decide),hcap 9 2 (by decide)] using result

`;
const utilities=prior.slice(prior.indexOf("private theorem cancel_front"),prior.indexOf("private theorem seven_cells"));
let cells=`private theorem eight_cells (W : List Nat) (a b c d e f g h : Nat)
    (hlen : W.length=8)
    (h0 : W.getD 0 0=a) (h1 : W.getD 1 0=b)
    (h2 : W.getD 2 0=c) (h3 : W.getD 3 0=d)
    (h4 : W.getD 4 0=e) (h5 : W.getD 5 0=f)
    (h6 : W.getD 6 0=g) (h7 : W.getD 7 0=h) :
    W=[a,b,c,d,e,f,g,h] := by
`;
for(let i=0;i<8;i++){const pad=" ".repeat(2+2*i);cells+=pad+"cases W with\n"+pad+"| nil => cases hlen\n"+pad+"| cons x"+i+" W =>\n";}
const pad=" ".repeat(18);
cells+=pad+`have hz : W=[] := by
${pad}  apply List.length_eq_zero_iff.mp
${pad}  simp only [List.length_cons] at hlen
${pad}  omega
${pad}subst W
`;
for(let i=0;i<8;i++)cells+=pad+"change x"+i+"="+["a","b","c","d","e","f","g","h"][i]+" at h"+i+"\n";
cells+=pad+"rw [h0,h1,h2,h3,h4,h5,h6,h7]\n\n";
let paths="";
for(let i=0;i<result.continuations.length;i++){
 const c=result.continuations[i]; if(c.first_failure===null)throw Error("Surviving path");
 paths+=`private theorem path_${i}_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=${lit(c.initial)}) : False := by
`;
 for(const r of c.trace){
  if(r.accepted)paths+=`  have h${r.phase+1} : U ${r.phase+1}=${lit(r.target_cap)} := by
    apply unique_cap_successor ${r.phase} ${lit(r.source_cap)} (U ${r.phase+1}) ${lit(r.target_cap)}
    · simpa only [h${r.phase}] using hedge ${r.phase}
    · decide
`;
  else if(r.checks.target_bulk===false){
    const q=r.target_row.slice(0,8).findIndex((v,j)=>v!==r.expected_next_word[j]);
    const raw=q+r.frame.targetLeft.length;
    paths+=`  have bad := congrArg (fun W : List Nat => W.getD ${raw} 0) (hedge ${r.phase}).2.2.1
  rw [h${r.phase}] at bad
  change ${r.window[raw]}=${r.expected_next_word[q]} at bad
  omega

`;
  }else if(r.checks.target_right===false&&r.frame.targetRight.length===1){
    paths+=`  have bad := congrArg (fun W : List Nat => W.reverse.getD 0 0) (hedge ${r.phase}).2.2.1
  rw [h${r.phase}] at bad
  simp only [List.reverse_append] at bad
  change ${r.window[r.window.length-1]}=${r.frame.targetRight[0]} at bad
  omega

`;
  }else throw Error("Unsupported failure "+i);
 }
}
const mainHeader=`/-- At width eight, fifth-last ten cannot precede the supplied phase-nine
suffix in the SAME positive 304*k return. The width is exact, and no
occurrence of that suffix or of an initial finite case is asserted. -/
theorem returning_width_eight_fifth_last_not_ten
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    capCell k R 9 5≠10 := by
  intro hy
  let U := periodicRow (304*k) R
  have hedge (u : Nat) :
      Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen : (U 9).length=8 := (existingPhaseElevenWidth k R hk h 9).trans hw
`;
let main=mainHeader;
for(let d=8;d>=1;d--)main+=`  have c${d} : capCell k R 9 ${d}=(U 9).getD ${8-d} 0 := by
    unfold capCell
    rw [hw]
    rfl
`;
main+=`  have cover := actual_phase_nine_triple k R hk h hw ha hb hc hd hy
  unfold imageCover at cover
  rcases cover with ${triples.map((_,i)=>"case"+i).join(" | ")}
`;
for(let i=0;i<triples.length;i++){
 const t=triples[i],cap=t.concat([10,6,10,10,6]);
 main+=`  · have row9 : U 9=${lit(cap)} :=
      eight_cells (U 9) ${cap.join(" ")} hlen
        (c8.symm.trans case${i}.1) (c7.symm.trans case${i}.2.1)
        (c6.symm.trans case${i}.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_${i}_impossible U hedge row9
`;
}
const corollary=`
/-- The exact preceding-row upper bound sharpens to nine at width eight.
The same witness and complete supplied suffix are retained. -/
theorem returning_width_eight_fifth_last_le_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    capCell k R 9 5≤9 := by
  have upper := returning_phase_nine_fifth_last_le_ten k R hk h (by omega) ha hb hc hd
  have excluded := returning_width_eight_fifth_last_not_ten k R hk h hw ha hb hc hd
  omega

#print axioms returning_width_eight_fifth_last_not_ten
#print axioms returning_width_eight_fifth_last_le_nine
end NeutralNineCap.EightBulkWidthEightUpperTailExclusion
`;
return prelude+defs+tables+bounded+utilities+cells+paths+main+corollary;
})
