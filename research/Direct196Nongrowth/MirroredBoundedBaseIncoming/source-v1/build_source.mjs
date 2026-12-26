function buildBoundedBaseIncoming(copies,point) {
 const ns="P196.Direct196Nongrowth.ElevenFiveFourMirroredBoundedBaseIncoming";
 const eRows=(e,u,b,l)=>[
   [9,10,1,1],[12,4,0,0],[12,13,1,1],[13,5,0,0],
   [13,14,1,1],[14,6,0,0],[14,15,1,1]
 ].map(([U,E,B,L])=>"("+u+"="+U+" ∧ "+e+"="+E+" ∧ "+b+"="+B+" ∧ "+l+"="+L+")").join(" ∨\n    ");
 const aRows=(a,e,alpha,inner,back,low,base)=>
  "("+e+"+1="+base+" ∧ "+a+"=9 ∧ "+back+"=0 ∧ "+low+"=1 ∧ "+alpha+"=1 ∧ "+inner+"=0) ∨\n"+
  "    ("+e+"="+base+" ∧ (("+a+"=0 ∧ "+back+"=0 ∧ "+low+"=0) ∨\n"+
  "      ("+a+"=9 ∧ "+back+"=1 ∧ "+low+"=1 ∧ "+alpha+"=1 ∧ "+inner+"=1))) ∨\n"+
  "    ("+base+"+1≤"+e+" ∧ "+e+"≤"+base+"+8 ∧ "+a+"="+e+"-"+base+"+9*"+back+" ∧ "+low+"="+back+") ∨\n"+
  "    ("+e+"="+base+"+9 ∧ (("+a+"=9 ∧ "+back+"=0 ∧ "+low+"=0 ∧ "+alpha+"=0 ∧ "+inner+"=0) ∨\n"+
  "      ("+a+"=18 ∧ "+back+"=1 ∧ "+low+"=1))) ∨\n"+
  "    ("+e+"="+base+"+10 ∧ "+a+"=9 ∧ "+back+"=1 ∧ "+low+"=0 ∧ "+alpha+"=0 ∧ "+inner+"=1)";
 const defs="def IncomingEFromEightCases (e u back low : Nat) : Prop :=\n    "+eRows("e","u","back","low")+"\n\n"+
 "def IncomingBaseCases (a e alpha inner back low base : Nat) : Prop :=\n    "+aRows("a","e","alpha","inner","back","low","base")+"\n\n";
 const scalar=String.raw`private theorem regular_e_bounds (a alpha back low e base : Nat)
    (hAlpha : alpha≤1) (hBack : back≤1)
    (hLow : low=(a+alpha)/10)
    (hBalance : a+back+base=e+10*low) :
    base≤e+1 ∧ e≤base+10 := by
  have hMod := Nat.mod_add_div (a+alpha) 10
  have hRemainder : (a+alpha)%10<10 := Nat.mod_lt (a+alpha) (by decide)
  rw [← hLow] at hMod
  omega

private theorem from_eight_cases
    (e u alpha inner back low : Nat)
    (hLower : 3≤e) (hUpper : e≤18)
    (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(e+inner)/10) (hLow : low=(e+alpha)/10)
    (hBalance : e+back+8=u+10*low)
    (hCover : u=9 ∨ u=12 ∨ u=13 ∨ u=14) :
    IncomingEFromEightCases e u back low := by
  unfold IncomingEFromEightCases
  by_cases hSmall : e≤8
  · have hb : back=0 := by omega
    have hl : low=0 := by omega
    rcases hCover with h9 | h12 | h13 | h14
    · omega
    · exact Or.inr (Or.inl ⟨h12,by omega,hb,hl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h13,by omega,hb,hl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h14,by omega,hb,hl⟩)))))
  · by_cases hNine : e=9
    · have hb : back≤1 := by omega
      have hl : low≤1 := by omega
      rcases hCover with h9 | h12 | h13 | h14 <;> omega
    · have hb : back=1 := by omega
      have hl : low=1 := by omega
      rcases hCover with h9 | h12 | h13 | h14
      · exact Or.inl ⟨h9,by omega,hb,hl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h12,by omega,hb,hl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h13,by omega,hb,hl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h14,by omega,hb,hl⟩)))))

private theorem incoming_a_complete
    (a e alpha inner back low base : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hBalance : a+back+base=e+10*low) :
    IncomingBaseCases a e alpha inner back low base := by
  unfold IncomingBaseCases
  by_cases hSmall : a≤8
  · have hb : back=0 := by omega
    have hl : low=0 := by omega
    by_cases hZero : a=0
    · exact Or.inr (Or.inl ⟨by omega,Or.inl ⟨hZero,hb,hl⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩))
  · by_cases hNine : a=9
    · have hAlphaCases : alpha=0 ∨ alpha=1 := by omega
      have hInnerCases : inner=0 ∨ inner=1 := by omega
      rcases hAlphaCases with hA | hA <;> rcases hInnerCases with hI | hI
      · have hb : back=0 := by omega
        have hl : low=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,Or.inl ⟨hNine,hb,hl,hA,hI⟩⟩)))
      · have hb : back=1 := by omega
        have hl : low=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,hNine,hb,hl,hA,hI⟩)))
      · have hb : back=0 := by omega
        have hl : low=1 := by omega
        exact Or.inl ⟨by omega,hNine,hb,hl,hA,hI⟩
      · have hb : back=1 := by omega
        have hl : low=1 := by omega
        exact Or.inr (Or.inl ⟨by omega,Or.inr ⟨hNine,hb,hl,hA,hI⟩⟩)
    · have hb : back=1 := by omega
      have hl : low=1 := by omega
      by_cases hEighteen : a=18
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,Or.inr ⟨hEighteen,hb,hl⟩⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩))

private theorem select_nine_e (e u back low : Nat) (hU : u=9)
    (hCases : IncomingEFromEightCases e u back low) :
    e=10 ∧ back=1 ∧ low=1 := by
  rcases hCases with h9 | h12a | h12b | h13a | h13b | h14a | h14b
  · exact h9.2
  · have h := h12a.1; omega
  · have h := h12b.1; omega
  · have h := h13a.1; omega
  · have h := h13b.1; omega
  · have h := h14a.1; omega
  · have h := h14b.1; omega

private theorem select_nine_a (a e alpha inner back low base : Nat)
    (hBase : 4≤base ∧ base≤9) (hE : e=10)
    (hCases : IncomingBaseCases a e alpha inner back low base) :
    a=(10-base)+9*back ∧ low=back := by
  rcases hCases with hMinus | hZero | hRegular | hNine | hTen
  · have h := hMinus.1; omega
  · have h := hZero.1; omega
  · rw [hE] at hRegular
    exact hRegular.2.2
  · have h := hNine.1; omega
  · have h := hTen.1; omega

`;
 const args=String.raw`    (a e u : Nat → Nat) (A E L k base : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hEA : E=A+1) (hLE : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hRoom : k+1<A) (hBase : 4≤base ∧ base≤9)
    (hAPrevious : a k=base+9*carry a (A-k))
    (hALow : carry a (k+1)=carry a (A-k))
    (hEPrevious : e k=8+9*carry e (E-k))
    (hELow : carry e (k+1)=carry e (E-k))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u (k+1)=0) (hUB : carry u (L-(k+1))=1)
    (hTL : carry (nextColumns u L) (k+1)=1)
    (hTB : carry (nextColumns u L) (L-(k+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (k+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(k+1))=1)
    (hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)`;
 const pointGoal="MirroredInletFourRows u L p";
 const eGoal="IncomingEFromEightCases (e p) (u p) (carry e (E-p)) (carry e (p+1))";
 const aGoal="IncomingBaseCases (a p) (e p) alpha delta beta low base";
 const goal=String.raw`    let p := k+1
    let alpha := carry a (A-k)
    let delta := carry a (A-(p+1))
    let beta := carry a (A-p)
    let low := carry a (p+1)
    `+pointGoal+String.raw` ∧
    alpha≤1 ∧ delta≤1 ∧ beta≤1 ∧
    base≤e p+1 ∧ e p≤base+10 ∧
    a p+beta+base=e p+10*low ∧
    e p+carry e (E-p)+8=u p+10*carry e (p+1) ∧
    `+eGoal+" ∧\n    "+aGoal+String.raw` ∧
    (u p=9 →
      e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1 ∧
      a p=(10-base)+9*beta ∧ low=beta)`;
 const proof=String.raw`  let p := k+1
  have hpE : p<E := by dsimp [p]; omega
  have hpL : p<L := by omega
  have hRows := ElevenFiveFourMirroredEightOneIncoming.actual_reflected_mirrored_nine_rows
    u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9
  have hUCover : u p=9 ∨ u p=12 ∨ u p=13 ∨ u p=14 := by
    rcases hRows with h9 | h12 | h13 | h14
    · exact Or.inl h9.1
    · exact Or.inr (Or.inl h12.1)
    · exact Or.inr (Or.inr (Or.inl h13.1))
    · exact Or.inr (Or.inr (Or.inr h14.1))
  have hAData := regular_incoming_data a e A E k base ha hEA hag hae
    hRoom hAPrevious hALow
  obtain ⟨hA,hAlpha,hDelta,hBeta,hABack,hANext,hABalance⟩ := hAData
  have hEData := regular_incoming_data e u E L k 8 he hLE heg heu
    hpE hEPrevious hELow
  obtain ⟨hE,hEAlpha,hEDelta,hEBackBound,hEBack,hENext,hEBalance⟩ := hEData
  have hRange := regular_e_bounds (a p) (carry a (A-k))
    (carry a (A-p)) (carry a (p+1)) (e p) base
    hAlpha hBeta hANext hABalance
  have hELower : 3≤e p := by
    have hBaseLower := hBase.1
    have hLower := hRange.1
    omega
  have hECases := from_eight_cases (e p) (u p) (carry e (E-k))
    (carry e (E-(p+1))) (carry e (E-p)) (carry e (p+1))
    hELower hE hEAlpha hEDelta hEBack hENext hEBalance hUCover
  have hACases := incoming_a_complete (a p) (e p) (carry a (A-k))
    (carry a (A-(p+1))) (carry a (A-p)) (carry a (p+1)) base
    hA hAlpha hDelta hABack hANext hABalance
  refine ⟨hRows,hAlpha,hDelta,hBeta,hRange.1,hRange.2,hABalance,hEBalance,hECases,hACases,?_⟩
  intro hUNine
  have hENine := select_nine_e (e p) (u p) (carry e (E-p))
    (carry e (p+1)) hUNine hECases
  have hANine := select_nine_a (a p) (e p) (carry a (A-k))
    (carry a (A-(p+1))) (carry a (A-p)) (carry a (p+1)) base
    hBase hENine.1 hACases
  exact ⟨hENine.1,hENine.2.1,hENine.2.2,hANine.1,hANine.2⟩
`;
 const header="import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming\n\n"+
 "/-! Complete regular-base incoming alternatives. SAME current Q9 remains explicit; no first U9 or automatic descent is assumed. -/\n"+
 "namespace "+ns+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\n"+
 "open P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\n"+
 "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const declaration="theorem physical_bounded_base_incoming_rows\n"+args+" :\n"+goal+" := by\n";
 const source=header+Object.values(copies).join("\n")+defs+scalar+declaration+proof+"\nend "+ns+"\n\n#print axioms "+ns+".physical_bounded_base_incoming_rows\n";
 const fullGoal=goal.replace(pointGoal,"("+point+")").replace(eGoal,"("+eRows("(e p)","(u p)","(carry e (E-p))","(carry e (p+1))")+")").replace(aGoal,"("+aRows("(a p)","(e p)","alpha","delta","beta","low","base")+")");
 const call="a e u A E L k base ha he hu hEA hLE hag heg hae heu hRoom hBase hAPrevious hALow hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9";
 const audit="import "+ns+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nexample\n"+args+" :\n"+fullGoal+" := by\n  simpa only [MirroredInletFourRows, "+ns+".IncomingEFromEightCases, "+ns+".IncomingBaseCases] using\n    ("+ns+".physical_bounded_base_incoming_rows "+call+")\n\n#print axioms "+ns+".physical_bounded_base_incoming_rows\n";
 return {source,audit,declaration,proof,goal,fullGoal,call,module:ns,endpoint:"physical_bounded_base_incoming_rows",e_rows:[[9,10,1,1],[12,4,0,0],[12,13,1,1],[13,5,0,0],[13,14,1,1],[14,6,0,0],[14,15,1,1]],a_boundary_offsets:[-1,0,"1..8",9,10]};
}
