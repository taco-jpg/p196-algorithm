"use strict";
function makeNongrowingPrefixSource() {
 const module="P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth";
 const cases=[
  {name:"cell_ten_zero_zero",out:10,lo:0,hi:0,solutions:[[5,0,0]]},
  {name:"cell_five_zero_zero",out:5,lo:0,hi:0,solutions:[[2,0,1]]},
  {name:"cell_zero_zero_one",out:0,lo:0,hi:1,solutions:[[10,1,0]]},
  {name:"cell_nine_one_zero",out:9,lo:1,hi:0,solutions:[[4,0,0],[9,1,0]]},
  {name:"cell_zero_zero_zero",out:0,lo:0,hi:0,solutions:[[0,0,0]]},
  {name:"cell_zero_one_zero",out:0,lo:1,hi:0,solutions:[]},
  {name:"cell_two_zero_one",out:2,lo:0,hi:1,solutions:[[11,1,0]]},
  {name:"cell_ten_one_zero",out:10,lo:1,hi:0,solutions:[[4,0,1]]},
  {name:"cell_four_zero_one",out:4,lo:0,hi:1,solutions:[[12,1,0]]}
 ];
 const head=`import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
Two exact nongrowing inverse-prefix lemmas for the retained pumped u word.
The first preserves the actual source coefficients and carry identities.
The second rejects another nongrowing incoming row. Growing cases are separate.
No census, chosen canonical split, or actual196 occurrence is assumed.
-/
namespace ${module}

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

`;
 const scalar=c=>{
  const conj=s=>`x = ${s[0]} ∧ nextLow = ${s[1]} ∧ nextHigh = ${s[2]}`;
  const result=c.solutions.length===0?"False":c.solutions.length===1?conj(c.solutions[0]):c.solutions.map(s=>"("+conj(s)+")").join(" ∨ ");
  let s=`private theorem ${c.name}
    (x nextLow nextHigh : Nat)
    (hx : x ≤ 18) (hLowBit : nextLow ≤ 1) (hHighBit : nextHigh ≤ 1)
    (hLow : nextLow = (x+${c.lo})/10)
    (hHigh : ${c.hi} = (x+nextHigh)/10)
    (hEmit : ${c.out} = (x+${c.lo})%10+(x+nextHigh)%10) :
    ${result} := by
  have hLowCases : nextLow = 0 ∨ nextLow = 1 := by omega
  have hHighCases : nextHigh = 0 ∨ nextHigh = 1 := by omega
  rcases hLowCases with hLow0 | hLow1
`;
  for(let l=0;l<2;l++){
   s+="  · rcases hHighCases with hHigh0 | hHigh1\n";
   for(let h=0;h<2;h++){
    const idx=c.solutions.findIndex(v=>v[1]===l&&v[2]===h);
    if(idx<0)s+="    · omega\n";
    else {
     const tuple=`⟨by omega, hLow${l}, hHigh${h}⟩`;
     s+="    · exact "+(c.solutions.length===1?tuple:(idx===0?"Or.inl ":"Or.inr ")+tuple)+"\n";
    }
   }
  }
  return s+"\n";
 };
 const physical=String.raw`private theorem physical_cell
    (q : Nat → Nat) (L i lo high out : Nat)
    (hq : Admissible L q) (hi : i < L) (hNG : carry q L = 0)
    (hlo : carry q i = lo) (hhigh : carry q (L-i) = high)
    (hout : nextColumns q L i = out) :
    carry q (i+1) = (q i+lo)/10 ∧
    high = (q i+carry q (L-(i+1)))/10 ∧
    out = (q i+lo)%10+(q i+carry q (L-(i+1)))%10 := by
  have hindex : L-1-i = L-(i+1) := by omega
  have hc := folded_carry_transition q L i hi hq.2.2.2.1
  have he := folded_emission_no_overflow q L i hi hq.2.2.2.1 hNG
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hlo] using hc.1
  · simpa only [hhigh, hindex] using hc.2
  · exact hout.symm.trans (by simpa only [hlo, hindex] using he)

`;
 const ep1="nongrowing_ten_five_zero_nine_zero_forces_five_two_ten_four_zero";
 const ep2="nongrowing_five_two_ten_four_zero_impossible";
 function header(ep,outputs,result) {return `theorem ${ep}
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L) (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = ${outputs[0]})
    (h1 : nextColumns q L 1 = ${outputs[1]})
    (h2 : nextColumns q L 2 = ${outputs[2]})
    (h3 : nextColumns q L 3 = ${outputs[3]})
    (h4 : nextColumns q L 4 = ${outputs[4]}) :
    ${result}`;}
 const type1=header(ep1,[10,5,0,9,0],"q 0 = 5 ∧ q 1 = 2 ∧ q 2 = 10 ∧ q 3 = 4 ∧ q 4 = 0");
 const type2=header(ep2,[5,2,10,4,0],"False");
 function cell(i,lo,high,out,indent="  "){
  return `${indent}have c${i} := physical_cell q L ${i} ${lo} ${high} ${out}
${indent}  hq (by omega) hNG ${i===0?"(by rfl) (by simpa only [Nat.sub_zero] using hNG)":"l"+i+" r"+i} h${i}\n`;
 }
 function args(i,indent="    "){
  return `(q ${i}) (carry q ${i+1}) (carry q (L-${i+1}))
${indent}(hq.2.2.1 ${i} (by omega)) (hb ${i+1} (by omega))
${indent}(hb (L-${i+1}) (by omega)) c${i}.1 c${i}.2.1 c${i}.2.2`;
 }
 const setup=" := by\n  have hb := carry_bounded q L hq.2.2.1\n";
 let p1=setup+
 cell(0,0,0,10)+"  obtain ⟨x0, l1, r1⟩ := cell_ten_zero_zero "+args(0)+"\n"+
 cell(1,0,0,5)+"  obtain ⟨x1, l2, r2⟩ := cell_five_zero_zero "+args(1)+"\n"+
 cell(2,0,1,0)+"  obtain ⟨x2, l3, r3⟩ := cell_zero_zero_one "+args(2)+"\n"+
 cell(3,1,0,9)+"  have hs3 := cell_nine_one_zero "+args(3)+"\n"+
 "  rcases hs3 with ⟨x3, l4, r4⟩ | ⟨x3, l4, r4⟩\n"+
 "  ·\n"+cell(4,0,0,0,"    ")+"    obtain ⟨x4, l5, r5⟩ := cell_zero_zero_zero "+args(4,"      ")+"\n"+
 "    exact ⟨x0, x1, x2, x3, x4⟩\n"+
 "  ·\n"+cell(4,1,0,0,"    ")+"    exact False.elim (cell_zero_one_zero "+args(4,"      ")+")\n";
 let p2=setup+
 cell(0,0,0,5)+"  obtain ⟨x0, l1, r1⟩ := cell_five_zero_zero "+args(0)+"\n"+
 cell(1,0,1,2)+"  obtain ⟨x1, l2, r2⟩ := cell_two_zero_one "+args(1)+"\n"+
 cell(2,1,0,10)+"  obtain ⟨x2, l3, r3⟩ := cell_ten_one_zero "+args(2)+"\n"+
 cell(3,0,1,4)+"  obtain ⟨x3, l4, r4⟩ := cell_four_zero_one "+args(3)+"\n"+
 cell(4,1,0,0)+"  exact cell_zero_one_zero "+args(4)+"\n";
 const source=head+cases.map(scalar).join("")+physical+
 "/-- A full physical nongrowing incoming row to prefix10,5,0,9,0 has this exact five-coefficient prefix. -/\n"+type1+p1+"\n"+
 "/-- Prefix5,2,10,4,0 has no admissible nongrowing incoming row. -/\n"+type2+p2+"\n"+
 "#print axioms "+ep1+"\n#print axioms "+ep2+"\n\nend "+module+"\n";
 const audit="import "+module+"\n\nopen DecimalDigits FoldedDecimal\nopen ZeroGapTenFiveZeroTwoIncomingNongrowth\n\nset_option autoImplicit false\n\n"+
 type1.replace("theorem "+ep1,"example")+" := by\n  exact "+ep1+" q L hq hL hNG h0 h1 h2 h3 h4\n\n"+
 type2.replace("theorem "+ep2,"example")+" := by\n  exact "+ep2+" q L hq hL hNG h0 h1 h2 h3 h4\n\n"+
 "#print axioms "+ep1+"\n#print axioms "+ep2+"\n";
 return {module,endpoints:[ep1,ep2],source,audit,types:[type1,type2],cases,head,physical,proofs:[p1,p2],scalarSources:cases.map(scalar)};
}
