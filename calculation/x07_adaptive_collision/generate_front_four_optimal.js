function generateFourOptimal(cycle){
const div=x=>Math.floor(x/10),tuple=v=>"("+v.join(",")+")";
const rows=cycle.map(e=>e.source),controls=cycle.map(e=>[e.outer_input,e.fifth_input]);
const growths=[],erosions=[];
for(let i=0;i<cycle.length;i++){
 const e=cycle[i],[a,p,f,t,v]=e.source,[aa,pp,ff,tt,vv]=e.target,d=e.outer_input,u=e.fifth_input,g=div(a+d),h=div(v+u),c=div(t+h),b=div(p+div(f+c));
 if(JSON.stringify(e.target)!==JSON.stringify(rows[(i+1)%rows.length]))throw Error("cycle closure");
 growths.push(g);erosions.push(2*(1-g)*b+g);
}
if(cycle.length!==11||growths.reduce((s,v)=>s+v,0)!==3||erosions.reduce((s,v)=>s+v,0)!==7)throw Error("totals");
const L=[
"import P196.X07AdaptiveZeros.FrontFourCycle","",
"/-! A different eleven-edge cycle survives the fourth retained coefficient.",
"The named22-edge obstruction therefore does not improve the optimal3/7",
"coefficient of the full four-cell relaxation. No ordinary-orbit realization",
"or phase16 reachability is asserted by this finite cycle certificate. -/",
"namespace X07AdaptiveZeros.FrontFourOptimal","open FrontFourCycle","",
"def states : List (Nat×Nat×Nat×Nat×Nat) := ["+rows.map(tuple).join(",")+"]",
"def controls : List (Nat×Nat) := ["+controls.map(tuple).join(",")+"]",
"def erosions : List Nat := ["+erosions.join(",")+"]",
"def growths : List Nat := ["+growths.join(",")+"]",
"def stateAt (i : Nat) := states.getD (i%11) (1,0,0,0,0)",
"def controlAt (i : Nat) := controls.getD (i%11) (0,0)",
"def erosionAt (i : Nat) := erosions.getD (i%11) 0",
"def growthAt (i : Nat) := growths.getD (i%11) 0","",
"theorem critical_four_domains : ∀ i : Fin 11,",
"    let s := stateAt i.val",
"    let u := controlAt i.val",
"    0<s.1 ∧ s.1≤18 ∧ s.2.1≤18 ∧ s.2.2.1≤18 ∧ s.2.2.2.1≤18 ∧",
"      s.2.2.2.2≤18 ∧ u.1≤1 ∧ u.2≤1 := by decide","",
"theorem critical_four_edges : ∀ i : Fin 11,",
"    let s := stateAt i.val",
"    let u := controlAt i.val",
"    let t := stateAt (i.val+1)",
"    let g := frontPairOuterCarry s.1 u.1",
"    g=growthAt i.val ∧ frontPairOuterNext s.1 u.1=t.1 ∧",
"      frontFourStep g s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 u.2=",
"        (t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2) ∧",
"      frontPairErosion g s.2.1 s.2.2.1",
"        ((s.2.2.2.1+(s.2.2.2.2+u.2)/10)/10)=erosionAt i.val := by decide","",
"theorem critical_four_totals :",
"    states.length=11 ∧ controls.length=11 ∧ erosions.sum=7 ∧ growths.sum=3 := by decide","",
"theorem four_potential_rate_lower_bound (weight allowance : Int)",
"    (H : Nat→Nat→Nat→Nat→Nat→Int)",
"    (hb : ∀ a p f t v d u : Nat, 0<a → a≤18 → p≤18 → f≤18 → t≤18 → v≤18 → d≤1 → u≤1 →",
"      let g := frontPairOuterCarry a d",
"      let z := frontFourStep g p f t v u",
"      weight*(frontPairErosion g p f ((t+(v+u)/10)/10) : Int)+",
"        H (frontPairOuterNext a d) z.1 z.2.1 z.2.2.1 z.2.2.2≤",
"          H a p f t v+allowance*(g : Int)) :",
"    7*weight≤3*allowance := by"
];
for(let i=0;i<11;i++){
L.push("  have h"+i+" := hb "+rows[i].join(" ")+" "+controls[i].join(" ")+" "+"(by decide) ".repeat(8).trimEnd());
L.push("  change weight*"+erosions[i]+"+H "+cycle[i].target.join(" ")+"≤H "+rows[i].join(" ")+"+allowance*"+growths[i]+" at h"+i);
}
L.push("  simp only [Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero] at "+rows.map((_,i)=>"h"+i).join(" "),"  omega","","#print axioms critical_four_domains","#print axioms critical_four_edges","#print axioms critical_four_totals","#print axioms four_potential_rate_lower_bound","end X07AdaptiveZeros.FrontFourOptimal","");
return L.join("\n");
}

if (typeof module !== "undefined") module.exports={generateFourOptimal};
if (typeof require !== "undefined" && require.main===module) {
  const fs=require("fs"),path=require("path");
  const input=JSON.parse(fs.readFileSync(path.join(__dirname,"front_four_tight_scc.json"),"utf8"));
  process.stdout.write(generateFourOptimal(input.reports[0].cycle));
}
