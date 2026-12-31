function eighthPrefix(base,d){
 const ns="W20ScalarT240.Terminal5TenEightEighthExcluded",ls=a=>"["+a.join(",")+"]";
 let s=base.slice(0,base.indexOf("def branchW")).replace("W20ScalarT240.Terminal5TenEightSeventhRefined",ns);
 s+=`def branchW (k : Fin 9) : Nat := if k.val=8 then 7 else 6
def branchX (k : Fin 9) : Nat := if k.val<4 then 1 else if k.val<8 then 6 else 5
def branchY (k : Fin 9) : Nat := [10,12,15,17,0,2,5,7,14].getD k.val 0

`;
 s+=base.slice(base.indexOf("def row5"),base.indexOf("def seam9")).replaceAll("w x y z","w x y z r").replace("[7,10,8,w,x,y,z]","[7,10,8,w,x,y,z,r]");
 const rows=`def row22 (q : List Nat) (a : Nat) : List Nat :=
  step 21 q a

def row23 (q : List Nat) (a b : Nat) : List Nat :=
  step 22 (row22 q a) b

def row24 (q : List Nat) (a b c : Nat) : List Nat :=
  step 23 (row23 q a b) c

def row25 (q : List Nat) (a b c d : Nat) : List Nat :=
  step 24 (row24 q a b c) d

`;
 s=s.replace("def Gate5",rows+"def Gate5");
 s+=`def Gate21 (q : List Nat) (a b c d : Nat) : Prop :=
  (row22 q a).take 2 = [18,11] ∧
  (row23 q a b).take 2 = [16,11] ∧
  (row24 q a b c).take 2 = [14,3] ∧
  ((row25 q a b c d).take 3 = [8,12,10] ∨ (row25 q a b c d).take 3 = [8,12,14])

private instance (q : List Nat) (a b c d : Nat) : Decidable (Gate21 q a b c d) := by
  unfold Gate21
  infer_instance

`;
 s+="def seam9 : List (Nat × List Nat) := [\n"+d.stages[0].outputs.map(o=>"  ("+o.w+", "+ls(o.q)+")").join(",\n")+"\n]\n\n";
 for(const [name,i]of[["seam13",1],["seam17",2],["seam21",3]])s+="def "+name+" : List (List Nat) := [\n"+d.stages[i].outputs.map(o=>"  "+ls(o.q)).join(",\n")+"\n]\n\n";
 return s;
}
function eighthCertificates(base){
 let s=base.slice(base.indexOf("def allFourBits"),base.indexOf("theorem phase5_certificate"));
 s+=`theorem phase5_certificate :
    ∀ (k : Fin 9) (z r : Fin 19) (a b c d : Fin 2),
      Gate5 (branchW k) (branchX k) (branchY k) z.val r.val a.val b.val c.val d.val →
      (branchW k,row9 (branchW k) (branchX k) (branchY k) z.val r.val a.val b.val c.val d.val)∈seam9 := by
  decide +kernel

`;
 s+=base.slice(base.indexOf("theorem phase9_certificate"),base.indexOf("theorem phase17_certificate"));
 s+=`theorem phase17_certificate :
    (seam17.all fun q => allFourBits fun a b c d =>
      decide (Gate17 q a b c d → row21 q a b c d ∈ seam21))=true := by
  decide +kernel

theorem phase21_certificate :
    (seam21.all fun q => allFourBits fun a b c d =>
      decide (¬Gate21 q a b c d))=true := by
  decide +kernel

`;
 s+=base.slice(base.indexOf("private theorem all_four_bits_elim"),base.indexOf("theorem phase17_from_seam"));
 s+=`theorem phase17_from_seam (q : List Nat)
    (mem17 : q∈seam17) (a b c d : Fin 2)
    (gate : Gate17 q a.val b.val c.val d.val) :
    row21 q a.val b.val c.val d.val∈seam21 := by
  have all := List.all_eq_true.mp phase17_certificate q mem17
  have cell := all_four_bits_elim _ all a b c d
  have implication : Gate17 q a.val b.val c.val d.val →
      row21 q a.val b.val c.val d.val∈seam21 := of_decide_eq_true cell
  exact implication gate

theorem phase21_from_seam (q : List Nat)
    (mem21 : q∈seam21) (a b c d : Fin 2) :
    ¬Gate21 q a.val b.val c.val d.val := by
  have all := List.all_eq_true.mp phase21_certificate q mem21
  have cell := all_four_bits_elim _ all a b c d
  exact of_decide_eq_true cell

`;return s;
}
function eighthEndpoints(){
 const bits="A B C D E F G H I J K L M N O P Q R S T",ls=a=>"["+a.join(",")+"]";
 function gates(w,x,y){
  const q9=`(row9 ${w} ${x} ${y} z.val r.val A.val B.val C.val D.val)`,q13=`(row13 ${q9} E.val F.val G.val H.val)`,q17=`(row17 ${q13} I.val J.val K.val L.val)`,q21=`(row21 ${q17} M.val N.val O.val P.val)`;
  return `    (g5 : Gate5 ${w} ${x} ${y} z.val r.val A.val B.val C.val D.val)
    (g9 : Gate9 ${w} ${q9} E.val F.val G.val H.val)
    (g13 : Gate13 ${q13} I.val J.val K.val L.val)
    (g17 : Gate17 ${q17} M.val N.val O.val P.val)
    (g21 : Gate21 ${q21} Q.val R.val S.val T.val)`;
 }
 let s=`theorem indexed_impossible (k : Fin 9) (z r : Fin 19)
    (${bits} : Fin 2)
${gates("(branchW k)","(branchX k)","(branchY k)")} : False := by
  have mem9 := phase5_certificate k z r A B C D g5
  have mem13 := phase9_from_seam (branchW k) _ mem9 E F G H g9
  have mem17 := phase13_from_seam _ mem13 I J K L g13
  have mem21 := phase17_from_seam _ mem17 M N O P g17
  exact phase21_from_seam _ mem21 Q R S T g21

def pairW (k : Fin 4) : Nat := if k.val<2 then 6 else 7
def pairX (k : Fin 4) : Nat := if k.val=1 then 6 else if k.val=3 then 5 else 1

`;
 const prev=[[4,9,10,12,13,14,15,17,18],[0,2,3,4,5,7,8],[0,2,3,5,7,8],[10,12,13,14,15,17,18]];
 const allowed=[[4,9,13,14,18],[3,4,8],[0,2,3,5,7,8],[10,12,13,15,17,18]];
 for(const [name,arr]of[["previousAllowed",prev],["allowed",allowed]])s+="def "+name+" (k : Fin 4) : List Nat :=\n"+arr.map((a,k)=>"  "+(k<3?"if k.val="+k+" then ":"")+ls(a)+(k<3?" else":"")).join("\n")+"\n\n";
 s+=`theorem excluded_index :
    ∀ (k : Fin 4) (y : Fin 19), y.val∈previousAllowed k → y.val∉allowed k →
      ∃ j : Fin 9, branchW j=pairW k ∧ branchX j=pairX k ∧ branchY j=y.val := by
  decide +kernel

theorem indexed_refined_values (k : Fin 4) (y z r : Fin 19)
    (${bits} : Fin 2)
    (previous : y.val∈previousAllowed k)
${gates("(pairW k)","(pairX k)","y.val")} :
    y.val∈allowed k := by
  by_cases selected : y.val∈allowed k
  · exact selected
  · obtain ⟨j,hw,hx,hy⟩ := excluded_index k y previous selected
    exact False.elim (indexed_impossible j z r ${bits}
      (by simpa only [hw,hx,hy] using g5)
      (by simpa only [hw,hx,hy] using g9)
      (by simpa only [hw,hx,hy] using g13)
      (by simpa only [hw,hx,hy] using g17)
      (by simpa only [hw,hx,hy] using g21))

`;
 const names=["six_one_refined_values","six_six_refined_values","seven_one_refined_values","seven_five_refined_values"];
 for(let k=0;k<4;k++)s+=`theorem ${names[k]} (y z r : Fin 19)
    (${bits} : Fin 2)
    (previous : y.val∈${ls(prev[k])})
${gates("(pairW "+k+")","(pairX "+k+")","y.val")} :
    y.val∈${ls(allowed[k])} := by
  exact indexed_refined_values ${k} y z r ${bits} previous g5 g9 g13 g17 g21

`;
 const audits=["phase5_certificate","phase9_certificate","phase13_certificate","phase17_certificate","phase21_certificate","phase9_from_seam","phase13_from_seam","phase17_from_seam","phase21_from_seam","indexed_impossible","excluded_index","indexed_refined_values",...names];
 return s+audits.map(n=>"#print axioms "+n).join("\n")+"\nend W20ScalarT240.Terminal5TenEightEighthExcluded\n";
}

function generateEighthExcluded(base,d){return eighthPrefix(base,d)+eighthCertificates(base)+eighthEndpoints();}
