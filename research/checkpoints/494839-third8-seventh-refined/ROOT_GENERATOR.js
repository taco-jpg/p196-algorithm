function generateSeventhRefinement(base,d){
const ns="W20ScalarT240.Terminal5TenEightSeventhRefined",list=a=>"["+a.join(",")+"]";
let s=base.slice(0,base.indexOf("def seam9")).replace("W20ScalarT240.Terminal5TenEightThreeBranches",ns);
s=s.replace(/^def Branch[^\n]*\n/m,"").replace(/^def branchW[^\n]*\n/m,"def branchW (k : Fin 4) : Nat := if k.val<2 then 6 else 7\n").replace(/^def branchX[^\n]*\n/m,"def branchX (k : Fin 4) : Nat := if k.val=1 then 6 else if k.val=3 then 5 else 1\n");
function cover(name,rows){return "def "+name+" (k : Fin 4) : List Nat :=\n"+rows.map((a,k)=>"  "+(k<3?"if k.val="+k+" then ":"")+list(a)+(k<3?" else":"")).join("\n")+"\n\n";}
s=s.replace("def row5",cover("previousAllowed",d.previous_allowed)+cover("allowed",d.allowed)+"def row5");
s=s.replace("(row11 q a b).take 3 = [1,7,6] ∧","(row11 q a b).take 3 = [1,7,6] ∧\n  (row11 q a b).getD 3 0≤7 ∧");
s=s.replace("(row19 q a b).take 1 = [6] ∧","((row19 q a b).take 3 = [6,7,9] ∨ (row19 q a b).take 3 = [6,7,14]) ∧").replace("(row20 q a b c).take 1 = [12] ∧","(row20 q a b c).take 3 = [12,15,9] ∧");
s+="def seam9 : List (Nat × List Nat) := [\n"+d.stages[0].outputs.map(r=>"  ("+r.w+", "+list(r.q)+")").join(",\n")+"\n]\n\n";
for(const [name,i]of[["seam13",1],["seam17",2]])s+="def "+name+" : List (List Nat) := [\n"+d.stages[i].outputs.map(r=>"  "+list(r.q)).join(",\n")+"\n]\n\n";
s+=base.slice(base.indexOf("def allFourBits"),base.indexOf("theorem phase5_certificate"));
s+=`theorem phase5_certificate :
    ∀ (k : Fin 4) (y z : Fin 19) (a b c d : Fin 2),
      y.val∈previousAllowed k →
      y.val∉allowed k →
      Gate5 (branchW k) (branchX k) y.val z.val a.val b.val c.val d.val →
      (branchW k,row9 (branchW k) (branchX k) y.val z.val a.val b.val c.val d.val)∈seam9 := by
  decide +kernel

`;
s+=base.slice(base.indexOf("theorem phase9_certificate"),base.indexOf("theorem indexed_impossible"));
function gates(k){
const w="(branchW "+k+")",x="(branchX "+k+")",q9="(row9 "+w+" "+x+" y.val z.val A.val B.val C.val D.val)",q13="(row13 "+q9+" E.val F.val G.val H.val)",q17="(row17 "+q13+" I.val J.val K.val L.val)";
return "    (g5 : Gate5 "+w+" "+x+" y.val z.val A.val B.val C.val D.val)\n    (g9 : Gate9 "+w+" "+q9+" E.val F.val G.val H.val)\n    (g13 : Gate13 "+q13+" I.val J.val K.val L.val)\n    (g17 : Gate17 "+q17+" M.val N.val O.val P.val)";
}
s+="theorem indexed_refined_values (k : Fin 4) (y z : Fin 19)\n    (A B C D E F G H I J K L M N O P : Fin 2)\n    (previous : y.val∈previousAllowed k)\n"+gates("k")+" :\n    y.val∈allowed k := by\n";
s+=`  by_cases selected : y.val∈allowed k
  · exact selected
  · have mem9 := phase5_certificate k y z A B C D previous selected g5
    have mem13 := phase9_from_seam (branchW k) _ mem9 E F G H g9
    have mem17 := phase13_from_seam _ mem13 I J K L g13
    exact False.elim (phase17_from_seam _ mem17 M N O P g17)

`;
const names=["six_one_refined_values","six_six_refined_values","seven_one_refined_values","seven_five_refined_values"];
for(let k=0;k<4;k++)s+="theorem "+names[k]+" (y z : Fin 19)\n    (A B C D E F G H I J K L M N O P : Fin 2)\n    (previous : y.val∈"+list(d.previous_allowed[k])+")\n"+gates(""+k)+" :\n    y.val∈"+list(d.allowed[k])+" := by\n  exact indexed_refined_values "+k+" y z A B C D E F G H I J K L M N O P previous g5 g9 g13 g17\n\n";
const audits=["phase5_certificate","phase9_certificate","phase13_certificate","phase17_certificate","phase9_from_seam","phase13_from_seam","phase17_from_seam","indexed_refined_values",...names];
s+=audits.map(n=>"#print axioms "+n).join("\n")+"\nend "+ns+"\n";return s;
}
