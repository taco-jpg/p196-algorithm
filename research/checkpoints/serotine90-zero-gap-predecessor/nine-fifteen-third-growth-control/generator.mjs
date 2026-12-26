"use strict";
function generateThirdGrowthControl(data, template) {
 const module="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenThirdGrowthControl";
 const endpoint="third_growth_residual_history_control";
 const natArray=a=>"#["+a.join(", ")+"]",list=a=>"["+a.join(", ")+"]";
 const names=["u","t","s","r","q","a","b","p"];
 const widths=data.allWidths,clocks=data.allClocks,numbers=data.numbers;
 const rows=data.numericRows,digits=numbers.map(n=>n.split("").reverse().map(Number));
 const N=14,E=13,j=17,v=24;
 const header="import P196.Foundations.LychrelDigitSums\n\n/-!\nSOURCE_ONLY_NATIVE_PENDING.\nA complete finite third-growth control for the guarded p3-nine residual110 branch.\nFourteen canonical numbers, thirteen full reverse-add edges, j=17, v=24.\nThe first palindrome from this arbitrary seed occurs at time14.\nNo occurrence in the orbit of196 is asserted; this is not a counterexample to P196.\n-/\nnamespace "+module+"\n\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 16000000\nset_option synthInstance.maxSize 8192\n\n";
 function arrayDef(name,values) {
  return "def "+name+" (t i : Nat) : Nat :=\n  match t with\n"+
   values.map((a,n)=>"  | "+n+" => ("+natArray(a)+" : Array Nat).getD i 0").join("\n")+
   "\n  | _ => 0\n\n";
 }
 const defs=arrayDef("controlRow",rows)+
  "def controlWidth (t : Nat) : Nat :=\n  ("+natArray(widths)+" : Array Nat).getD t 0\n\n"+
  "def controlClock (t : Nat) : Nat :=\n  ("+natArray(clocks)+" : Array Nat).getD t 0\n\n"+
  arrayDef("controlDigit",digits)+
  "def controlNumber (t : Nat) : Nat :=\n  match t with\n"+
  numbers.map((n,i)=>"  | "+i+" => "+n).join("\n")+"\n  | _ => 0\n\n";
 let checks=template.slice(template.indexOf("private theorem checked_digit_cells"),
   template.indexOf("private theorem checked_current_profile"))
   .replaceAll("Fin 12","Fin 14").replaceAll("Fin 11","Fin 13");
 checks+="private theorem checked_all_clocks :\n    ∀ t : Fin 14,\n      carry (controlRow t.val) (controlWidth t.val) = controlClock t.val := by\n  decide\n\n";
 checks+="private theorem checked_no_palindromes :\n    ∀ t : Fin 14, ¬ Palindrome (controlNumber t.val) := by\n  decide\n\n";
 checks+="private theorem checked_final_palindrome :\n    Palindrome (step (controlNumber 13)) := by\n  decide\n\n";
 const pProfile=["p 0 = 4","p 1 = 9","p 2 = 15","p 3 = 9",
  "carry p 1 = 0","carry p 2 = 0","carry p 3 = 1","carry p 4 = 1",
  "carry p 47 = 1","carry p 46 = 1","carry p 45 = 0","carry p 44 = 0"];
 const lets7=names.slice(0,7).map((n,i)=>"    let "+n+" := controlRow "+i).join("\n");
 const heads=names.slice(0,7).flatMap((n,r)=>rows[r].slice(0,4).map((x,i)=>n+" "+i+" = "+x));
 const ports=names.slice(0,7).flatMap((n,r)=>[
  "carry "+n+" 4 = "+data.numericCuts[r][4],
  "carry "+n+" "+(widths[r]-4)+" = "+data.numericCuts[r][widths[r]-4]]);
 function closed(name,lets,fields) {
  return "private theorem "+name+" :\n"+(lets?lets+"\n":"")+
   "    "+fields.join(" ∧\n    ")+" := by\n  decide\n\n";
 }
 checks+=closed("checked_current_profile","    let p := controlRow 7",pProfile);
 checks+=closed("checked_earlier_heads",lets7,heads);
 checks+=closed("checked_entry_ports",lets7,ports);
 checks+="private theorem checked_row_moduli :\n    ∀ t : Fin 14,\n      DecimalDigits.value (controlRow t.val) (controlWidth t.val) % 11 = 0 ∧\n      ¬ 3 ∣ DecimalDigits.value (controlRow t.val) (controlWidth t.val) := by\n  decide\n\n";
 const scalar=[
  "controlRow 8 0 = 9","controlRow 8 1 = 9","controlRow 8 2 = 10",
  ...[4,17,16,5,9,13,2].map((x,k)=>"controlRow 8 "+(17+k)+" = "+x),
  "controlRow 10 18 = 8","controlRow 10 19 = 9","controlRow 10 24 = 10",
  "controlRow 11 24 = 1","controlRow 12 24 = 3","controlRow 13 24 = 7"];
 checks+=closed("checked_target_scalars","",scalar);
 checks+="private theorem checked_target_collar :\n    (List.range 17).all\n      (fun i => decide (3 ≤ i → controlRow 8 i = 9)) = true := by\n  decide\n\n";
 checks+="private theorem checked_f8_collar :\n    (List.range 24).all\n      (fun i => decide (19 ≤ i → controlRow 10 i = 9)) = true := by\n  decide\n\n";
 checks+="private theorem checked_final_small :\n    (List.range 50).all (fun i => decide (controlRow 13 i ≤ 9)) = true := by\n  decide\n\n";
 const seq=[
  "(List.range 14).map controlWidth = "+list(widths),
  "(List.range 14).map controlClock = "+list(clocks),
  "(List.range 14).map controlNumber =\n      "+list(numbers)];
 checks+=closed("checked_sequences","",seq);
 const originalHelpers=template.slice(template.indexOf("private theorem digit_cells"),
  template.indexOf("/-- A complete growing-source"));
 const helpers=originalHelpers.replaceAll("< 12","< 14").replaceAll("< 11","< 13");
 const lets=names.map((n,i)=>"    let "+n+" := controlRow "+i).concat([
  "    let T := nextColumns p 48","    let g := nextColumns T 48",
  "    let e := nextColumns g 49","    let h := nextColumns e 50",
  "    let k := nextColumns h 50","    let m := nextColumns k 50"]);
 const fields=[];
 const add=(statement,proof,group)=>fields.push({statement,proof,group});
 add("(∀ t, t < 14 → Canonical (controlNumber t)\n      (controlDigit t) (controlWidth t))","canonical_rows","canonical");
 add("(∀ t, t < 14 → ∀ i, i < controlWidth t →\n      columnSum (controlDigit t) (controlWidth t) i = controlRow t i)","represented_rows","canonical");
 add("(∀ t, t < 14 → Admissible (controlWidth t) (controlRow t))","admissible_rows","canonical");
 add("(∀ t, t < 13 →\n      carry (controlRow t) (controlWidth t) = controlClock t ∧\n      nextWidth (controlRow t) (controlWidth t) = controlWidth (t+1) ∧\n      ∀ i, i < controlWidth (t+1) →\n        nextColumns (controlRow t) (controlWidth t) i = controlRow (t+1) i)","physical_edges","full_joins");
 add("(∀ t, t < 13 → step (controlNumber t) = controlNumber (t+1))","numeric_steps","numeric");
 add("(∀ t, t < 14 → orbit (controlNumber 0) t = controlNumber t)","numeric_reached","numeric");
 add("(∀ t, t < 14 → controlNumber t % 11 = 0 ∧ ¬ 3 ∣ controlNumber t)","hmods","moduli");
 add("(∀ t, t < 14 → DecimalDigits.value (controlRow t) (controlWidth t) % 11 = 0 ∧\n      ¬ 3 ∣ DecimalDigits.value (controlRow t) (controlWidth t))","hrowmods","moduli");
 add("(∀ t, t < 13 → DecimalDigits.value (controlRow t) (controlWidth t) =\n      controlNumber (t+1))","hvalues","numeric");
 add("(∀ t, t < 14 → ¬ Palindrome (controlNumber t))","hnotpal","first_palindrome");
 add("Palindrome (step (controlNumber 13))","checked_final_palindrome","first_palindrome");
 add("(∀ t, t < 14 → ¬ Palindrome (orbit (controlNumber 0) t))","hfirst","first_palindrome");
 add("Palindrome (orbit (controlNumber 0) 14)","hlast","first_palindrome");
 seq.forEach((s,i)=>add(s,["checked_sequences.1","checked_sequences.2.1","checked_sequences.2.2"][i],"literal_sequences"));
 add("controlNumber 0 = "+numbers[0],"by rfl","seed");
 const edgeNames=["hUT","hTS","hSR","hRQ","hQA","hAB","hBP","hPT"];
 for(let r=0;r<7;r++){
  add("carry "+names[r]+" "+widths[r]+" = "+clocks[r],edgeNames[r]+".1","earlier_edges");
  add("nextWidth "+names[r]+" "+widths[r]+" = "+widths[r+1],edgeNames[r]+".2.1","earlier_edges");
  add("(∀ i, i < "+widths[r+1]+" → nextColumns "+names[r]+" "+widths[r]+" i = "+names[r+1]+" i)",edgeNames[r]+".2.2","earlier_edges");
 }
 add("carry p 48 = 0","hPT.1","current_edge");
 add("nextWidth p 48 = 48","hPT.2.1","current_edge");
 pProfile.forEach((s,i)=>add(s,"hp"+i,"current_profile"));
 heads.forEach((s,i)=>add(s,"hh"+i,"earlier_heads"));
 ports.forEach((s,i)=>add(s,"hc"+i,"entry_ports"));
 for(const [n,w,c,next,h]of[["T",48,1,49,"hTG"],["g",49,1,50,"hGE"],["e",50,0,50,"hEH"],["h",50,0,50,"hHK"],["k",50,0,50,"hKM"]]){
  add("carry "+n+" "+w+" = "+c,h+".1","continuation");
  add("nextWidth "+n+" "+w+" = "+next,h+".2.1","continuation");
 }
 add("carry m 50 = 0","hmCarry","continuation");
 add("nextWidth m 50 = 50","hmWidth","continuation");
 for(let i=0;i<3;i++)add("T "+i+" = "+[9,9,10][i],"(hT "+i+" (by decide)).trans hs"+i,"target");
 add("(∀ i, 3 ≤ i → i < 17 → T i = 9)","hprefix","target");
 [4,17,16,5,9,13,2].forEach((x,i)=>add("T "+(17+i)+" = "+x,"(hT "+(17+i)+" (by decide)).trans hs"+(3+i),"target"));
 add("e 18 = 8","(he 18 (by decide)).trans hs10","f8");
 add("e 19 = 9","(he 19 (by decide)).trans hs11","f8");
 add("(∀ i, 19 ≤ i → i < 24 → e i = 9)","hcollar","f8");
 add("e 24 = 10","(he 24 (by decide)).trans hs12","f8");
 add("h 24 = 1","(hh 24 (by decide)).trans hs13","f8");
 add("k 24 = 3","(hk 24 (by decide)).trans hs14","f8");
 add("m 24 = 7","(hm 24 (by decide)).trans hs15","f8");
 add("(∀ i, i < 50 → m i ≤ 9)","hsmall","final_small");
 [["T",48,8,"hT"],["g",49,9,"hg"],["e",50,10,"he"],["h",50,11,"hh"],["k",50,12,"hk"],["m",50,13,"hm"]].forEach(([n,w,r,h])=>add("(∀ i, i < "+w+" → "+n+" i = controlRow "+r+" i)",h,"same_continuation_rows"));
 ["(14 : Nat) ≤ 17","(48 : Nat) = 2*24","(24 : Nat) = 17+7","(48 : Nat) = 2*17+14"].forEach(s=>add(s,"by decide","geometry"));
 const exactTail="(let X := nextWidth T 48\n     let E := nextColumns g X\n     let N := nextWidth g X\n     carry E N = 0 ∧\n       carry (nextColumns E N) N = 0 ∧\n       carry (nextColumns (nextColumns E N) N) N = 0 ∧\n       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧\n       E (17+1) = 8 ∧ E (17+2) = 9 ∧\n       (∀ i, 17+2 ≤ i → i < 24 → E i = 9) ∧ E 24 = 10)";
 add(exactTail,"hExactTail","dynamic_f8_header");
 const fullType="theorem "+endpoint+" :\n"+lets.join("\n")+"\n    "+fields.map(f=>f.statement).join(" ∧\n    ");
 let body=" := by\n  dsimp only\n"+lets.map(l=>l.replace(/^    /,"  ")).join("\n")+"\n";
 edgeNames.forEach((h,i)=>body+="  have "+h+" := physical_edges "+i+" (by decide)\n");
 body+="  have hT : ∀ i, i < 48 → T i = controlRow 8 i := hPT.2.2\n";
 for(const [n,source,target,w,nw,c,h,agree,after]of[
  ["T",8,9,48,49,1,"hTG","hT","hg"],["g",9,10,49,50,1,"hGE","hg","he"],
  ["e",10,11,50,50,0,"hEH","he","hh"],["h",11,12,50,50,0,"hHK","hh","hk"],["k",12,13,50,50,0,"hKM","hk","hm"]]){
  body+="  have "+h+" := transfer_edge "+n+" (controlRow "+source+") (controlRow "+target+") "+w+" "+nw+" "+c+" "+agree+"\n    (physical_edges "+source+" (by decide))\n";
  const nextName={T:"g",g:"e",e:"h",h:"k",k:"m"}[n];
  body+="  have "+after+" : ∀ i, i < "+nw+" → "+nextName+" i = controlRow "+target+" i := "+h+".2.2\n";
 }
 body+="  have hm0 : carry (controlRow 13) 50 = 0 := checked_all_clocks ⟨13, by decide⟩\n";
 body+="  have hmCarry : carry m 50 = 0 :=\n    (carry_congr_upto m (controlRow 13) 50 hm 50 (Nat.le_refl 50)).trans hm0\n";
 body+="  have hmWidth : nextWidth m 50 = 50 := by\n    simp only [nextWidth, hmCarry, if_true]\n";
 for(const [prefix,n,certificate]of[["hp",12,"checked_current_profile"],["hh",28,"checked_earlier_heads"],["hc",14,"checked_entry_ports"],["hs",16,"checked_target_scalars"]])
  body+="  obtain ⟨"+Array.from({length:n},(_,i)=>prefix+i).join(", ")+"⟩ :=\n    "+certificate+"\n";
 body+="  have hmods : ∀ t, t < 14 →\n      controlNumber t % 11 = 0 ∧ ¬ 3 ∣ controlNumber t := by\n    intro t ht\n    exact (checked_canonical_scalars ⟨t, ht⟩).2.2.2\n";
 body+="  have hrowmods : ∀ t, t < 14 →\n      DecimalDigits.value (controlRow t) (controlWidth t) % 11 = 0 ∧\n      ¬ 3 ∣ DecimalDigits.value (controlRow t) (controlWidth t) := by\n    intro t ht\n    exact checked_row_moduli ⟨t, ht⟩\n";
 body+="  have hvalues : ∀ t, t < 13 →\n      DecimalDigits.value (controlRow t) (controlWidth t) = controlNumber (t+1) := by\n    intro t ht\n    exact checked_values ⟨t, ht⟩\n";
 body+="  have hnotpal : ∀ t, t < 14 → ¬ Palindrome (controlNumber t) := by\n    intro t ht\n    exact checked_no_palindromes ⟨t, ht⟩\n";
 body+="  have hfirst : ∀ t, t < 14 → ¬ Palindrome (orbit (controlNumber 0) t) := by\n    intro t ht\n    rw [numeric_reached t ht]\n    exact hnotpal t ht\n";
 body+="  have hlast : Palindrome (orbit (controlNumber 0) 14) := by\n    change Palindrome (step (orbit (controlNumber 0) 13))\n    rw [numeric_reached 13 (by decide)]\n    exact checked_final_palindrome\n";
 body+="  have hprefix : ∀ i, 3 ≤ i → i < 17 → T i = 9 := by\n    intro i hlo hi\n    have hs : 3 ≤ i → controlRow 8 i = 9 :=\n      of_decide_eq_true\n        ((List.all_eq_true.mp checked_target_collar) i (List.mem_range.mpr hi))\n    exact (hT i (by omega)).trans (hs hlo)\n";
 body+="  have hcollar : ∀ i, 19 ≤ i → i < 24 → e i = 9 := by\n    intro i hlo hi\n    have hs : 19 ≤ i → controlRow 10 i = 9 :=\n      of_decide_eq_true\n        ((List.all_eq_true.mp checked_f8_collar) i (List.mem_range.mpr hi))\n    exact (he i (by omega)).trans (hs hlo)\n";
 body+="  have hsmall : ∀ i, i < 50 → m i ≤ 9 := by\n    intro i hi\n    have hs : controlRow 13 i ≤ 9 :=\n      of_decide_eq_true\n        ((List.all_eq_true.mp checked_final_small) i (List.mem_range.mpr hi))\n    rw [hm i hi]\n    exact hs\n";
 body+="  have hExactTail :\n    "+exactTail+" := by\n    dsimp only\n    simp only [hTG.2.1, hGE.2.1]\n    exact ⟨hEH.1, hHK.1, hKM.1, hsmall,\n      (he 18 (by decide)).trans hs10, (he 19 (by decide)).trans hs11,\n      hcollar, (he 24 (by decide)).trans hs12⟩\n";
 body+="  exact ⟨"+fields.map(f=>f.proof).join(",\n    ")+"⟩\n";
 const publicSection="/-- The complete guarded third-growth finite control, including its local first-palindrome time. -/\n"+fullType+body+
  "\n#print axioms "+endpoint+"\n\nend "+module+"\n";
 return {module,endpoint,source:header+defs+checks+helpers+publicSection,header,defs,checks,helpers,originalHelpers,publicSection,fullType,fields,counts:{canonicalNumbers:N,numericEdges:E,publicFields:fields.length,explicitArguments:0,privateFiniteCertificates:(checks.match(/private theorem/g)||[]).length}};
}
