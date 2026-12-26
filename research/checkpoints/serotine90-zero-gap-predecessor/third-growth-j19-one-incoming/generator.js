"use strict";
function buildIncomingControl(parent, history) {
 const module="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenThirdGrowthNineteenIncomingControl";
 const parentModule="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenThirdGrowthNineteenControl";
 const endpoint="third_growth_nineteen_one_incoming_control";
 const digits=s=>s.split("").reverse().map(Number);
 const arr=a=>"#["+a.join(", ")+"]";
 const ancestor=history.ancestor,reached=history.reached;
 const defs=
"def ancestor : Nat := "+ancestor+"\n\n"+
"def ancestorDigit (i : Nat) : Nat :=\n  ("+arr(digits(ancestor))+" : Array Nat).getD i 0\n\n"+
"def ancestorColumn (i : Nat) : Nat :=\n  ("+arr(history.nongrowthIncoming.row)+" : Array Nat).getD i 0\n\n"+
"def reachedNumber : Nat → Nat\n  | 0 => "+reached+"\n  | t+1 => controlNumber (t+1)\n\n"+
"def reachedDigits (t i : Nat) : Nat :=\n  match t with\n  | 0 => ("+arr(digits(reached))+" : Array Nat).getD i 0\n  | t+1 => controlDigit (t+1) i\n\n";
 const header="import "+parentModule+"\n\n/-!\nSOURCE_ONLY_NATIVE_PENDING.\nOne actual nongrowing incoming edge to a new canonical realization of the\nsame complete j19 paired row. All downstream paired rows and numbers from\nold local time1 are unchanged. Both new numbers satisfy the original residue\nconditions. The new ancestor's first palindrome is exactly at local time15.\nThe imported closed control is reused once; no occurrence in orbit196 is claimed.\n-/\nnamespace "+module+"\n\nopen DecimalDigits FoldedDecimal Lychrel196\nopen ZeroGapNineFifteenThirdGrowthNineteenControl\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 16000000\nset_option synthInstance.maxSize 8192\n\n";
 const checks=String.raw`private theorem checked_incoming_digits :
    (List.range 50).all (fun i => decide
      (ancestorDigit i ≤ 9 ∧
       columnSum ancestorDigit 50 i = ancestorColumn i ∧
       reachedDigits 0 i ≤ 9 ∧
       columnSum (reachedDigits 0) 50 i = controlRow 0 i)) = true := by
  decide

private theorem checked_incoming_scalars :
    0 < ancestorDigit 49 ∧
    DecimalDigits.value ancestorDigit 50 = ancestor ∧
    0 < reachedDigits 0 49 ∧
    DecimalDigits.value (reachedDigits 0) 50 = reachedNumber 0 ∧
    DecimalDigits.value ancestorColumn 50 = reachedNumber 0 ∧
    ancestor % 11 = 0 ∧ ¬ 3 ∣ ancestor ∧ ¬ Palindrome ancestor ∧
    reachedNumber 0 % 11 = 0 ∧ ¬ 3 ∣ reachedNumber 0 ∧
    ¬ Palindrome (reachedNumber 0) := by
  decide

private theorem checked_incoming_edge :
    carry ancestorColumn 50 = 0 ∧
    nextWidth ancestorColumn 50 = 50 ∧
    (List.range 50).all
      (fun i => decide (nextColumns ancestorColumn 50 i = controlRow 0 i)) = true := by
  decide

private theorem incoming_digit_cell (i : Nat) (hi : i < 50) :
    ancestorDigit i ≤ 9 ∧
    columnSum ancestorDigit 50 i = ancestorColumn i ∧
    reachedDigits 0 i ≤ 9 ∧
    columnSum (reachedDigits 0) 50 i = controlRow 0 i := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked_incoming_digits) i (List.mem_range.mpr hi))

`;
 const fields=parent.fields.map((f,i)=>({
  index:i+1,
  statement:f.statement.replace(/\bcontrolNumber\b/g,"reachedNumber")
    .replace(/\bcontrolDigit\b/g,"reachedDigits")
    .replaceAll("50000000000070000900000000125499945099327765909055",reached),
  parentIndex:i+1,
  group:f.group,
  proof:"h"+String(i+1).padStart(3,"0")
 }));
 const replacement={1:"hCan",2:"hRep",5:"hSteps",6:"hReached",7:"hMods",9:"hValues",10:"hNotPal",12:"hFirst",13:"hLast",16:"by decide",17:"by rfl"};
 for(const f of fields)if(replacement[f.index])f.proof=replacement[f.index];
 const extra=[
  ["Canonical ancestor ancestorDigit 50","haCan","incoming_canonical"],
  ["(∀ i, i < 50 → columnSum ancestorDigit 50 i = ancestorColumn i)","haRep","incoming_canonical"],
  ["Admissible 50 ancestorColumn","haAdmissible","incoming_admissible"],
  ["carry ancestorColumn 50 = 0","checked_incoming_edge.1","incoming_clock"],
  ["nextWidth ancestorColumn 50 = 50","checked_incoming_edge.2.1","incoming_width"],
  ["(∀ i, i < 50 → nextColumns ancestorColumn 50 i = controlRow 0 i)","haJoin","incoming_full_join"],
  ["step ancestor = reachedNumber 0","haStep","incoming_numeric"],
  ["ancestor % 11 = 0","haEleven","incoming_moduli"],
  ["¬ 3 ∣ ancestor","haNonThree","incoming_moduli"],
  ["¬ Palindrome ancestor","haNonPalindrome","incoming_first_palindrome"],
  ["(∀ t, t < 14 → orbit ancestor (t+1) = reachedNumber t)","hAncestorReached","incoming_numeric"],
  ["(∀ t, t < 15 → ¬ Palindrome (orbit ancestor t))","hBeforeFifteen","incoming_first_palindrome"],
  ["Palindrome (orbit ancestor 15)","hAtFifteen","incoming_first_palindrome"]
 ];
 for(const[statement,proof,group]of extra)fields.push({index:fields.length+1,statement,proof,group,parentIndex:null});
 const lets=parent.fullType.slice(parent.fullType.indexOf("    let u :="),parent.fullType.indexOf("    (∀ t, t < 14"));
 const fullType="theorem "+endpoint+" :\n"+lets+"    "+fields.map(f=>f.statement).join(" ∧\n    ");
 const names=parent.fields.map((_,i)=>"h"+String(i+1).padStart(3,"0"));
 const proofStart=String.raw` := by
  dsimp only
  have hold := third_growth_nineteen_residual_history_control
  dsimp only at hold
  obtain ⟨`+names.join(", ")+String.raw`⟩ := hold
  obtain ⟨haLead, haValue, hrLead, hrValue, haNextValue,
    haEleven, haNonThree, haNonPalindrome,
    hrEleven, hrNonThree, hrNonPalindrome⟩ := checked_incoming_scalars

  have haCan : Canonical ancestor ancestorDigit 50 :=
    ⟨by decide, fun i hi => (incoming_digit_cell i hi).1,
      haLead, haValue⟩
  have hrCan : Canonical (reachedNumber 0) (reachedDigits 0) 50 :=
    ⟨by decide, fun i hi => (incoming_digit_cell i hi).2.2.1,
      hrLead, hrValue⟩
  have haRep : ∀ i, i < 50 →
      columnSum ancestorDigit 50 i = ancestorColumn i := by
    intro i hi
    exact (incoming_digit_cell i hi).2.1
  have hrRep : ∀ i, i < 50 →
      columnSum (reachedDigits 0) 50 i = controlRow 0 i := by
    intro i hi
    exact (incoming_digit_cell i hi).2.2.2
  have haAdmissible : Admissible 50 ancestorColumn :=
    NormalizationBridge.admissible_congr 50
      (columnSum ancestorDigit 50) ancestorColumn
      (NormalizationBridge.canonical_admissible ancestor ancestorDigit 50 haCan)
      haRep
  have haJoin : ∀ i, i < 50 →
      nextColumns ancestorColumn 50 i = controlRow 0 i := by
    intro i hi
    exact of_decide_eq_true
      ((List.all_eq_true.mp checked_incoming_edge.2.2)
        i (List.mem_range.mpr hi))
  have haStep : step ancestor = reachedNumber 0 :=
    (FoldedDecimal.step_eq_word_value ancestor ancestorDigit ancestorColumn 50
      haCan haRep).trans haNextValue
  have hrStep : step (reachedNumber 0) = reachedNumber 1 :=
    (FoldedDecimal.step_eq_word_value (reachedNumber 0) (reachedDigits 0)
      (controlRow 0) 50 hrCan hrRep).trans (h009 0 (by decide))

  have hCan : ∀ t, t < 14 →
      Canonical (reachedNumber t) (reachedDigits t) (controlWidth t) := by
    intro t ht
    cases t with
    | zero => exact hrCan
    | succ t => exact h001 (t+1) ht
  have hRep : ∀ t, t < 14 → ∀ i, i < controlWidth t →
      columnSum (reachedDigits t) (controlWidth t) i = controlRow t i := by
    intro t ht
    cases t with
    | zero => exact hrRep
    | succ t => exact h002 (t+1) ht
  have hSteps : ∀ t, t < 13 →
      step (reachedNumber t) = reachedNumber (t+1) := by
    intro t ht
    cases t with
    | zero => exact hrStep
    | succ t => exact h005 (t+1) ht
  have hReached : ∀ t, t < 14 →
      orbit (reachedNumber 0) t = reachedNumber t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      change step (orbit (reachedNumber 0) t) = reachedNumber (t+1)
      rw [ih (by omega), hSteps t (by omega)]
  have hMods : ∀ t, t < 14 →
      reachedNumber t % 11 = 0 ∧ ¬ 3 ∣ reachedNumber t := by
    intro t ht
    cases t with
    | zero => exact ⟨hrEleven, hrNonThree⟩
    | succ t => exact h007 (t+1) ht
  have hValues : ∀ t, t < 13 →
      DecimalDigits.value (controlRow t) (controlWidth t) =
        reachedNumber (t+1) := by
    intro t ht
    exact h009 t ht
  have hNotPal : ∀ t, t < 14 → ¬ Palindrome (reachedNumber t) := by
    intro t ht
    cases t with
    | zero => exact hrNonPalindrome
    | succ t => exact h010 (t+1) ht
  have hFirst : ∀ t, t < 14 →
      ¬ Palindrome (orbit (reachedNumber 0) t) := by
    intro t ht
    rw [hReached t ht]
    exact hNotPal t ht
  have hLast : Palindrome (orbit (reachedNumber 0) 14) := by
    change Palindrome (step (orbit (reachedNumber 0) 13))
    rw [hReached 13 (by decide)]
    exact h011

  have hShift : ∀ t, orbit ancestor (t+1) = orbit (reachedNumber 0) t := by
    intro t
    induction t with
    | zero => exact haStep
    | succ t ih =>
      change step (orbit ancestor (t+1)) = step (orbit (reachedNumber 0) t)
      rw [ih]
  have hAncestorReached : ∀ t, t < 14 →
      orbit ancestor (t+1) = reachedNumber t := by
    intro t ht
    exact (hShift t).trans (hReached t ht)
  have hBeforeFifteen : ∀ t, t < 15 →
      ¬ Palindrome (orbit ancestor t) := by
    intro t ht
    cases t with
    | zero => exact haNonPalindrome
    | succ t =>
      rw [hShift t]
      exact hFirst t (by omega)
  have hAtFifteen : Palindrome (orbit ancestor 15) := by
    have h15 : orbit ancestor 15 = orbit (reachedNumber 0) 14 := hShift 14
    rw [h15]
    exact hLast

`;
 const constructor="  exact ⟨\n"+fields.map(f=>"    "+f.proof).join(",\n")+"\n  ⟩\n";
 const body=proofStart+constructor;
 const footer="\n#print axioms "+endpoint+"\n\nend "+module+"\n";
 const source=header+defs+checks+"/-- A complete one-incoming j19 control, with the new seed's first palindrome at15. -/\n"+fullType+body+footer;
 const audit="import "+module+"\n\nopen DecimalDigits FoldedDecimal Lychrel196\nopen ZeroGapNineFifteenThirdGrowthNineteenControl\nopen ZeroGapNineFifteenThirdGrowthNineteenIncomingControl\n\nset_option autoImplicit false\n\n"+fullType.replace("theorem "+endpoint,"example")+" := by\n  exact "+endpoint+"\n\n#print axioms "+endpoint+"\n";
 return {module,parentModule,endpoint,source,header,defs,checks,fullType,body,footer,audit,fields};
}
