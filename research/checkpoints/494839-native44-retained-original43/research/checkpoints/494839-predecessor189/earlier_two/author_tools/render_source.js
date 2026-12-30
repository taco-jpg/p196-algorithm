function renderEarlierTwo22(){
 const imports=Array.from({length:31},(_,i)=>"import P196.W20ScalarT240.Terminal22Preimage171EarlierStep"+(22+i)).join("\n");
 const one=Array.from({length:32},(_,i)=>"oneTree"+(22+i)).join(",\n    ");
 const two=Array.from({length:32},(_,i)=>"twoTree"+(22+i)).join(",\n    ");
 const alternatives=Array.from({length:31},(_,i)=>"j="+i).join(" ∨ ");
 const cases=Array.from({length:31},(_,i)=>{
  const s=22+i,n=s+1;
  return "    · change StepClaim "+s+" oneTree"+s+" twoTree"+s+" (.leaf .empty)\n"+
   "        oneTree"+n+" twoTree"+n+" (.leaf .empty) (oneGuard "+n+")\n"+
   "      refine ⟨oneStep"+s+",twoStep"+s+",?_⟩\n"+
   "      intro c\n"+
   "      rfl";
 }).join("\n");
 return imports+"\n"+
"import P196.W20ScalarT240.ActualThreeForestSequence\n"+
"import P196.W20ScalarT240.Terminal22Selected16ShorterGuardSupport\n\n"+
"namespace W20ScalarT240.Terminal22Selected16EarlierTwoExclusion\n"+
"open ExceptionalPrefix PrefixTreeForest PrefixTreeThreeDepth\n"+
"open ActualGuardedTripleForests ActualThreeForestSequence\n"+
"open Terminal22Preimage171Earlier\n"+
"set_option autoImplicit false\n"+
"set_option Elab.async false\n"+
"set_option maxHeartbeats 4000000\n"+
"set_option maxRecDepth 10000\n\n"+
"/-- The exact retained one-depth forests, indexed from phase22. -/\n"+
"private def oneSequence (j : Nat) : Forest :=\n"+
"  [ "+one+" ].getD j (.leaf .empty)\n\n"+
"/-- The exact retained two-depth forests, indexed from phase22. -/\n"+
"private def twoSequence (j : Nat) : Forest :=\n"+
"  [ "+two+" ].getD j (.leaf .empty)\n\n"+
"private def fullDepth (j : Nat) : Nat := 15-(j+1)/4\n\n"+
"private def guardSequence (j : Nat) (q : List Nat) : Bool :=\n"+
"  oneGuard (22+j) q\n\n"+
"private theorem empty_one53 : oneAt53=[] := by\n"+
"  rfl\n\n"+
"private theorem empty_two53 : twoAt53=[] := by\n"+
"  rfl\n\n"+
"/-- Arbitrary membership in the retained two-depth phase22 forest is\n"+
"impossible for these SAME actual cap rows. Every old one/two step is\n"+
"reused. No selected case, packed carry code, saved path, or provider\n"+
"certificate is required; the third-depth component is empty throughout. -/\n"+
"theorem caps_earlier_two22_excluded\n"+
"    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n"+
"    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)\n"+
"    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n"+
"    (h36 : (rows.getD (b+36) []).getD 4 0=13)\n"+
"    (hentry : (rows.getD (b+22) []).take 14∈forestMembers twoTree22) :\n"+
"    False := by\n"+
"  have guards := Terminal22Selected16ShorterProviders.caps_shorter_guards\n"+
"    width rows hc b hb hw15 h27 h36\n"+
"  have hdepth : ∀ j : Nat, j≤31 → 3≤fullDepth j ∧ fullDepth j≤width := by\n"+
"    intro j hj\n"+
"    unfold fullDepth\n"+
"    omega\n"+
"  have hnext : ∀ j : Nat, j<31 →\n"+
"      fullDepth (j+1)=fullDepth j-advance (22+j) := by\n"+
"    intro j hj\n"+
"    unfold fullDepth advance\n"+
"    split <;> omega\n"+
"  have hsteps : ∀ j : Nat, j<31 →\n"+
"      StepClaim (22+j) (oneSequence j) (twoSequence j) (.leaf .empty)\n"+
"        (oneSequence (j+1)) (twoSequence (j+1)) (.leaf .empty)\n"+
"        (guardSequence (j+1)) := by\n"+
"    intro j hj\n"+
"    have hphases : "+alternatives+" := by omega\n"+
"    rcases hphases with "+Array(31).fill("rfl").join(" | ")+"\n"+
cases+"\n"+
"  have hguards : ∀ j : Nat, j<31 →\n"+
"      guardSequence (j+1)\n"+
"        ((rows.getD (b+(22+(j+1))) []).take (fullDepth (j+1)-2))=true := by\n"+
"    intro j hj\n"+
"    have hs : 22+(j+1)-21=(j+1)+1 := by omega\n"+
"    have hg := guards (22+(j+1)) (by omega) (by omega)\n"+
"    simpa only [guardSequence,fullDepth,\n"+
"      Terminal22Selected16ShorterProviders.thirdDepth,hs] using hg\n"+
"  have hstart : Cover rows b 22 (fullDepth 0)\n"+
"      (oneSequence 0) (twoSequence 0) (.leaf .empty) := by\n"+
"    change (rows.getD (b+22) []).take 13∈forestMembers oneTree22 ∨\n"+
"      (rows.getD (b+22) []).take 14∈forestMembers twoTree22 ∨\n"+
"      (rows.getD (b+22) []).take 15∈([] : List (List Nat))\n"+
"    exact Or.inr (Or.inl hentry)\n"+
"  have hfinal := caps_sequence width rows hc b hb\n"+
"    22 31 (by decide) fullDepth oneSequence twoSequence\n"+
"    (fun _ => (.leaf .empty : Forest)) guardSequence\n"+
"    hdepth hnext hsteps hguards hstart\n"+
"  change (rows.getD (b+53) []).take 5∈oneAt53 ∨\n"+
"    (rows.getD (b+53) []).take 6∈twoAt53 ∨\n"+
"    (rows.getD (b+53) []).take 7∈([] : List (List Nat)) at hfinal\n"+
"  rcases hfinal with hOne | hTwo | hThree\n"+
"  · have impossible : (rows.getD (b+53) []).take 5∈([] : List (List Nat)) := by\n"+
"      simpa only [empty_one53] using hOne\n"+
"    cases impossible\n"+
"  · have impossible : (rows.getD (b+53) []).take 6∈([] : List (List Nat)) := by\n"+
"      simpa only [empty_two53] using hTwo\n"+
"    cases impossible\n"+
"  · cases hThree\n\n"+
"#print axioms caps_earlier_two22_excluded\n"+
"end W20ScalarT240.Terminal22Selected16EarlierTwoExclusion\n";
}
