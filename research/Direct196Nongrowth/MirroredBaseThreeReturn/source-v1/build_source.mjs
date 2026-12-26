function buildBaseThreeReturn(baseThreeBuilt,guardedPairSource,tenSevenSource){
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseThreeReturn",endpoint="physical_base_three_nine_pair";
 function declaration(source,name){const start=source.indexOf("theorem "+name+"\n");if(start<0)throw Error("Missing exact supplier "+name);const end=source.indexOf(" := by\n",start);if(end<0)throw Error("Missing supplier proof boundary");const full=source.slice(start,end),at=full.indexOf(" :\n");if(at<0)throw Error("Missing conclusion boundary");return{full,head:full.slice(0,at+3),goal:full.slice(at+3)};}
 const pair=declaration(guardedPairSource,"physical_eight_seventeen_nine_pair"),terminal=declaration(tenSevenSource,"physical_ten_seven_incoming");
 const oldHead=baseThreeBuilt.declaration.slice(0,baseThreeBuilt.declaration.indexOf("\n    let p :="));
 const head=oldHead.replace("physical_base_three_incoming_rows",endpoint).replace("(hRoom : k+1<A)","(hRoom : k+2<A)").replace("(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)","(hUNine : u (k+1)=9)");
 if(head===oldHead||head.includes("hQ9"))throw Error("Guarded header substitution incomplete");
 const terminalGoal="    let m := k+1\n"+terminal.goal;
 const goal="    ("+baseThreeBuilt.goal+") ∧\n    ("+pair.goal+") ∧\n"+terminalGoal;
 const proof=`  let p := k+1
  have hpA : p<A := by dsimp [p]; omega
  have hqA : p+1<A := by dsimp [p]; omega
  have hRoomE : k+2<E := by omega
  have hqL : p+1<L := by omega
  have hPair :=
    ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair
      e u E L k he hu hLE heg heu hRoomE hEPrevious hELow
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine
  have hQFirst :
      nextColumns (nextColumns (nextColumns u L) L) L p=9 :=
    hPair.1.2.2.2.1
  have hIncoming :=
    ElevenFiveFourMirroredBaseThreeIncoming.physical_base_three_incoming_rows
      a e u A E L k ha he hu hEA hLE hag heg hae heu hpA
      hAPrevious hALow hEPrevious hELow hU0 hT0 hR0
      hUL hUB hTL hTB hRL hRB hQFirst
  have hCases :
      BaseThreeIncomingCases (a p) (e p) (u p) (carry e (E-p))
        (carry e (p+1)) (carry a (A-k)) (carry a (A-(p+1)))
        (carry a (A-p)) (carry a (p+1)) :=
    hIncoming.2.2.2.2.2.2.2.2.2.2
  have hFirst :
      e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1 ∧
      a p=7+9*carry a (A-p) ∧
      carry a (p+1)=carry a (A-p) := by
    rcases hCases with hTen | hFour | hThirteen | hFive | hSix
    · exact hTen.2
    · have hOther : u p=12 := hFour.1
      omega
    · have hOther : u p=12 := hThirteen.1
      omega
    · have hOther : u p=13 := hFive.1
      omega
    · have hOther : u p=14 := hSix.1
      omega
  have hSecondUNine : nextColumns e E (p+1)=9 :=
    (heu (p+1) hqL).trans hPair.2.2.1.1
  have hTerminal := ElevenFiveFourTenSevenIncoming.physical_ten_seven_incoming
    a e A E p ha he hEA hag heg hae hqA
    hFirst.1 hFirst.2.1 hFirst.2.2.1
    hFirst.2.2.2.1 hFirst.2.2.2.2 hSecondUNine
  exact ⟨hIncoming,hPair,hTerminal⟩
`;
 const imports=["P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn","P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseThreeIncoming","P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming"];
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const opens="open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseThreeIncoming\n";
 const publicDeclaration=head+"\n"+goal+" := by\n";
 const source=imports.map(x=>"import "+x+"\n").join("")+"\n/-! Guarded base-three two-column return. All incoming and two-point outputs remain intact; the accepted TenSeven theorem supplies the entire terminal split. -/\nnamespace "+module+"\n"+opens+options+"\n"+publicDeclaration+proof+"\nend "+module+"\n\n#print axioms "+module+"."+endpoint+"\n";
 const fullGoal="    ("+baseThreeBuilt.fullGoal+") ∧\n    ("+pair.goal+") ∧\n"+terminalGoal;
 const call=baseThreeBuilt.call.replace("hQ9","hUNine");
 const audit="import "+module+"\n"+opens+options+"\n"+head.replace("theorem "+endpoint,"example")+"\n"+fullGoal+" := by\n  simpa only [MirroredInletFourRows, ElevenFiveFourMirroredBaseThreeIncoming.BaseThreeIncomingCases] using\n    ("+module+"."+endpoint+" "+call+")\n\n#print axioms "+module+"."+endpoint+"\n";
 return{module,endpoint,imports,source,audit,head,goal,fullGoal,publicDeclaration,proof,call,pairDeclaration:pair,terminalDeclaration:terminal,terminalGoal,scope:{public_arguments:31,full_endpoints:1,scalar_reproofs:0,new_assignment_searches:0,native:0}};
}
