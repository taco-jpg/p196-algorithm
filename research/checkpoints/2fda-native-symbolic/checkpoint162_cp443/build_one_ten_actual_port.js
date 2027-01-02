async function buildOneTenActual(){
 const H=eval("("+load("RootHFunction")+")"),pub=eval("("+load("CP162CloudPublishTextFunction")+")"),base=load("Native181ThreeExitExclusionDraft"),buffer=load("Native181OneTenExitBufferDraft"),join=load("Native181TwelveSevenThirteenActualDraft"),ns="Actual196OriginalFiveElevenOneTenPort",name="original_five_eleven_one_ten_port",module="P196."+ns;
 const marker="(hi16 : columnSum i L 16=13) :\n",at=base.public_header.indexOf(marker);if(at<0||base.public_header.indexOf(marker,at+1)>=0)throw Error("exact33-binder prefix");
 const params=base.public_header.slice(0,at+marker.length-3).replace("theorem original_five_eleven_three_exits_excluded","theorem "+name);
 const more=`\n    (hi17 : columnSum i L 17=7) (he17 : columnSum e L 17=9)
    (he18 : columnSum e L 18=9) (he19 : columnSum e L 19=9)
    (he20 : columnSum e L 20=9) (hi21 : columnSum i L 21=5)
    (he21 : columnSum e L 21=9) (he22three : columnSum e L 22=3)
    (he23sixteen : columnSum e L 23=16)
    (he24guard : columnSum e L 24=1 ∨ columnSum e L 24=10) :
    DecimalDigits.carry (columnSum p M) (M-25)=1 ∧
    columnSum c V 24=14 ∧ columnSum c V 25≤9`;
 const header=params+more;
 const starts=base.complete_source.indexOf("    have high :="),ends=base.complete_source.indexOf("    have seed :=",starts);if(starts<0||ends<0)throw Error("retained complete preparatory proof");
 let body=base.complete_source.slice(starts,ends).split("\n").map(l=>l.startsWith("  ")?l.slice(2):l).join("\n");
 const oldCases=`      rcases he24guard with hz | he | hn
      · omega
      · omega
      · have hnine := hn.1
        omega`,newCases=`      rcases he24guard with hone | hten <;> omega`;
 if(!body.includes(oldCases))throw Error("exact26 width guard block");body=body.replace(oldCases,newCases);
 const tail=`  have seed := Actual196OriginalOneTenExitBuffer.one_ten_exit_buffer
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    L N M V base.admissible_E base.admissible_A base.admissible_P
    frame.width_EA frame.width_AP frame.width_PC
    frame.mode_E frame.mode_A frame.mode_P frame.map_EA frame.map_AP frame.map_PC
    h26L hA12 hP12 hC12 hErun he22three he23sixteen he24guard
  obtain ⟨hblock,hC22,hC23,_hP24,_hP25,hC24corr,hC25high,hC25low⟩ := seed
  have h29V : 29<V := by
    have hEA := frame.width_EA
    have hAP := frame.width_AP
    have hPC := frame.width_PC
    omega
  have hb := carry_bounded (columnSum p M) M base.admissible_P.2.2.1 (M-25) (by omega)
  have hone : DecimalDigits.carry (columnSum p M) (M-25)=1 := by
    by_contra hn
    have hz : DecimalDigits.carry (columnSum p M) (M-25)=0 := by omega
    have hC24 : columnSum c V 24=13 := by omega
    have hC25 := hC25high hC24
    exact Actual196OriginalTwelveSevenThirteenObstruction.original_twelve_seven_thirteen_impossible
      tau W F t V W0 gFinal final c s segment0 same time0 h29V
      hC10 hC11 (by intro j hj hk; exact hblock j hj (by omega))
      hC22 hC23 hC24 (by omega)
  have hC24 : columnSum c V 24=14 := by omega
  exact ⟨hone,hC24,hC25low hC24⟩`;
 const opens=base.complete_source.slice(base.complete_source.indexOf("open Lychrel196"),base.complete_source.indexOf("\ntheorem "));
 const source="import Lean\nimport P196.Actual196OriginalOneTenExitBuffer\nimport P196.Actual196OriginalTwelveSevenThirteenObstruction\n\n/-! A new selected-branch corollary on the SAME original first-hit history.\nThe complete ThreeExitExclusion preparatory proof is retained, with only the\none-or-ten width guard and the new correlated buffer/actual obstruction join.\nAll existing parent results remain available in their original modules. -/\nnamespace "+ns+"\n"+opens+"\n\n"+header+" := by\n  have haE : Admissible L (columnSum e L) :=\n    canonical_admissible _ _ _ frame.previous.1\n"+body+tail+"\n\n#print axioms "+ns+"."+name+"\n\nend "+ns+"\n";
 const args=[...base.literal_arguments,"hi17","he17","he18","he19","he20","hi21","he21","he22three","he23sixteen","he24guard"];
 if(args.length!==43)throw Error("43 exact applied arguments");
 const audit="import "+module+"\n\n"+opens+"\n\nexample"+header.slice(("theorem "+name).length)+" := by\n  exact "+ns+"."+name+"\n    "+args.join(" ")+"\n\n#print axioms "+ns+"."+name+"\n";
 const start=source.indexOf("theorem "+name),end=source.indexOf("\n\n#print axioms",start),decl=source.slice(start,end),span={start_utf16:start,end_utf16:end,start_utf8:H(source.slice(0,start)).bytes,end_utf8:H(source.slice(0,end)).bytes};
 await pub("Native181OneTenActualPortSource",source);await pub("Native181OneTenActualPortAudit",audit);
 await pub("Native181OneTenActualPortDraft",{schema:"p196.native181.one-ten-actual-port.draft.v1",module,namespace:ns,endpoint:ns+"."+name,source:H(source),audit:H(audit),complete_source:source,full_literal_audit:audit,public_header:header,complete_declarations:[{name,qualified_name:ns+"."+name,kind:"theorem",visibility:"public",module,header,header_pin:H(header),complete_text:decl,complete_declaration_pin:H(decl),current_exact_span:span}],literal_arguments:args,imports:["Lean","P196.Actual196OriginalOneTenExitBuffer","P196.Actual196OriginalTwelveSevenThirteenObstruction"],source_author:"/root",retained_complete_preparatory_source:base.source,retained_source_draft:load("Native181ThreeExitExclusionDraftPins"),retained_preparatory_proof:{source_start_utf16:starts,source_end_utf16:ends,complete_original_text:base.complete_source.slice(starts,ends),current_text:body,width_guard_replacement:{before:oldCases,after:newCases}},new_buffer:{draft:load("Native181OneTenExitBufferDraftPins"),source:buffer.source,audit:buffer.audit},new_actual_obstruction:{draft:load("Native181TwelveSevenThirteenActualDraftPins"),source:join.source,audit:join.audit},scope:"Under the same original43 explicitly quantified arguments, E24one-or-ten forces the actual P reverse25 carry1, C24fourteen and C25<=9. No E25 restriction or extra width premise is introduced;26<L follows from the original reflection and E1thirteen. This new corollary does not replace or weaken any parent result.",source_entries:0,audit_entries:0,native_admitted:false,independent_review_pending:true,actual196_resolved:false});
 return{source:H(source),audit:H(audit),draft:load("Native181OneTenActualPortDraftPins"),header,audit_arguments:args.length};
}