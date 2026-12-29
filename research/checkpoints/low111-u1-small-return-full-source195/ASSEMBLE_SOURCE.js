function assembleSmallReturns(F,H,U){
 const names={
  generic:{oldModule:"OneEightLow111OneUpperEntryFull",newModule:"OneEightLow111OneSmallReturnFull",oldName:"same_complete_phase_b_one_eight_one_upper_entry",newName:"same_complete_phase_b_one_eight_one_small_return"},
  actual:{oldModule:"SeventeenOneU26OneLow111OneUpperEntry",newModule:"SeventeenOneU26OneLow111OneSmallReturn",oldName:"same_u26_one_phase_b_one_eight_one_upper_entry",newName:"same_u26_one_phase_b_one_eight_one_small_return"}
 };
 function once(t,a,b,label){const p=t.indexOf(a);if(p<0||t.indexOf(a,p+1)>=0)throw Error("Unique span: "+label);return t.slice(0,p)+b+t.slice(p+a.length);}
 const q1=U.splitDeclaration(F["reference/Q1/OneEightLow111OneImmediateReturn.lean"],"same_low111_one_q_one_base_at_most_two");
 const q1l=U.splitDeclaration(F["reference/Q1/OneEightLow111OneImmediateReturnAudit.lean"],"literal_same_low111_one_q_one_base_at_most_two");
 const q2=U.splitDeclaration(F["reference/Q2/OneEightLow111OneTwoBoundedReturn.lean"],"same_low111_one_q_two_bounded_return");
 const q2l=U.splitDeclaration(F["reference/Q2/OneEightLow111OneTwoBoundedReturnAudit.lean"],"literal_same_low111_one_q_two_bounded_return");
 const append = literal => "(U (exit+1)=1 → carry U (L-(exit+2))=1 →\n        ("+
 U.replaceIndex((literal?q1l:q1).conclusion.trim(),"i","exit")+") ∧\n        ("+
 U.replaceIndex((literal?q2l:q2).conclusion.trim(),"i","exit")+"))";
 const outputs={},inverse=[],interfaces=[];
 for(const kind of ["generic","actual"]){
  const n=names[kind];
  for(const literal of [false,true]){
   const file=n.oldModule+(literal?"Audit":"")+".lean",dest="source/"+n.newModule+(literal?"Audit":"")+".lean";
   const oldName=(literal?"literal_":"")+n.oldName,newName=(literal?"literal_":"")+n.newName;
   const oldText=F["reference/Parent/"+file],p=U.splitDeclaration(oldText,oldName),s=U.selectedExit(p.conclusion);
   let prolog=p.prolog;
   if(literal)prolog=once(prolog,"import "+n.oldModule+"\n","import "+n.newModule+"\n",dest+" import");
   else{
    if(kind==="generic")prolog=once(prolog,"import OneEightLow111OneSuccessor\nimport OneEightLow111OneUpperEntry\n","import OneEightLow111OneUpperEntryFull\nimport OneEightLow111OneTwoBoundedReturn\n",dest+" imports");
    else prolog=once(prolog,"import SeventeenOneU26OneLow111OneSuccessor\nimport OneEightLow111OneUpperEntry\n","import SeventeenOneU26OneLow111OneUpperEntry\nimport OneEightLow111OneSmallReturnFull\n",dest+" imports");
    prolog=once(prolog,"namespace P196.Research."+n.oldModule+"\n","namespace P196.Research."+n.newModule+"\n",dest+" namespace");
    prolog=once(prolog,"set_option autoImplicit false\n","open P196.Research.OneEightLow111OneTwoBoundedReturn\nset_option autoImplicit false\n",dest+" predicate scope");
   }
   const telescope=once(p.telescope,"theorem "+oldName+"\n","theorem "+newName+"\n",dest+" theorem name");
   const newBody=" ("+s.body+") ∧\n      "+append(literal),conclusion=s.prefix+newBody+s.suffix;
   let proof=p.proofAndTail;
   if(literal){
    proof=proof.split("P196.Research."+n.oldModule+"."+n.oldName).join("P196.Research."+n.newModule+"."+n.newName);
    proof=once(proof,"#print axioms "+oldName+"\n","#print axioms "+newName+"\n",dest+" query");
   }else{
    const predecessor=kind==="generic"?"P196.Research.OneEightLow111OneSuccessor.same_complete_phase_b_one_eight_one_successor":"P196.Research.SeventeenOneU26OneLow111OneSuccessor.same_u26_one_phase_b_one_eight_one_successor";
    proof=once(proof,predecessor,"P196.Research."+n.oldModule+"."+n.oldName,dest+" parent call");
    proof=once(proof,"  obtain ⟨exit,data,oldSuccessor⟩ := exits phaseB exitFourteen nextFourteen\n  refine ⟨exit,⟨data,oldSuccessor⟩,?_⟩\n","  obtain ⟨exit,oldData⟩ := exits phaseB exitFourteen nextFourteen\n  refine ⟨exit,oldData,?_⟩\n",dest+" same exit");
    proof=once(proof,"  have selected := data.2.2.2.2.2.2.1 exit data.1 (Nat.le_refl exit)\n","  have data := oldData.1.1\n  have selected := data.2.2.2.2.2.2.1 exit data.1 (Nat.le_refl exit)\n",dest+" retained state projection");
    const before="  exact same_one_upper_entry\n    P U W L exit hP hU hT hR hQ hB hLW hGrowP hPU hP0\n    hcU hcT hcR hcQ hcB hcC hsmall selectedFuture data.2.2.2.2.1 hOne hHigh\n";
    const args="      P U W L exit hP hU hT hR hQ hB hLW hGrowP hPU hP0\n      hcU hcT hcR hcQ hcB hcC hsmall selectedFuture data.2.2.2.2.1 hOne hHigh\n";
    proof=once(proof,before,"  constructor\n  · exact P196.Research.OneEightLow111OneImmediateReturn.same_low111_one_q_one_base_at_most_two\n"+args+"  · exact P196.Research.OneEightLow111OneTwoBoundedReturn.same_low111_one_q_two_bounded_return\n"+args,dest+" supplier calls");
    proof=once(proof,"#print axioms "+n.oldName+"\n","#print axioms "+n.newName+"\n",dest+" source query");
    proof=once(proof,"end P196.Research."+n.oldModule+"\n","end P196.Research."+n.newModule+"\n",dest+" namespace end");
   }
   const current=prolog+telescope+conclusion+proof;
   const groups=[
    {name:"imports_and_namespace",before:p.prolog,after:prolog},
    {name:"theorem_name_only",before:p.telescope,after:telescope},
    {name:"same_selected_exit_strengthening",before:s.body,after:newBody},
    {name:"proof_and_queries",before:p.proofAndTail,after:proof}
   ];
   let recovered=current;
   for(const g of [...groups].reverse())recovered=once(recovered,g.after,g.before,dest+" inverse "+g.name);
   if(recovered!==oldText)throw Error("Whole parent inverse "+dest);
   if(U.splitDeclaration(current,newName).telescope.replace(newName,oldName)!==p.telescope)throw Error("Caller changed "+dest);
   outputs[dest]=current;
   inverse.push({file:dest,parent_file:"reference/Parent/"+file,parent:H.pin(oldText),current:H.pin(current),groups,whole_parent_inverse:true,selected_exit_only:true,old_conclusion_prefix:H.pin(s.prefix),old_conclusion_suffix:H.pin(s.suffix),whole_retained_selected_body:H.pin(s.body)});
   interfaces.push({file:dest,module:n.newModule+(literal?"Audit":""),endpoint:newName,arity:kind==="generic"?31:50,literal,whole_header:U.splitDeclaration(current,newName).wholeHeader,caller_telescope:telescope,same_selected_exit_old_body:s.body,added_selected_exit_conclusion:append(literal)});
  }
 }
 return {outputs,inverse,interfaces,supplier_conclusions:{source_q1:q1.conclusion,source_q2:q2.conclusion,literal_q1:q1l.conclusion,literal_q2:q2l.conclusion}};
}
