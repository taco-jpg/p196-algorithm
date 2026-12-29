function verifyQ4FiveSevenPhaseReturn(files, H) {
  const records=[];
  const check=(id,pass,details={})=>records.push({id,pass:Boolean(pass),details});
  const src=files["draft/OneEightLow111Q4FiveSevenPhaseReturn.lean"];
  const audit=files["draft/OneEightLow111Q4FiveSevenPhaseReturnAudit.lean"];
  const parent=files["reference/BaseFiveSource.lean"];
  const parentAudit=files["reference/BaseFiveAudit.lean"];
  const three=files["reference/ThreeTwelveCarryBalanceReturn.lean"];
  const zero=files["reference/NineZeroLowFutureTransition.lean"];
  const phase=files["reference/ActualAncestorPhaseClosure.lean"];
  const nine=files["reference/OneTenEightSeventeenNinePhase.lean"];
  const literal=JSON.parse(files["LITERAL_EXPANSION.json"]);
  function signature(s,name){
    const begin=s.indexOf("theorem "+name+"\n"); if(begin<0)throw Error("missing "+name);
    let depth=0,colon=-1;
    for(let i=begin;i<s.length;i++){
      if("([{".includes(s[i]))depth++;
      if(")]}".includes(s[i]))depth--;
      if(s[i]===":"&&depth===0){colon=i;break;}
    }
    const end=s.indexOf(" := by",colon);
    if(colon<0||end<0)throw Error("missing signature end "+name);
    return {header:s.slice(begin,colon+1),result:s.slice(colon+1,end).trim()};
  }
  function arity(header){
    let count=0;
    for(let i=header.indexOf("\n");i<header.length;i++){
      if(header[i]!=="(")continue;
      const start=i;let depth=1;
      while(++i<header.length&&depth){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
      const group=header.slice(start+1,i);
      const colon=group.indexOf(":");
      if(colon<0)throw Error("untyped binder");
      count+=group.slice(0,colon).trim().split(/\s+/).length;
    }
    return count;
  }
  function balanced(s){
    const stack=[],pairs={")":"(","]":"[","}":"{"};
    for(const c of s){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==pairs[c])return false;}
    return stack.length===0;
  }
  const oldName="same_low111_one_q_four_five_filtered_return";
  const newName="same_low111_one_q_four_five_seven_phase_return";
  const genericName="same_q4_high_fourteen_seven_phase_return";
  const old=signature(parent,oldName),main=signature(src,newName),generic=signature(src,genericName);
  const oldLiteral=signature(parentAudit,"literal_"+oldName);
  const mainLiteral=signature(audit,"literal_"+newName),genericLiteral=signature(audit,"literal_"+genericName);
  const pins=[
    ["source",src,18646,"b739e2949da61610ce8b6db42c4f745e2661f8bf560763d37e70854a13bcfbdd","8a5915f1f82735c7294fbd1ef6053a0a9665d4ce"],
    ["audit",audit,25919,"348622b2a739fe2b4db9637d9d765829ca0454155ab3fc21ce2023a6777c275a","bfcd5328e554f9c6458b792870e5173486cbdb56"],
    ["parent_source",parent,18716,"32b7a522b28cc77d02bbe8ec9db516cafd530f134cf582849e8ab4ef4e574ced","6eede0ad22c902957b578fefa8acafbd135264a7"],
    ["parent_audit",parentAudit,23520,"6f7c737c42081d52b526dfff64461ae433ad652532fb8c3f913916a71e9a092e","4be9b2598a3d1ee08e6d2fd21a923fcbabbc35ec"],
    ["three_twelve",three,11974,"0591c31a9f889122434e6799c1345ad0ba83870b1e30404386abc90cb88a8064","1cd59579167268f8ad8d036b81ae730b31564a90"],
    ["nine_zero",zero,10832,"de805e7d3b075ed9b5cb9da080c52595bc7ce3524efb17fd7418919692c0b27f","df5ca280ec0832ca06d49d33a048dabf2ad163f1"],
    ["ancestor",phase,10519,"deb2b516d1355d1cf729455c6c99cecd3710e2bbcce568da1ca553b9ccb3ea80","fdceba699779055a93892e2d2d2a0c128eace654"],
    ["nine_phase",nine,15842,"3c3ddb01203b5221361ff3c5f03fecb48cd064c8477de2697861b632fdb921c9","43f957b451869c7bf48d268e15d8f6fda627aa87"]
  ];
  for(const [id,text,bytes,sha,git] of pins){const p=H.fingerprint(text);check(id+"_whole",p.bytes===bytes&&p.sha256===sha&&p.git_blob_sha1===git,p);}
  check("source_balance",balanced(src));
  check("audit_balance",balanced(audit));
  check("no_proof_placeholders",!(/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b/.test(src+"\n"+audit)));
  check("no_axiom_declarations",!/^\s*axiom\s/m.test(src+"\n"+audit));
  check("no_unavailable_by_contra",!(/\bby_contra\b/.test(src)));
  check("direct_imports",JSON.stringify(src.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import OneEightLow111OneFourFiveSuccessorFilter","import ThreeTwelveCarryBalanceReturn","import NineZeroLowFutureTransition"]));
  check("missing_common_not_imported",!src.includes("OneEightLow111Q4CommonHighFuture"));
  check("public_declarations",JSON.stringify([...src.matchAll(/^theorem (\S+)/gm)].map(x=>x[1]))===JSON.stringify([genericName,newName]));
  check("generic_arity_27",arity(generic.header)===27);
  check("actual_arity_26",arity(main.header)===26);
  check("literal_generic_arity_27",arity(genericLiteral.header)===27);
  check("literal_actual_arity_26",arity(mainLiteral.header)===26);
  check("original_26_header_exact",main.header===old.header.replace(oldName,newName));
  check("original_26_literal_header_exact",mainLiteral.header===oldLiteral.header.replace("literal_"+oldName,"literal_"+newName));
  check("entire_source_parent_first",main.result.startsWith("("+old.result+") ∧"));
  check("entire_literal_parent_first",mainLiteral.result.startsWith("("+oldLiteral.result+") ∧"));
  check("literal_parent_record_exact",literal.oldParentLiteral===oldLiteral.result);
  check("source_parent_called_once",(src.match(/have previous := same_low111_one_q_four_five_filtered_return/g)||[]).length===1);
  check("same_parent_witness_selected",src.includes("previous.2 qFour")&&src.includes("⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,profiles,filtered⟩"));
  check("same_witness_returned",src.includes("⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,profiles,filtered,?_⟩"));
  check("new_guards_returned_only",!main.header.includes("hFourteen")&&!main.header.includes("hSeven")&&src.includes("intro five qFourteen seven"));
  check("same_filtered_state",src.includes("have state := filtered five"));
  check("room_derived_from_actual_arrival",src.includes("using arrival.1.1"));
  check("actual_C_low_retained",src.includes("using cLow")&&src.includes("currentCLow qFourteen"));
  check("same_P_phase_call",src.includes("P U W j 4 hP hRoom hGrowP hPU (by decide) matchedFour"));
  check("same_P_three_twelve_call",src.includes("P U W L (j+1) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR"));
  check("three_twelve_arguments_complete",src.includes("uLowAfter tLowAfter rLowAfter aZero bZero cZero"));
  const threeHeader=signature(three,"same_three_twelve_low011_high000_return").header;
  check("three_twelve_arity_24",arity(threeHeader)===24);
  check("three_twelve_no_current_U4_premise",!threeHeader.includes("U i=4")&&!threeHeader.includes("U (i+1)=4"));
  check("three_twelve_no_A_ancestor",!(/\bA\b/.test(threeHeader)));
  check("nine_zero_exact_public_call",src.includes("Q L (j+1) hQ hB (by omega) hcQ hcB hcC hsmall qNine qLow bLowReturn cLowReturn"));
  const zeroHeader=signature(zero,"future_nine_zero_next_low_support").header;
  check("nine_zero_arity_14",arity(zeroHeader)===14);
  check("free_reflected_Q_bit",src.includes("B (j+2)=(9+carry Q (L-(j+1)))%10"));
  check("both_actual_bit_cases",src.includes("rcases dCases with dZero | dOne"));
  check("zero_case_checked_future_supplier",src.includes("have nextNine := support.2.2.2.2.2 qReturn"));
  check("one_case_uses_actual_C_low_bound",src.includes("have lowBit := row_bit C (L+1) (j+2) hC (by omega)")&&src.includes("C (j+2)+carry C (j+2)<10"));
  check("future_boundary_complete",src.includes("⟨qReturn,qLowReturn,bLowFollowing,cLowFollowing⟩"));
  check("return_actual_index",src.includes("FiveSevenPhaseReturn P U W L (finish+2)")&&src.includes("NineBoundary P U W L (j+2)"));
  check("matched_bases_3_then_1",src.includes("Matched P W (j+1) 3")&&src.includes("Matched P W (j+2) 1"));
  check("return_rows_71499_then_4999",src.includes("U (j+1)=7 ∧ T (j+1)=14 ∧ R (j+1)=9 ∧ Q (j+1)=9")&&src.includes("U (j+2)=4 ∧ T (j+2)=9 ∧ R (j+2)=9 ∧ Q (j+2)=9"));
  check("no_new_A_parameter",!(/\bA\b/.test(generic.header+main.header)));
  check("prior_high_Q15_retained",src.includes("(Q j=15 ∧ carry R (L-(j+1))=1"));
  const oldHelpers=parent.slice(parent.indexOf("private theorem row_bit"),parent.indexOf("private theorem nine_nine_or_fourteen_future_bridge"));
  const currentHelpers=src.slice(src.indexOf("private theorem row_bit"),src.indexOf("private theorem seven_low011_high010"));
  check("five_copied_helpers_exact",currentHelpers===oldHelpers);
  check("five_copied_helpers_count",(currentHelpers.match(/^private theorem /gm)||[]).length===5);
  check("no_scalar_enumeration_engine",!src.includes("interval_cases")&&!src.includes("native_decide"));
  check("complete_literal_alias_expansion",!(/\b(?:Matched|NineBoundary|FutureBoundary|FiveSevenPhaseReturn|Q4FiveHighSuccessor|Q4FiveSevenFirstReturn|Q4FiveFilteredFirstReturn|Q4FiveFilteredArrival|Q4ReturnProfiles|UpperHighTRQFrame)\b/.test(audit)));
  check("literal_high_exact",genericLiteral.header.includes("("+literal.expandedHigh+")"));
  check("literal_return_exact",genericLiteral.result==="("+literal.expandedReturn+")");
  check("new_full_guard_literal",mainLiteral.result.includes(literal.newGuardLiteral));
  const expectedQueries=[genericName,newName].flatMap(n=>["#check "+n,"#print axioms "+n]);
  check("source_all_four_queries",JSON.stringify(src.split("\n").filter(x=>/^#(check|print axioms) /.test(x)))===JSON.stringify(expectedQueries));
  check("audit_all_four_queries",JSON.stringify(audit.split("\n").filter(x=>/^#(check|print axioms) /.test(x)))===JSON.stringify(expectedQueries.map(x=>x.replace(genericName,"literal_"+genericName).replace(newName,"literal_"+newName))));
  check("source_namespace_closed",src.endsWith("end P196.Research.OneEightLow111Q4FiveSevenPhaseReturn\n"));
  check("source_no_new_native_authority",!src.includes("ROOT_NATIVE")&&!src.includes("ACTIVATION_CONSUMED"));
  return {schema:1,status:records.every(r=>r.pass)?"PASS_CURRENT_SOURCE_DATA_ONLY":"FAIL_CURRENT_SOURCE_DATA_ONLY",checks:records.length,passed:records.filter(r=>r.pass).length,failed:records.filter(r=>!r.pass).length,records,native_runs:0,author_only:true,independent_review:false,P196:"UNDECIDED"};
}
