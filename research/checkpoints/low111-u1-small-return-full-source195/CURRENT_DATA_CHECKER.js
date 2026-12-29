function verifySmallReturnFullPacket(F,H){
 const records=[];const check=(id,ok,detail)=>records.push({id,pass:Boolean(ok),detail});
 const J=n=>JSON.parse(F[n]),U=new Function(F["SOURCE_TEXT_UTILITIES.js"])();
 const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json"),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const imports=t=>[...t.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
 function binders(t){const tail=t.slice(t.indexOf("\n")+1);let depth=0,start=-1,names=[];
  for(let i=0;i<tail.length;i++){if(tail[i]==="("){if(depth++===0)start=i+1;}else if(tail[i]===")"){if(--depth===0){const g=tail.slice(start,i),c=g.indexOf(":");if(c<0)throw Error("Unnamed binder");names.push(...g.slice(0,c).trim().split(/\s+/));}}}
  if(depth!==0||names.some(n=>!/^[_A-Za-z][_A-Za-z0-9]*$/.test(n)))throw Error("Binder syntax");return names;}
 function balanced(t){const stack=[],pairs={")":"(","]":"[","}":"{"};for(const c of t){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==pairs[c])return false;}return stack.length===0;}
 function replaceOnce(t,a,b){const i=t.indexOf(a);if(i<0||t.indexOf(a,i+1)>=0)throw Error("Nonunique inverse");return t.slice(0,i)+b+t.slice(i+a.length);}
 for(const row of recipe.inputs)check("whole_input:"+row.file,typeof F[row.file]==="string"&&same(H.pin(F[row.file]),row.binding),"Complete current input fingerprint; no old recipe execution.");
 const inv=J("EXACT_PARENT_INVERSES.json").inverses,I=J("PUBLIC_INTERFACES.json").interfaces,A=J("SUPPLIER_APPLICATIONS.json"),scope=J("SOURCE_SCOPE.json");
 check("four_complete_interfaces",I.length===4&&inv.length===4,"Two source endpoints and both full literal declarations.");
 for(const row of I){
  const prior=inv.find(x=>x.file===row.file),current=F[row.file],parent=F[prior.parent_file];
  const p=U.splitDeclaration(current,row.endpoint),oldName=prior.groups[1].before.match(/^theorem (\w+)/)[1],old=U.splitDeclaration(parent,oldName);
  const selected=U.selectedExit(p.conclusion),oldSelected=U.selectedExit(old.conclusion);
  const names=binders(p.telescope),oldNames=binders(old.telescope);
  check(row.file+":arity",names.length===row.arity&&same(names,oldNames),"Exact original caller names/order and arity.");
  check(row.file+":telescope",p.telescope.replace(row.endpoint,oldName)===old.telescope,"Only endpoint name changed.");
  check(row.file+":full_header",row.whole_header===p.wholeHeader&&row.caller_telescope===p.telescope,"Complete interface manifest agrees.");
  check(row.file+":balanced",balanced(current),"Balanced concrete source delimiters.");
  check(row.file+":one_declaration",[...current.matchAll(/^theorem /gm)].length===1,"No extra source premise or helper declaration.");
  check(row.file+":no_unchecked_terms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(current),"No sorry/admit/new axiom/unsafe/native_decide token.");
  check(row.file+":retained_prefix_suffix",selected.prefix===oldSelected.prefix&&selected.suffix===oldSelected.suffix,"Every earlier conclusion and guard stays exact.");
  check(row.file+":old_selected_body",selected.body===prior.groups[2].after&&prior.groups[2].before===oldSelected.body&&row.same_selected_exit_old_body===oldSelected.body,"Whole old selected exit body is retained as one left conjunct.");
  let recovered=current,forward=parent;
  try{for(const g of [...prior.groups].reverse())recovered=replaceOnce(recovered,g.after,g.before);for(const g of prior.groups)forward=replaceOnce(forward,g.before,g.after);}
  catch(e){recovered="INVERSE_FAILURE";forward=String(e);}
  check(row.file+":whole_inverse",recovered===parent&&forward===current,"All four exact change groups recover the complete parent file.");
  const tags=row.literal?["literal_q1","literal_q2"]:["source_q1","source_q2"];
  const one=A.source_and_literal_appendix_templates[tags[0]].trim().replace(/\bi\b/g,"exit");
  const two=A.source_and_literal_appendix_templates[tags[1]].trim().replace(/\bi\b/g,"exit");
  const added="(U (exit+1)=1 → carry U (L-(exit+2))=1 →\n        ("+one+") ∧\n        ("+two+"))";
  check(row.file+":supplier_result_templates",row.added_selected_exit_conclusion===added&&selected.body===" ("+oldSelected.body+") ∧\n      "+added,"Only exact supplier result templates were instantiated at exit.");
  const queries=[...current.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check(row.file+":queries",queries.length===(row.literal?2:1)&&queries.at(-1)===row.endpoint,"Every source/literal axiom query is explicit.");
  if(row.literal){
   check(row.file+":expanded_new_predicates",!/\b(Matched|UpperMismatch|UpperZeroTFrame|UpperZeroTBoundedReturn)\b/.test(added),"New literal conclusion has no unexpanded named return predicate.");
   check(row.file+":own_import",same(imports(current),[row.module.slice(0,-5)]),"Literal audit imports the exact new source module.");
   const source=I.find(s=>!s.literal&&s.arity===row.arity);
   check(row.file+":direct_exact_application",p.proofAndTail.includes("  exact P196.Research."+source.module+"."+source.endpoint+"\n"),"Full literal statement applies the new source endpoint.");
  }else{
   check(row.file+":single_parent_application",p.proofAndTail.split(row.arity===31?A.parent_calls.generic:A.parent_calls.actual).length===2,"Same parent endpoint invoked once.");
   check(row.file+":same_j_exit",p.proofAndTail.includes("obtain ⟨j,prior,exits⟩")&&p.proofAndTail.includes("obtain ⟨exit,oldData⟩ := exits phaseB exitFourteen nextFourteen")&&p.proofAndTail.includes("refine ⟨exit,oldData,?_⟩"),"Same selected j and exit; retained oldData returned whole.");
   check(row.file+":projection_without_consumption",p.proofAndTail.includes("have data := oldData.1.1")&&!p.proofAndTail.includes("obtain ⟨exit,data,oldSuccessor⟩"),"No consumed data local is reused.");
   check(row.file+":future_at_same_exit",p.proofAndTail.includes("data.2.2.2.2.2.2.1 exit data.1 (Nat.le_refl exit)")&&p.proofAndTail.includes("selected.1.2.2"),"Existing inclusive interval supplies the exact future state.");
   for(const call of A.supplier_calls){
    const normalized=p.proofAndTail.replace(/\s+/g," "),expected=call.endpoint+" "+A.argument_tokens.join(" ");
    check(row.file+":"+call.endpoint.split(".").at(-1),normalized.includes(expected)&&A.argument_tokens.length===call.arity,"Exact26 arguments, SAME witnesses and hOne/hHigh; Q remains a conclusion guard.");
   }
   const expectedImports=row.arity===31?["OneEightLow111OneUpperEntryFull","OneEightLow111OneTwoBoundedReturn"]:["SeventeenOneU26OneLow111OneUpperEntry","OneEightLow111OneSmallReturnFull"];
   check(row.file+":imports",same(imports(current),expectedImports),"Source import edges are explicit.");
   if(row.arity===50){
    const a=old.proofAndTail.indexOf("  have head :="),b=old.proofAndTail.indexOf("  intro phaseB",a);
    const head=old.proofAndTail.slice(a,b);
    check(row.file+":head_derivation",a>=0&&b>a&&p.proofAndTail.includes(head),"P0=10 is derived by the byte-identical parent proof.");
    check(row.file+":all_actual_guards",p.proofAndTail.includes("intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40")&&p.proofAndTail.includes("intro q4215 q4415 u4 q483 q4910"),"All original12+5 guards remain.");
   }
  }
 }
 const parentPeer=J("reference/ParentPeer/INDEPENDENT_SOURCE_REVIEW.json");
 for(const row of parentPeer.candidate.files){const file="reference/Parent/"+row.file.split("/").at(-1);check("parent_peer:"+file,F[file]&&H.pin(F[file]).sha256===row.sha256,"Reused genuine parent authority binds the complete original body.");}
 const q1Peer=J("reference/Q1Peer/INDEPENDENT_SOURCE_REVIEW.json"),q2Peer=J("reference/Q2Peer/INDEPENDENT_SOURCE_REVIEW.json");
 for(const [tag,peer,prefix,files] of [
 ["q1",q1Peer.candidate,"reference/Q1/",["OneEightLow111OneImmediateReturn.lean","OneEightLow111OneImmediateReturnAudit.lean"]],
 ["q2",q2Peer,"reference/Q2/",["OneEightLow111OneTwoBoundedReturn.lean","OneEightLow111OneTwoBoundedReturnAudit.lean"]]]){
  check(tag+":peer_source",H.pin(F[prefix+files[0]]).sha256===peer.source.sha256,"Exact reviewed source body reused.");
  check(tag+":peer_audit",H.pin(F[prefix+files[1]]).sha256===peer.audit.sha256,"Exact reviewed complete literal audit reused.");
 }
 const q2rb=J("reference/Q2Peer/SOURCE_READBACK.json");
 check("q2_peer_whole_readback",same(H.pin(F["reference/Q2Peer/INDEPENDENT_SOURCE_REVIEW.json"]),q2rb.files["INDEPENDENT_SOURCE_REVIEW.json"]),"Full immutable Root peer main matches its readback.");
 check("source_only_scope",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_acceptance===false&&scope.new_native===0&&scope.old_suites_rerun===0,"No source/native acceptance inferred.");
 check("no_added_caller",scope.caller_premises_added===0&&scope.actual_original_guards.outer===12&&scope.actual_original_guards.nested===5,"Exact original boundary retained.");
 check("q4_unmodified",scope.unchanged_alternatives.includes("Q4 is not eliminated or strengthened"),"Q4 remains outside this composition.");
 const failed=records.filter(x=>!x.pass);
 return {schema:"p196-cap-current-same-exit-source-data-v1",status:failed.length?"FAIL_CURRENT_SOURCE_DATA":"PASS_CURRENT_SOURCE_DATA_ONLY",passed:records.length-failed.length,failed:failed.length,records,manual_author_findings:A.author_proof_findings.length,source_only:true,native_runs:0,old_suite_runs:0,new_object:null};
}
