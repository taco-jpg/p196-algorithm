function focusActualD1FollowingDonor437(I,U){
 const checks=[],errors=[],ob=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const rec=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.computed_git_blob===b.computed_git_blob;
 const norm=s=>s.replace(/\s+/g,"");
 function comments(s){let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.startsWith("/-",i)){depth++;i+=2;}else if(s.startsWith("-/",i)){depth--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}}else if(s.startsWith("/-",i)){depth=1;i+=2;}else if(s.startsWith("--",i)){const q=s.indexOf("\n",i);if(q<0)break;i=q;}else out+=s[i++];}if(depth)throw Error("unterminated comment");return out;}
 try{
  for(const key of ["first_checker","corrected_checker","first_result","correction","source","parent_source","donor_source","parser","lexical"]){const w=I[key],record=U.rawIdentity(U.utf8Encode(w.body,33554432));ob("whole."+key,rec(record,w.record));}
  const first=JSON.parse(I.first_result.body),C=JSON.parse(I.correction.body);
  ob("first.exact_outcome",first.count===510&&first.passed===509&&first.failures.length===1&&first.failures[0].id==="literal_template.ERROR"&&first.errors[0].error==="Error: missing scalar_actual_guard_twenty");
  ob("unchanged.input",I.first_input.computed_git_blob==="89184b5b3a0a28d45ba476dfdae5a95b8e3f8f4e");
  ob("unchanged.selected",I.source.record.computed_git_blob==="9ba865fca86a9d633ceef92081834a5e289f704a"&&I.audit_record.computed_git_blob==="7e5466b1b58aa9982482dbb377ad27f98aac6e7c");
  ob("donor.exact",I.donor_source.record.computed_git_blob==="94a3e81e4d76f6873733ebab9cd6198ef71a37f1"&&I.parent_source.record.computed_git_blob==="773831035ca289ce723d349bc890066e84a3fdaf");
  const pair=C.pairs[0],stage=pair.stages[0],span=stage.spans[0],before=I.first_checker.body,after=I.corrected_checker.body;
  ob("delta.counts",C.counts.pairs===1&&C.counts.stages===1&&C.counts.positions===1&&C.pool.length===2&&stage.spans.length===1);
  ob("delta.forward",before.slice(span.position,span.position+span.remove.length)===span.remove&&before.slice(0,span.position)+span.insert+before.slice(span.position+span.remove.length)===after);
  ob("delta.inverse",after.slice(span.position,span.position+span.insert.length)===span.insert&&after.slice(0,span.position)+span.remove+after.slice(span.position+span.insert.length)===before);
  ob("delta.only_helper_donor",span.insert.includes('name==="scalar_actual_guard_twenty"?"actual_second_source":"actual_parent_source"')&&!span.remove.includes('"actual_second_source"'));
  const P=Function(I.parser.body+";return declaration;")(),X=Function(I.lexical.body+";return q14ThreeLexical437;")()();
  const current=P(comments(I.source.body),"scalar_actual_guard_twenty"),donor=P(comments(I.donor_source.body),"scalar_actual_guard_twenty");
  const pending=["helper.scalar_actual_guard_twenty.type","helper.scalar_actual_guard_twenty.proof","helper.scalar_actual_guard_twenty.whole_literal","parent.call15","parent.pair.retained"];
  ob("pending.not_previously_executed",pending.every(id=>!first.checks.some(x=>x.id===id)));
  ob("helper.scalar_actual_guard_twenty.type",current.type===donor.type);
  ob("helper.scalar_actual_guard_twenty.proof",current.proof===donor.proof);
  ob("helper.scalar_actual_guard_twenty.whole_literal",I.source.body.includes(I.helper_declaration)&&I.donor_source.body.includes(I.helper_declaration));
  const selected=P(I.source.body,I.endpoint);
  ob("parent.call15",JSON.stringify(X.call(selected.proof,I.parent_module+"."+I.parent_endpoint,"refine ⟨hWholeActual, ?_⟩"))===JSON.stringify(["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional"]));
  ob("parent.pair.retained",selected.proof.includes("refine ⟨hWholeActual, ?_⟩"));
  ob("no.whole_replay",C.corrected_full_invocations===0&&C.whole_main_replays===0&&C.selected_source_changes===0&&Object.values(I.operations_at_freeze).every(x=>x===0));
 }catch(e){errors.push(String(e?.stack??e));ob("focused.ERROR",false,String(e));}
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-independent437-actual13-d1-following-focused-donor-result-v1",status:failures.length?"FAIL_FOCUSED_SOURCE_NATIVE_UNRUN":"PASS_FOCUSED_SOURCE_NATIVE_UNRUN",count:checks.length,passed:checks.length-failures.length,checks,failures,errors,resolved_section_error:"literal_template.ERROR",completed_original_ids:["helper.scalar_actual_guard_twenty.type","helper.scalar_actual_guard_twenty.proof","helper.scalar_actual_guard_twenty.whole_literal","parent.call15","parent.pair.retained"],first_result:I.first_result.record,selected:{source:I.source.record,audit:I.audit_record},corrected_full_invocations:0,whole_main_replays:0,native_invocations:0};
}
