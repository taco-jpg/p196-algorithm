function recoverQ14ThirdPrefix437(I,U){
 const checks=[],C=(name,pass,evidence)=>checks.push({name,pass:!!pass,...evidence===undefined?{}:{evidence}});
 try {
 const identity=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const w=I.whole;
 for(const[k,v]of Object.entries(w))C("whole-"+k,same(identity(v),v.record));
 for(const[k,v]of Object.entries(I.tools))C("tool-"+k,same(identity(v),v.record));
 C("complete-author-input",same(identity(I.author_input),I.author_input.record)&&I.author_input.record.computed_git_blob===I.expected.author_input_sha);
 const A=JSON.parse(I.author_input.body);
 for(const[sha,v]of Object.entries(A.pool))C("pool-"+sha,same(identity(v),v.record)&&v.record.computed_git_blob===sha);
 C("complete-author-pool",Object.keys(A.pool).length===I.expected.author_pool_count);
 for(const[k,sha]of Object.entries(A.refs))C("role-"+k,!!A.pool[sha]&&A.pool[sha].record.computed_git_blob===sha);
 const P=Function(I.tools.parser.body+";return parseDH16Declaration;")();
 const X=Function("return ("+I.tools.lexical.body+")")()();
 const norm=s=>X.strip(s).replace(/\s+/g,"");
 function canon(s){s=X.strip(s);for(const op of ["→","∨","∧"]){const ps=X.split(s,op);if(ps.length>1)return[op,...ps.map(canon)];}return norm(s);}
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const endpoint="three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_third";
 const module="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenThird";
 const parentEndpoint="three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_second";
 const parentModule="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenSecond";
 const d=P(w.source.body,endpoint),p=P(w.parent_source.body,parentEndpoint);
 const parts=X.split(d.result,"∧"),conditional=X.split(parts[1],"→"),profile=X.split(conditional.at(-1),"∧");
 C("selected-source",w.source.record.computed_git_blob==="73f5a5286b16f1c22512ed93dd8194b8c847064c");
 C("selected-audit",w.audit.record.computed_git_blob==="76a8c167267a6504774b2ae004b7d0e6a174351e");
 C("selected-parent-source",w.parent_source.record.computed_git_blob==="d5b90e198841783b909e94e69e35a58fd84c5836");
 C("selected-parent-audit",w.parent_audit.record.computed_git_blob==="072c056d73f6fd30ed831b2b584b2eaaf1cf9173");
 C("literal-original63",d.header===p.header&&d.args.length===63&&JSON.stringify(d.args)===JSON.stringify(I.expected.original_args));
 C("whole-parent-first",parts.length===2&&eq(parts[0],p.result));
 C("two-imports",JSON.stringify([...w.source.body.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify([parentModule,"P196.Direct196Nongrowth.GrowingLeadingColumns"]));
 C("namespace",w.source.body.includes("namespace "+module)&&w.source.body.includes("end "+module));
 const parentFq=parentModule+"."+parentEndpoint,ops=X.call(d.proof,parentFq,"refine");
 C("one-parent-call63",d.proof.split(parentFq).length===2&&ops.length===63);
 I.expected.original_args.forEach((x,i)=>C("parent-operand-"+(i+1),ops[i]===x));
 C("parent-result-retained",d.proof.includes("refine ⟨hWhole, ?_⟩"));
 C("six-returned-conditions",conditional.length===7);
 I.expected.conditions.forEach((x,i)=>C("returned-condition-"+(i+1),eq(conditional[i],x)));
 C("thirteen-result-groups",profile.length===13);
 I.expected.profiles.forEach((x,i)=>C("result-group-"+(i+1),eq(profile[i],x)));
 const rowParts=X.split(X.split(profile[1],"∧")[0],"∨");
 C("seven-correlated-rows",rowParts.length===7);
 I.expected.rows.forEach((r,i)=>C("row-"+(i+1),eq(rowParts[i],["d","u","r","q","s"].map((q,j)=>q+" (i+11)="+r[j]).join(" ∧ "))));
 const balances=X.split(profile[12],"∧");
 C("seven-returned-balances",balances.length===7);
 I.expected.balances.forEach((x,i)=>C("balance-"+(i+1),eq(balances[i],x)));
 const parentConditional=X.split(X.split(p.result,"∧")[1],"→");
 const parentProfile=X.split(parentConditional.at(-1),"∧");
 C("parent-fourteen-fields",parentProfile.length===14&&parentConditional.length===6);
 I.expected.parent_profile.forEach((x,i)=>C("parent-inlet-"+(i+1),eq(parentProfile[i],x)));
 C("parent-conditional-application",d.proof.includes("have hProfile := hWhole.2 hDT hRT hGuardT hQX hGuardZ"));
 C("parent-four-reflected-ports",d.proof.includes("rcases hBackZ with ⟨hBQZ,_hBSZ,_hBVZ,hBEZ⟩"));
 C("parent-ten-incoming-ports",d.proof.includes("rcases hNextPorts with ⟨hLDK,hBDK,hLUK,hBUK,hLRK,hBRK,hLQK,hLSK,hLVK,hLEK⟩"));
 const calls=[
 ["a",1,"ha","hK1"],["e",2,"he","hK2"],["d",3,"hd","hK3"],["u",3,"hu","hK3"],
 ["r",3,"hr","hK3"],["q",3,"hq","hK3"],["s",4,"hs","hK4"],["v",4,"hv","hK4"]
 ];
 for(const[q,width,adm,room]of calls)C("column-width-"+q,d.proof.includes("column_constraints "+q+" (L+"+width+") (i+11) "+adm+" "+room));
 for(const[q,width,adm,room,grow,map]of [
 ["d",3,"hd","hK3","hDNG","hDU"],["u",3,"hu","hK3","hUNG","hUR"],
 ["r",3,"hr","hK3","hRNG","hRQ"],["s",4,"hs","hK4","hSNG","hSV"]
 ])C("SAME-nongrowing-"+q,d.proof.includes("nongrowing_balance "+q+" (L+"+width+") (i+11) "+adm+" "+room+" "+grow)&&d.proof.includes("rw ["+map+" (i+11) "+room+"] at h"));
 for(const[q,width,adm,room,grow,map]of [
 ["a",1,"ha","hK1","hAG","hAE"],["e",2,"he","hK2","hEG","hED"],["q",3,"hq","hK3","hQG","hQS"]
 ])C("SAME-growing-"+q,d.proof.includes("growing_balance "+q+" (L+"+width+") (i+11) "+adm+" hKPos "+room+" "+grow)&&d.proof.includes("rw ["+map+" (i+11) "+room+"] at h"));
 const anchors=[
 ["both-A-phases","rcases hAZ with hLow | hHigh"],
 ["A-low-inlets","[hKPred,hLow.1,hLow.2.1,hLow.2.2,Nat.add_zero,Nat.add_assoc]"],
 ["A-high-inlets","[hKPred,hHigh.1,hHigh.2.1,hHigh.2.2,Nat.add_assoc]"],
 ["A-ordinary-lower","hAc.2.1 hAc.2.2.2.2.2.1 hAMap"],
 ["E-predecessor-inlets","[hKPred,hEZ,hLEK,hBEZ,Nat.add_assoc]"],
 ["E-full-column","[ScalarColumn,hLEK,Nat.add_assoc] using hEc"],
 ["D-U-next-bits","hDSmall.2.1 hDc.2.2.2.2.1 hUc.2.2.2.2.1 hDSmall.2.2 hUSmall.2.2"],
 ["R-current-reflection","[hBRK,Nat.mul_zero,Nat.zero_add,Nat.add_assoc]"],
 ["Q-predecessor-inlets","[hKPred,hQZ,hLQK,hBQZ,Nat.add_assoc]"],
 ["V-parent-bound","hBS hParentBound hVc.2.2.2.2.2.2.2.2"],
 ["guard-residue-positive-inlet","(by simpa only [hLSK] using hGuardK)"],
 ["guard-next-bound-inlets","(by simpa only [hLSK,hLVK] using hGuardK)"],
 ["S14-reflected-bound","hSc.2.2.2.1"],
 ["next-V-orientation","hVB.2.symm.trans hBV0"],
 ["leading-boundary","(congrArg a hLast).trans ((admissible_last a L ha).trans hLeading.2.1)"],
 ["strict-after-A-values","small_strict_room (i+11) L hKLe hKNe"],
 ["complete-profile-return","hRQK,hQSK,hSVK,hVPorts,hFourteen,hGuardTail"],
 ["complete-balance-return","⟨hAMap,hEMap,hDMap,hUMap,hRMap,hQMap,hSMap⟩"]
 ];
 for(const[n,s]of anchors)C("proof-"+n,d.proof.includes(s));
 const lead=P(w.leading_source.body,"three_growing_leading_columns");
 C("leading-source-pin",w.leading_source.record.computed_git_blob==="237a64501bdcf1c3d189ec0a4158da9113407360");
 C("leading-twelve",lead.args.length===12&&JSON.stringify(lead.args)===JSON.stringify(I.expected.leading_args));
 C("leading-A0-nine",eq(X.split(lead.result,"∧")[1],"a 0=9"));
 const leadFq="P196.Direct196Nongrowth.GrowingLeadingColumns.three_growing_leading_columns";
 const leadOps=X.call(d.proof,leadFq,"have hKNe");
 C("one-leading-call12",JSON.stringify(leadOps)===JSON.stringify(I.expected.leading_args)&&d.proof.split(leadFq).length===2);
 C("strict-room-no-circular-F-column",!d.proof.includes("column_constraints f")&&d.proof.indexOf("have hKStrict")>d.proof.indexOf("have hAValues"));
 const fc=JSON.parse(w.first_complete.body);
 C("first-source-literal",fc.source_body===w.source.body&&same(fc.selected.source,w.source.record));
 C("first-audit-literal",fc.audit_body===w.audit.body&&same(fc.selected.audit,w.audit.record));
 C("withdrawn-preliminary-preserved",fc.preparation.withdrawn_preliminary.selected_source_created===false&&fc.preparation.withdrawn_preliminary.source_comparisons===0&&fc.preparation.correction_event===13624);
 C("first-seven-rows",JSON.stringify(fc.preparation.withdrawn_preliminary.candidate_rows_D_U_R_Q_S)===JSON.stringify(I.expected.rows));
 C("eleven-literal-copies",fc.copied_declarations.length===11&&JSON.stringify(fc.copied_declarations.map(x=>x.name))===JSON.stringify(I.expected.copy_names));
 const findBody=sha=>Object.values(w).find(x=>x.record.computed_git_blob===sha)??A.pool[sha];
 for(const c of fc.copied_declarations){
  const declaration=P(w.source.body,c.name).declaration,donor=findBody(c.donor.computed_git_blob);
  C("copy-whole-"+c.name,declaration===c.body);
  C("copy-identity-"+c.name,same(identity({body:c.body}),c.record));
  C("copy-donor-"+c.name,!!donor&&P(donor.body,c.name).declaration===declaration);
 }
 C("twenty-two-new-helpers",fc.new_helpers.length===22&&I.helper_assessments.length===22&&JSON.stringify(fc.new_helpers.map(x=>x.name))===JSON.stringify(I.expected.new_helper_names));
 let maxNat=0;
 for(const h of I.helper_assessments){
  const hd=P(w.source.body,h.name),f=fc.new_helpers.find(x=>x.name===h.name);
  const nat=[...hd.header.matchAll(/\(([\w\s]+)\s*:\s*Nat\)/g)].flatMap(x=>x[1].trim().split(/\s+/));
  maxNat=Math.max(maxNat,nat.length);
  C("helper-whole-"+h.name,hd.declaration===h.declaration&&hd.declaration===f.body);
  C("helper-identity-"+h.name,same(identity({body:hd.declaration}),f.record));
  C("helper-Nat-"+h.name,nat.length<=5&&JSON.stringify(nat)===JSON.stringify(f.nat_arguments));
  C("helper-assessed-"+h.name,h.status==="NO_CONCRETE_SOURCE_BLOCKER"&&typeof h.assessment==="string"&&h.assessment.length>0);
 }
 C("maximum-five-Nat",maxNat===5);
 const guard=P(w.guard_source.body,"DoubleLowGuard");
 C("guard-source-pin",w.guard_source.record.computed_git_blob==="a10df83304707039c299ff7737d31a057e5f1749");
 C("literal-guard-definition",eq(guard.proof,I.expected.guard_definition));
 C("no-extra-caller-guard",!d.header.includes("i+10")&&!d.header.includes("i+11"));
 C("public-solver-zero",!/\b(omega|native_decide|aesop|simp_all|decide)\b/.test(d.proof));
 C("source-no-admission-shortcut",!/\b(sorry|admit|unsafe)\b/.test(w.source.body)&&!/^axiom /m.test(w.source.body));
 const auditChunks=w.audit.body.split(/^example\b/m),fq=module+"."+endpoint,audits=[];
 C("seven-imported-audits",auditChunks.length===8);
 C("audit-import",JSON.stringify([...w.audit.body.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify([module]));
 for(let i=0;i<7;i++){
  const ad=P("theorem audit"+i+auditChunks[i+1],"audit"+i),extra=I.expected.condition_names.slice(0,i);
  C("audit-arity-"+(63+i),JSON.stringify(ad.args)===JSON.stringify(I.expected.original_args.concat(extra))&&ad.args.length===63+i);
  C("audit-original-header-"+(63+i),ad.header.startsWith(d.header));
  C("audit-complete-type-"+(63+i),eq(ad.result,i===0?d.result:conditional.slice(i).join(" → ")));
  const call=fq+" "+I.expected.original_args.join(" "),expected=i===0?call:"("+call+").2 "+extra.join(" ");
  const actual=ad.proof.replace(/^by\s+exact\s+/,"");
  C("audit-exact-call-"+(63+i),norm(actual)===norm(expected));
  C("audit-one-selected-call-"+(63+i),ad.proof.split(fq).length===2);
  audits.push({arity:63+i,extra,complete_type:true});
 }
 C("one-full-axiom-query",[...w.audit.body.matchAll(/^#print axioms /gm)].length===1&&w.audit.body.includes("#print axioms "+fq));
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-r179-437-q14third-prefix-recovery-result-v1",status:failed.length?"FAIL_PREFIX_RECOVERY":"PASS_PREFIX_RECOVERY_SOURCE_ONLY",selected:{source:w.source.record,audit:w.audit.record},check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,prefix_boundary:"Before creation-inverse loop",manual_topics:I.manual_topics.length,helper_assessments:I.helper_assessments.length,max_new_Nat_values:maxNat,rows:I.expected.rows,audits,original_checker:"119234cac59d747113332fbfc97dd3a0a1caceb9",original_input:"ecd2d4bb23b4f88861958bbb8e74b2709b155228",first_error:"3ddef8670c0f0ddb1862144e6c93d5aa3038032b",prefix_recovery_invocations:1,first_prefix_passes_previously_recovered:false,operations:I.operations,native_result:null};
 } catch(error) {
  const failed=checks.filter(x=>!x.pass);
  return{schema:"p196-r179-437-q14third-prefix-recovery-error-v1",status:"ERROR_PREFIX_RECOVERY_PARTIAL_RETAINED",error:String(error),stack:String(error.stack??""),check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,operations:I.operations,native_result:null};
 }
}