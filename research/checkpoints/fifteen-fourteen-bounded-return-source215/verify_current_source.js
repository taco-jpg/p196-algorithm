function verifyFifteenFourteenCurrent(f,H) {
 const checks=[];
 const ok=(id,pass,evidence)=>{checks.push({id,pass:!!pass,...(evidence===undefined?{}:{evidence})});};
 const norm=s=>s.replace(/\s+/g,"");
 const word=(s,a,b)=>s.replace(new RegExp("\\b"+a+"\\b","g"),b);
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 function declaration(s,name) {
  const head="theorem "+name,start=s.indexOf(head);if(start<0)throw Error("missing declaration "+name);
  let depth=0,colon=-1,eq=-1;
  for(let i=start+head.length;i<s.length;i++){const c=s[i];if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(depth===0&&c===":"&&s[i+1]!=="="&&colon<0)colon=i;if(depth===0&&s.slice(i,i+2)===":="){const line=s.slice(s.lastIndexOf("\n",i-1)+1,i).trim();if(/^let\s/.test(line))continue;eq=i;break;}}
  if(colon<0||eq<0)throw Error("bad declaration "+name);
  return {header:s.slice(start+head.length,colon).trim(),result:s.slice(colon+1,eq).trim(),body_start:eq+2};
 }
 function groups(header) {
  const out=[];let depth=0,start=-1;
  for(let i=0;i<header.length;i++){if("([{".includes(header[i])){if(depth===0)start=i;depth++;}else if(")]}".includes(header[i])){depth--;if(depth===0)out.push(header.slice(start+1,i));}}
  if(depth!==0)throw Error("binder balance");
  return out.map(g=>({names:g.slice(0,g.indexOf(":")).trim().split(/\s+/),type:g.slice(g.indexOf(":")+1).trim()}));
 }
 function span(s,kind,name) {
  const token=kind+" "+name,at=s.indexOf(token);if(at<0)throw Error("span absent "+token);
  const tail=s.slice(at+token.length);const m=/\n(?:private theorem|theorem|def|#check|#print|end )/.exec(tail);
  return s.slice(at,m?at+token.length+m.index:s.length).trim();
 }
 const defbody=(s,n)=>{const p=span(s,"def",n);return p.slice(p.indexOf(":=")+2).trim();};
 function unwrap(s){s=s.trim();while(s.startsWith("(")&&s.endsWith(")")){let d=0,whole=true;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
 function splitAnd(s){let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s[i]==="∧")return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("no outer conjunction");}
 const queries=s=>Array.from(s.matchAll(/^#(check|print axioms)\s+([A-Za-z0-9_.]+)/gm)).map(m=>({command:m[1],name:m[2]}));
 const imports=s=>Array.from(s.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)).map(m=>m[1]);
 const balanced=s=>{const stack=[];for(const c of strip(s)){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){const p=stack.pop();if(!p||"([{".indexOf(p)!==")]}".indexOf(c))return false;}}return stack.length===0;};
 const matched=(idx,base)=>"(P ("+idx+")="+base+"+9*carry P (W-("+idx+")) ∧ carry P (("+idx+")+1)=carry P (W-("+idx+")))";
 const upper=idx=>"(P ("+idx+")=9 ∧ carry P (("+idx+")+1)=0 ∧ carry P (W-("+idx+"))=1)";
 const lower=idx=>"(P ("+idx+")=9 ∧ carry P (("+idx+")+1)=1 ∧ carry P (W-("+idx+"))=0)";
 const coreName="same_fifteen_nine_next_fourteen_small_return",wrapperName="same_low111_one_q_four_fifteen_next_return_reduction";
 const core=declaration(f.core,coreName),ca=declaration(f.coreAudit,"literal_"+coreName);
 const wrap=declaration(f.wrapper,wrapperName),wa=declaration(f.wrapperAudit,"literal_"+wrapperName);
 const old=declaration(f.oldWrapper,"same_low111_one_q_four_fifteen_next_not_seven");
 const olda=declaration(f.oldWrapperAudit,"literal_same_low111_one_q_four_fifteen_next_not_seven");
 const e=defbody(f.core,"FifteenNineInlet"),fr=defbody(f.core,"UpperZeroNextFrame"),po=defbody(f.core,"UpperZeroMatchedPorts"),bo=defbody(f.core,"FifteenFourteenBoundedReturn");
 const ee=e.replace("Matched P W i 6",matched("i","6"));
 const ff=fr.replace("UpperMismatch P W i",upper("i"));
 const pp=po;
 const bb=bo.replace("UpperZeroNextFrame P U W L (i+1)","("+word(ff,"i","(i+1)")+")")
  .replace("Matched P W returnIndex returnBase",matched("returnIndex","returnBase"))
  .replace("UpperZeroMatchedPorts U L returnIndex returnBase","("+word(word(pp,"j","returnIndex"),"base","returnBase")+")")
  .replace("UpperZeroNextFrame P U W L s","("+word(ff,"i","s")+")");
 const cg=groups(core.header),wg=groups(wrap.header),cag=groups(ca.header),wag=groups(wa.header);
 const named=[["core",f.core],["core_audit",f.coreAudit],["wrapper",f.wrapper],["wrapper_audit",f.wrapperAudit]];
 for(const [name,s] of named) {
  ok(name+"_balanced",balanced(s));
  ok(name+"_one_public_theorem",(s.match(/^theorem /gm)||[]).length===1);
  ok(name+"_no_untrusted_proof_escape",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(strip(s)));
  ok(name+"_autoimplicit_false",s.includes("set_option autoImplicit false"));
  ok(name+"_no_linter_suppression",!/set_option\s+linter\.[^\s]+\s+false/.test(s));
 }
 ok("core_arity26",cg.flatMap(g=>g.names).length===26);
 ok("core_literal_arity26",cag.flatMap(g=>g.names).length===26);
 ok("wrapper_arity26",wg.flatMap(g=>g.names).length===26);
 ok("wrapper_literal_arity26",wag.flatMap(g=>g.names).length===26);
 ok("core_exact_import",JSON.stringify(imports(f.core))===JSON.stringify(["OneEightLow111LowerReturn"]));
 ok("wrapper_exact_imports",JSON.stringify(imports(f.wrapper))===JSON.stringify(["OneEightLow111Q4FifteenSevenExclusion","OneEightLow111FifteenNineRepeatLower","OneEightLow111FifteenFourteenBoundedReturn"]));
 ok("core_audit_exact_import",JSON.stringify(imports(f.coreAudit))===JSON.stringify(["OneEightLow111FifteenFourteenBoundedReturn"]));
 ok("wrapper_audit_exact_import",JSON.stringify(imports(f.wrapperAudit))===JSON.stringify(["OneEightLow111Q4FifteenNextReturnReduction"]));
 for(const [name,body] of [["entry",e],["frame",fr],["ports",po],["bounded",bo]])ok("source_bound_definition_"+name,body===f.expansions.definition_bodies[name]);
 for(const [name,body] of [["entry",ee],["frame",ff],["ports",pp],["bounded",bb]])ok("derived_literal_definition_"+name,body===f.expansions[name]);
 ok("core_literal_complete_header",ca.header===core.header.replace("(entry : FifteenNineInlet P U W L i)","(entry : ("+ee+"))"));
 ok("core_literal_complete_result",ca.result===bb);
 ok("core_result_exact_state",core.result==="FifteenFourteenBoundedReturn P U W L i");
 ok("wrapper_source_exact_old_header",wrap.header===old.header);
 ok("wrapper_audit_exact_old_header",wa.header===olda.header);
 const ws=splitAnd(wrap.result),was=splitAnd(wa.result);
 ok("whole_source_parent_retained",unwrap(ws[0])===old.result);
 ok("whole_literal_parent_retained",unwrap(was[0])===olda.result);
 ok("whole_literal_parent_snapshot",f.wrapperExpansion.old_parent_literal===olda.result);
 const oldDef=defbody(f.oldWrapper,"Q4FifteenSevenExcludedFirstReturn"),newDef=defbody(f.wrapper,"Q4FifteenReducedFirstReturn");
 ok("selected_old_body_source_bound",f.wrapperDefinition.oldBody===oldDef);
 ok("selected_body_is_old_plus_appendix",norm(newDef)===norm(oldDef+" ∧ "+f.wrapperDefinition.appended));
 ok("same_single_selected_witness_application",(f.wrapper.match(/:= previous\.2 qFour/g)||[]).length===1);
 ok("same_selected_witness_rebuilt",f.wrapper.includes("refine ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,\n    profiles,ports,notSeven,?_⟩"));
 ok("entry_is_exact_repaired207_entry",e===defbody(f.repaired207,"FifteenNineEntry"));
 ok("whole_wrapper_literal_snapshot",wa.result===f.wrapperExpansion.full_result);
 const rpt=defbody(f.repaired207,"FifteenNineRepeatedFrame").replace("Matched P W i 9",matched("i","9"));
 let lr=defbody(f.lowerReturn,"LowerHeadTenReturn");
 lr=word(word(lr,"finish","lowerExitIndex"),"base","lowerExitBase");
 lr=lr.replace("Matched P W lowerExitIndex lowerExitBase",matched("lowerExitIndex","lowerExitBase")).replace("LowerMismatch P W s",lower("s"));
 ok("repeated_frame_template_source_bound",rpt===f.wrapperExpansion.repeated_template);
 ok("finite_lower_template_capture_avoiding",lr===f.wrapperExpansion.lower_return_template);
 ok("lower_alpha_names_explicit",JSON.stringify(f.wrapperExpansion.alpha_renames)===JSON.stringify({finish:"lowerExitIndex",base:"lowerExitBase"}));
 let appended=f.wrapperDefinition.appended
  .replace("FifteenNineRepeatedFrame P U W L (finish+3)","("+word(rpt,"i","(finish+3)")+")")
  .replace("LowerMismatch P W (finish+4)",lower("finish+4"))
  .replace("LowerHeadTenReturn P U W (finish+4)","("+word(lr,"k","(finish+4)")+")")
  .replace("FifteenFourteenBoundedReturn P U W L (finish+2)","("+word(bb,"i","(finish+2)")+")");
 ok("whole_new_literal_appendix_source_derived",appended===f.wrapperExpansion.appended_literal);
 ok("no_opaque_new_state_in_core_literal",!/\b(?:FifteenNineInlet|UpperZeroNextFrame|UpperZeroMatchedPorts|FifteenFourteenBoundedReturn|Matched|UpperMismatch)\b/.test(ca.header+" "+ca.result));
 ok("no_opaque_state_in_wrapper_literal",!/\b(?:FutureBoundary|OneEightLow111ExitPorts|Q4FifteenReducedFirstReturn|Q4FifteenSevenExcludedFirstReturn|Q4NineNextPorts|Q4ReturnProfiles|UpperHighTRQFrame|LowerHeadTenReturn|FifteenNineRepeatedFrame|FifteenFourteenBoundedReturn|Matched|LowerMismatch|UpperMismatch)\b/.test(wa.header+" "+wa.result));
 for(const name of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"])ok("core_exact_copied_"+name,span(f.core,"private theorem",name)===span(f.oldCore,"private theorem",name));
 ok("core_exact_copied_row_grow",span(f.core,"private theorem","row_grow")===span(f.future17,"private theorem","row_grow"));
 for(const name of ["row_bit","initial_fifteen_nine_scalar"])ok("wrapper_exact_copied_"+name,span(f.wrapper,"private theorem",name)===span(f.oldWrapper,"private theorem",name));
 ok("core_full_application26",f.coreAudit.includes(coreName+"\n    "+cg.flatMap(g=>g.names).join(" ")));
 ok("wrapper_full_application26",f.wrapperAudit.includes(wrapperName+"\n    "+wg.flatMap(g=>g.names).join(" ")));
 const qspec=[
 ["core",f.core,coreName],["core_audit",f.coreAudit,"literal_"+coreName],
 ["wrapper",f.wrapper,wrapperName],["wrapper_audit",f.wrapperAudit,"literal_"+wrapperName]];
 for(const [label,s,name] of qspec)ok(label+"_ordered_queries",JSON.stringify(queries(s))===JSON.stringify([{command:"check",name},{command:"print axioms",name}]));
 ok("endpoint_all_three_bases",bo.includes("(returnBase=1 ∨ returnBase=2 ∨ returnBase=5)"));
 ok("endpoint_one_or_two_steps",bo.includes("(returnIndex=i+2 ∨ returnIndex=i+3)"));
 ok("whole_intermediate_upper_frame",bo.includes("(∀ s,i+1≤s → s<returnIndex → UpperZeroNextFrame P U W L s)"));
 ok("delayed_full_physical_nine_row",bo.includes("returnIndex=i+3 → U (i+2)=9 ∧ T (i+2)=9 ∧\n        R (i+2)=9 ∧ Q (i+2)=18"));
 ok("base_five_modulo_wrap_retained",po.includes("base=5 → T j=9 ∧ R j=9 ∧ Q j=18"));
 ok("private_binder_hygiene_exact_inverse",f.core.replace("(_bBit : b≤1) (_cBit : c≤1)","(bBit : b≤1) (cBit : c≤1)")===f.initialCore);
 ok("current_initial_audit_unchanged",H.fingerprint(f.coreAudit).git_blob_sha1==="bffeb1f4c933031239959071b1389464a29d81ee");
 ok("same_q9_supplier_applied",f.wrapper.includes("have result := same_fifteen_nine_repeat_finite_lower_return"));
 ok("same_q14_supplier_applied",f.wrapper.includes("have result := same_fifteen_nine_next_fourteen_small_return"));
 ok("no_new_caller_room_premise",!cg.some(g=>g.names.includes("room"))&&!wg.some(g=>g.names.includes("room")));
 ok("core_only_three_internally_derived_room_steps",f.core.includes("room_after_nonhead P W i hP inside hP0 different")&&f.core.includes("P U W L k hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR frameK"));
 const identities=Object.fromEntries(named.map(([n,s])=>[n,H.fingerprint(s)]));
 return {schema:"p196-fifteen-fourteen-author-current-data-v1",status:"SOURCE_ONLY_UNCOMPILED",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,identities,interfaces:[
 {module:"OneEightLow111FifteenFourteenBoundedReturn",name:coreName,arity:26,header:core.header,result:core.result,literal_header:ca.header,literal_result:ca.result},
 {module:"OneEightLow111Q4FifteenNextReturnReduction",name:wrapperName,arity:26,header:wrap.header,result:wrap.result,literal_header:wa.header,literal_result:wa.result}
 ],query_inventory:Object.fromEntries(qspec.map(([n,s])=>[n,queries(s)])),qualification:"New source-bound DATA checks only. No Lean, controller, provider recompilation/replay, old author suite, or independent source approval."};
}
