function verifyFifteenFifteenCurrent(f,H) {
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

 const coreName="same_fifteen_nine_next_fifteen_small_return",wrapperName="same_low111_one_q_four_fifteen_high_return_reduction";
 const core=declaration(f.core,coreName),ca=declaration(f.coreAudit,"literal_"+coreName);
 const wrap=declaration(f.wrapper,wrapperName),wa=declaration(f.wrapperAudit,"literal_"+wrapperName);
 const old=declaration(f.oldWrapper,"same_low111_one_q_four_fifteen_next_return_reduction");
 const olda=declaration(f.oldWrapperAudit,"literal_same_low111_one_q_four_fifteen_next_return_reduction");
 const old18=declaration(f.repaired207,"same_fifteen_nine_repeat_finite_lower_return");
 const cg=groups(core.header),cag=groups(ca.header),wg=groups(wrap.header),wag=groups(wa.header);
 const named=[["core",f.core],["core_audit",f.coreAudit],["wrapper",f.wrapper],["wrapper_audit",f.wrapperAudit]];
 for(const [name,s]of named){
  ok(name+"_balanced",balanced(s));
  ok(name+"_one_public_theorem",(s.match(/^theorem /gm)||[]).length===1);
  ok(name+"_no_proof_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(strip(s)));
  ok(name+"_autoimplicit_false",s.includes("set_option autoImplicit false"));
  ok(name+"_no_linter_suppression",!/set_option\s+linter/.test(s));
 }
 ok("core_original18_arity",cg.flatMap(g=>g.names).length===18);
 ok("core_literal18_arity",cag.flatMap(g=>g.names).length===18);
 ok("wrapper_original26_arity",wg.flatMap(g=>g.names).length===26);
 ok("wrapper_literal26_arity",wag.flatMap(g=>g.names).length===26);
 ok("core_exact_accepted_imports",JSON.stringify(imports(f.core))===JSON.stringify(["HeadTenTransientReflectedCarries","OneEightLow111FifteenNineRepeatLower"]));
 ok("wrapper_exact_source_pending_imports",JSON.stringify(imports(f.wrapper))===JSON.stringify(["OneEightLow111Q4FifteenNextReturnReduction","OneEightLow111FifteenFifteenSmallReturn"]));
 ok("core_audit_exact_import",JSON.stringify(imports(f.coreAudit))===JSON.stringify(["OneEightLow111FifteenFifteenSmallReturn"]));
 ok("wrapper_audit_exact_import",JSON.stringify(imports(f.wrapperAudit))===JSON.stringify(["OneEightLow111Q4FifteenHighReturnReduction"]));
 const expectedHeader=old18.header.replace("(qRepeat : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9)","(qFifteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=15)");
 ok("core_header_exact_old18_with_only_q15_case",core.header===expectedHeader);
 ok("whole_wrapper_original26_header",wrap.header===old.header);
 ok("whole_wrapper_literal26_header",wa.header===olda.header);
 const params={
 UpperOneFrame:["P","U","W","L","i"],LowerOneFrame:["P","U","W","L","i"],
 UpperOneExitPorts:["U","L","j"],LowerOneExitPorts:["U","L","j"],
 UpperOneReturnAt:["P","U","W","L","k","exitIndex","exitBase"],
 LowerOneReturnAt:["P","U","W","L","k","exitIndex","exitBase"],
 FifteenFifteenSmallReturn:["P","U","W","L","i"]
 };
 const U=new Function(f.syntaxUtilities+"\nreturn {eraseScopedLiteralLets,leanTypeAST};")();
 const defs={},definitions={};
 const addDef=(name,args,s)=>{const raw=defbody(s,name);definitions[name]=raw;defs[name]={args,ast:U.leanTypeAST(U.eraseScopedLiteralLets(raw))};};
 for(const [name,args]of Object.entries(params)){
  addDef(name,args,f.core);
  ok("new_definition_source_bound_"+name,definitions[name]===f.expansion.raw[name]);
 }
 addDef("FifteenNineEntry",["P","U","W","L","i"],f.repaired207);
 addDef("Matched",["A","V","i","base"],f.nineMatched);
 addDef("LowerMismatch",["A","V","i"],f.ancestor);
 addDef("UpperMismatch",["A","V","i"],f.ancestor);
 addDef("HeadTenTransient",["P","W","i"],f.positive);
 addDef("HeadTenTransientStep",["P","U","W","i"],f.positive);
 ok("accepted207_entry_source_bound",definitions.FifteenNineEntry===f.expansion.entryRaw);
 ok("accepted_transient_definition_bound",definitions.HeadTenTransient===f.expansion.transientRaw);
 ok("all_five_accepted_step_edges_bound",definitions.HeadTenTransientStep===f.expansion.stepRaw);
 let fresh=0;
 function expand(node,env={},stack=[]){
  if(node.atom!==undefined)return env[node.atom]??node;
  if(node.op==="∀"||node.op==="∃"){
   const inner={...env},bind=node.bind.map(n=>{const v="@q15_"+fresh++;inner[n]={atom:v};return v;});
   return{op:node.op,bind,body:expand(node.body,inner,stack)};
  }
  if(node.op==="app"){
   const head=expand(node.head,env,stack),args=node.args.map(x=>expand(x,env,stack));
   if(head.atom&&defs[head.atom]){
    const key=head.atom,d=defs[key];
    if(args.length!==d.args.length||stack.includes(key))throw Error("Type expansion arity/cycle "+key);
    return expand(d.ast,Object.fromEntries(d.args.map((n,i)=>[n,args[i]])),[...stack,key]);
   }
   return head.op==="app"?{op:"app",head:head.head,args:[...head.args,...args]}:{op:"app",head,args};
  }
  if(node.arg)return{op:node.op,arg:expand(node.arg,env,stack)};
  return{op:node.op,left:expand(node.left,env,stack),right:expand(node.right,env,stack)};
 }
 function alpha(node,env={},depth=0){
  if(node.atom!==undefined)return{atom:env[node.atom]??node.atom};
  if(node.op==="∀"||node.op==="∃"){
   const inner={...env},bind=node.bind.map((n,i)=>{const v="$"+depth+"_"+i;inner[n]=v;return v;});
   return{op:node.op,bind,body:alpha(node.body,inner,depth+1)};
  }
  if(node.op==="app"){
   const head=alpha(node.head,env,depth),args=node.args.map(x=>alpha(x,env,depth));
   return head.op==="app"?{op:"app",head:head.head,args:[...head.args,...args]}:{op:"app",head,args};
  }
  if(node.arg)return{op:node.op,arg:alpha(node.arg,env,depth)};
  return{op:node.op,left:alpha(node.left,env,depth),right:alpha(node.right,env,depth)};
 }
 const ast=s=>alpha(expand(U.leanTypeAST(U.eraseScopedLiteralLets(s))));
 const same=(a,b)=>JSON.stringify(ast(a))===JSON.stringify(ast(b));
 for(let i=0;i<cg.length;i++){
  ok("core_literal_ordered_names_"+i,cg[i].names.join("|")===cag[i].names.join("|"));
  ok("core_literal_complete_input_"+i,same(cg[i].type,cag[i].type));
 }
 ok("core_literal_complete_conclusion",same(core.result,ca.result));
 ok("core_literal_derived_snapshot",ca.result===f.expansion.expanded.FifteenFifteenSmallReturn);
 for(const [name,args]of Object.entries(params))ok("complete_literal_definition_"+name,same(name+" "+args.join(" "),f.expansion.expanded[name]));
 const ws=splitAnd(wrap.result),was=splitAnd(wa.result);
 ok("complete_source_parent_retained",unwrap(ws[0])===old.result);
 ok("complete_literal_parent_retained",unwrap(was[0])===olda.result);
 ok("whole_literal_parent_snapshot_bound",f.wrapperExpansion.old_parent_literal===olda.result);
 const oldDef=defbody(f.oldWrapper,"Q4FifteenReducedFirstReturn"),newDef=defbody(f.wrapper,"Q4FifteenHighReducedFirstReturn");
 ok("whole_selected_parent_definition_bound",f.wrapperParts.oldBody===oldDef);
 ok("selected_same_witness_append_only",norm(newDef)===norm(oldDef+" ∧ "+f.wrapperParts.appendix));
 ok("new_appendix_full_literal_source_derived",same(f.wrapperParts.appendix,f.wrapperExpansion.appended_literal));
 function splitArrow(s){s=unwrap(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s[i]==="→")return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("No outer implication");}
 const oldSelected=unwrap(splitArrow(splitAnd(olda.result)[1])[1]);
 const newSelected=unwrap(splitArrow(was[1])[1]);
 ok("previous_selected_literal_whole_bound",same(oldSelected,f.wrapperExpansion.old_selected_literal));
 ok("new_selected_literal_whole_bound",same(newSelected,f.wrapperExpansion.new_selected_literal));
 ok("same_selected_literal_append_no_capture",same(newSelected,oldSelected+" ∧ "+f.wrapperExpansion.appended_literal));
 ok("whole_wrapper_literal_snapshot",wa.result===f.wrapperExpansion.full_result);
 ok("same_single_old_selected_witness",(f.wrapper.match(/:= previous\.2 qFour/g)||[]).length===1);
 ok("same_selected_tuple_retained",f.wrapper.includes("refine ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,\n    profiles,ports,notSeven,previousReturns,?_⟩"));
 const common=f.wrapperParts.common_parent_span;
 ok("old_actual_inlet_derivation_bound",f.oldWrapper.includes(common.before));
 ok("current_actual_inlet_derivation_bound",f.wrapper.includes(common.after));
 ok("only_unused_index_and_entry_alias_change",common.before.replace("  have indexAfter : m+2=finish+4 := by omega\n","").replace("FifteenNineInlet","FifteenNineEntry")===common.after);
 for(const name of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"])ok("exact_accepted207_private_helper_"+name,span(f.core,"private theorem",name)===span(f.repaired207,"private theorem",name));
 for(const name of ["row_bit","initial_fifteen_nine_scalar"])ok("exact_previous_wrapper_helper_"+name,span(f.wrapper,"private theorem",name)===span(f.oldWrapper,"private theorem",name));
 const qspec=[["core",f.core,coreName],["core_audit",f.coreAudit,"literal_"+coreName],["wrapper",f.wrapper,wrapperName],["wrapper_audit",f.wrapperAudit,"literal_"+wrapperName]];
 for(const [label,s,name]of qspec)ok(label+"_two_ordered_queries",JSON.stringify(queries(s))===JSON.stringify([{command:"check",name},{command:"print axioms",name}]));
 ok("full_core18_application",f.coreAudit.includes(coreName+"\n    "+cg.flatMap(g=>g.names).join(" ")));
 ok("full_wrapper26_application",f.wrapperAudit.includes(wrapperName+"\n    "+wg.flatMap(g=>g.names).join(" ")));
 const oldNames=["UpperOneFrame","LowerOneFrame","UpperOneExitPorts","LowerOneExitPorts","UpperOneReturnAt","LowerOneReturnAt","FifteenFifteenSmallReturn","FifteenNineEntry","Matched","UpperMismatch","LowerMismatch","HeadTenTransient","HeadTenTransientStep"];
 ok("core_literal_all_states_expanded",!new RegExp("\\b(?:"+oldNames.join("|")+")\\b").test(ca.header+" "+ca.result));
 ok("wrapper_literal_all_new_states_expanded",!new RegExp("\\b(?:"+oldNames.join("|")+"|Q4FifteenHighReducedFirstReturn|Q4FifteenReducedFirstReturn)\\b").test(wa.header+" "+wa.result));
 ok("upper_finite_supplier_once",(f.core.match(/\bhave original := same_head_ten_transient_finite_positive_exit/g)||[]).length===1);
 ok("lower_finite_supplier_once",(f.core.match(/\bhave original := same_lower_head_ten_finite_matched_return/g)||[]).length===1);
 ok("actual_lower_reflected_bit_supplier_once",(f.core.match(/\bsame_head_ten_lower_reflected_one\b/g)||[]).length===1);
 ok("only_two_saved_path_transport_inductions",(f.core.match(/induction s using Nat\.strongRecOn/g)||[]).length===2);
 ok("same_upper_finish_base_witness",f.core.includes("obtain ⟨exitIndex,after,room,atExit,states,steps⟩ := original")&&f.core.includes("obtain ⟨base,positive,bounded,matched,kind⟩ := atExit"));
 ok("same_lower_finish_base_witness_current",f.core.includes("obtain ⟨exitIndex,base,after,inside,bounded,matched,emission,run⟩ := original"));
 ok("same_original_upper_states_and_edges",definitions.UpperOneReturnAt.includes("(∀ s,k≤s → s≤exitIndex → HeadTenTransient P W s)")&&definitions.UpperOneReturnAt.includes("(∀ s,k≤s → s<exitIndex → HeadTenTransientStep P U W s)"));
 ok("same_original_lower_run",definitions.LowerOneReturnAt.includes("(∀ s,k≤s → s<exitIndex →\n      LowerMismatch P W s ∧ (k<s → U s=9))"));
 ok("upper_physical_frame_and_full_nine_rows",definitions.UpperOneReturnAt.includes("UpperOneFrame P U W L s")&&definitions.UpperOneReturnAt.includes("U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9"));
 ok("lower_physical_frame_and_full_nine_rows",definitions.LowerOneReturnAt.includes("LowerOneFrame P U W L s")&&definitions.LowerOneReturnAt.includes("U s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9"));
 ok("both_strict_terminal_rooms_retained",definitions.UpperOneReturnAt.endsWith("exitIndex+2<W")&&definitions.LowerOneReturnAt.endsWith("exitIndex+1<W"));
 ok("direct_matched_bases234",definitions.FifteenFifteenSmallReturn.includes("(upperBase=2 ∨ upperBase=3 ∨ upperBase=4)"));
 ok("base5_second_return_bases234",definitions.FifteenFifteenSmallReturn.includes("upperBase=5 ∧ LowerOneFrame P U W L (upperExit+2)")&&definitions.FifteenFifteenSmallReturn.includes("(lowerBase=2 ∨ lowerBase=3 ∨ lowerBase=4)"));
 ok("one_binder_repair_complete_inverse",f.core.replace(f.binderDelta.replacement.after,f.binderDelta.replacement.before)===f.initialCore);
 ok("one_binder_repair_exact_old_and_new_pins",H.fingerprint(f.initialCore).git_blob_sha1===f.binderDelta.before.git_blob_sha1&&H.fingerprint(f.core).git_blob_sha1===f.binderDelta.after.git_blob_sha1);
 for(const [label,s,pin]of [["core_audit",f.coreAudit,f.binderDelta.audit_unchanged],["wrapper_source",f.wrapper,f.binderDelta.wrapper_source_unchanged],["wrapper_audit",f.wrapperAudit,f.binderDelta.wrapper_audit_unchanged]])ok("repair_unchanged_"+label,H.fingerprint(s).git_blob_sha1===pin.git_blob_sha1);
 const beforeDecl=declaration(f.initialCore,coreName);
 ok("repair_public_header_and_result_exact",beforeDecl.header===core.header&&beforeDecl.result===core.result);
 const identities=Object.fromEntries(named.map(([n,s])=>[n,H.fingerprint(s)]));
 return{schema:"p196-fifteen-fifteen-author-current-source-checks-v1",status:"SOURCE_ONLY_UNCOMPILED",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,identities,interfaces:[
  {module:"OneEightLow111FifteenFifteenSmallReturn",name:coreName,arity:18,header:core.header,result:core.result,literal_header:ca.header,literal_result:ca.result},
  {module:"OneEightLow111Q4FifteenHighReturnReduction",name:wrapperName,arity:26,header:wrap.header,result:wrap.result,literal_header:wa.header,literal_result:wa.result}
 ],query_inventory:Object.fromEntries(qspec.map(([n,s])=>[n,queries(s)])),source_bound_definitions:definitions,qualification:"Current author DATA checks only. No Lean, controller, accepted provider rerun, old author suite or independent source approval."};
}
