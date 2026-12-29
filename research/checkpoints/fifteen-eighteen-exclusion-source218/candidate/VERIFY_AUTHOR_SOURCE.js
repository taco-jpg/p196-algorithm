function verifyFifteenEighteenCurrent(f,H) {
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

 const coreName="same_fifteen_nine_next_eighteen_impossible",wrapperName="same_low111_one_q_four_fifteen_next_not_eighteen";
 const core=declaration(f.core,coreName),ca=declaration(f.coreAudit,"literal_"+coreName);
 const wrap=declaration(f.wrapper,wrapperName),wa=declaration(f.wrapperAudit,"literal_"+wrapperName);
 const old=declaration(f.oldWrapper,"same_low111_one_q_four_fifteen_high_return_reduction");
 const olda=declaration(f.oldWrapperAudit,"literal_same_low111_one_q_four_fifteen_high_return_reduction");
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
 const expectedHeader=old18.header.replace("(qRepeat : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9)","(qEighteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=18)");
 ok("core_exact_original18_only_case_changed",core.header===expectedHeader);
 ok("whole_wrapper_original26_header",wrap.header===old.header);
 ok("whole_wrapper_literal26_header",wa.header===olda.header);
 ok("core_accepted_imports",JSON.stringify(imports(f.core))===JSON.stringify(["HeadTenTransientReflectedCarries","OneEightLow111FifteenNineRepeatLower"]));
 ok("wrapper_source_pending_imports",JSON.stringify(imports(f.wrapper))===JSON.stringify(["OneEightLow111Q4FifteenHighReturnReduction","OneEightLow111FifteenEighteenExclusion"]));
 ok("core_literal_import",JSON.stringify(imports(f.coreAudit))===JSON.stringify(["OneEightLow111FifteenEighteenExclusion"]));
 ok("wrapper_literal_import",JSON.stringify(imports(f.wrapperAudit))===JSON.stringify(["OneEightLow111Q4FifteenEighteenExclusion"]));
 const U=new Function(f.syntaxUtilities+"\nreturn {eraseScopedLiteralLets,leanTypeAST};")();
 const defs={},definitions={};
 const addDef=(name,args,s)=>{const raw=defbody(s,name);definitions[name]=raw;defs[name]={args,ast:U.leanTypeAST(U.eraseScopedLiteralLets(raw))};};
 addDef("FifteenNineEntry",["P","U","W","L","i"],f.repaired207);
 addDef("Matched",["A","V","i","base"],f.nineMatched);
 let fresh=0;
 function expand(node,env={},stack=[]){
  if(node.atom!==undefined)return env[node.atom]??node;
  if(node.op==="∀"||node.op==="∃"){
   const inner={...env},bind=node.bind.map(n=>{const v="@q18_"+fresh++;inner[n]={atom:v};return v;});
   return {op:node.op,bind,body:expand(node.body,inner,stack)};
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
 ok("core_literal_complete_conclusion",same(core.result,ca.result)&&core.result==="False");
 for(let i=0;i<wg.length;i++){
  ok("wrapper_original_ordered_names_"+i,wg[i].names.join("|")===wag[i].names.join("|"));
  ok("wrapper_literal_input_retains_parent_"+i,wag[i].type===groups(olda.header)[i].type);
 }
 const ws=splitAnd(wrap.result),was=splitAnd(wa.result);
 ok("whole_source_parent_retained",unwrap(ws[0])===old.result);
 ok("whole_literal_parent_retained",unwrap(was[0])===olda.result);
 const oldDef=defbody(f.oldWrapper,"Q4FifteenHighReducedFirstReturn");
 const newDef=defbody(f.wrapper,"Q4FifteenNoEighteenFirstReturn");
 ok("selected_parent_definition_complete",oldDef===f.build.oldBody);
 ok("selected_witness_append_only",norm(newDef)===norm(oldDef+" ∧ "+f.build.appendix));
 function splitArrow(s){s=unwrap(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s[i]==="→")return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("No outer implication");}
 const oldSelected=unwrap(splitArrow(splitAnd(olda.result)[1])[1]);
 const newSelected=unwrap(splitArrow(was[1])[1]);
 ok("prior_selected_literal_complete",same(oldSelected,f.build.oldSelected));
 ok("new_selected_append_inside_same_existential",same(newSelected,oldSelected+" ∧ "+f.build.appendix));
 ok("current_literal_snapshot_complete",wa.result===f.build.literalResult);
 ok("single_previous_selected_witness",(f.wrapper.match(/:= previous\.2 qFour/g)||[]).length===1);
 ok("old_selected_fields_not_consumed_before_reuse",f.wrapper.includes("refine ⟨previous,?_⟩")&&f.wrapper.includes("profiles,ports,notSeven,previousReturns,fifteenReturn,?_⟩"));
 const inletStart="  let n := finish+1";
 const inletEnd="    ⟨by omega,matchedSix,uFifteen,tEleven,rFour,ul,tl,rl,aOne,bOne,cZero⟩";
 const inlet=s=>s.slice(s.indexOf(inletStart),s.indexOf(inletEnd)+inletEnd.length);
 ok("entire_same_selected_inlet_derivation_exact",inlet(f.wrapper)===inlet(f.oldWrapper));
 for(const name of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"])ok("accepted207_exact_helper_"+name,span(f.core,"private theorem",name)===span(f.repaired207,"private theorem",name));
 for(const name of ["row_bit","initial_fifteen_nine_scalar"])ok("prior_wrapper_exact_helper_"+name,span(f.wrapper,"private theorem",name)===span(f.oldWrapper,"private theorem",name));
 const qspec=[["core",f.core,coreName],["core_audit",f.coreAudit,"literal_"+coreName],["wrapper",f.wrapper,wrapperName],["wrapper_audit",f.wrapperAudit,"literal_"+wrapperName]];
 for(const [label,s,name]of qspec)ok(label+"_two_ordered_queries",JSON.stringify(queries(s))===JSON.stringify([{command:"check",name},{command:"print axioms",name}]));
 ok("full_core18_application",f.coreAudit.includes(coreName+"\n    "+cg.flatMap(g=>g.names).join(" ")));
 ok("full_wrapper26_application",f.wrapperAudit.includes(wrapperName+"\n    "+wg.flatMap(g=>g.names).join(" ")));
 ok("wrapper_full_core18_application",f.wrapper.includes("P U W L m hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qEighteen"));
 ok("derived_room_no_new_width_premise",f.core.includes("have jInside : j<W := room_after_nonhead P W i hP inside hP0 different"));
 ok("same_actual_reflected_bit",f.core.includes("let a := carry U (L-(j+1))")&&f.core.includes("have aZero : a=0 :="));
 ok("same_upper_supplier13_arguments",f.core.includes("P U W L j hP hU hLW hGrowP hPU hP0 jInside upper"));
 ok("same_matched_supplier11_arguments",f.core.includes("same_matched_ancestor_phase_step P U W i 6 hP jInside\n    hGrowP hPU (by decide) matched"));
 ok("explicit_current_column_aliases",f.core.includes("change Q j=18 at qEighteen")&&f.core.includes("change (∃ base,base≤9 ∧ Matched P W j base ∧ U j=6+base)"));
 ok("explicit_wrapper_next_index",f.wrapper.includes("rw [← indexNext] at qEighteen\n  change Q (m+1)=18 at qEighteen"));
 ok("scalar_derives_upper_value_and_actual_one",span(f.core,"private theorem","eighteen_scalar").includes("u=16 ∧ a=1"));
 ok("actual_reflected_supplier_type_bound",declaration(f.reflected,"same_head_ten_upper_reflected_zero").result==="carry U (L-(i+1))=0");
 ok("scalar_modulo_kept",f.core.includes("Nat.mod_add_div (u+1) 10")&&f.core.includes("Nat.mod_add_div (t+1) 10")&&f.core.includes("rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rSumSmall] at qEighteen"));
 ok("core_literal_entry_matched_fully_expanded",!/\b(FifteenNineEntry|Matched)\b/.test(ca.header+" "+ca.result));
 const opaque=["Q4FifteenNoEighteenFirstReturn","Q4FifteenHighReducedFirstReturn","Q4FifteenReducedFirstReturn","FifteenFifteenSmallReturn","FifteenFourteenBoundedReturn","FifteenNineRepeatedFrame","LowerHeadTenReturn","Matched","LowerMismatch","UpperMismatch"];
 ok("wrapper_all_added_literal_predicates_expanded",!new RegExp("\\b(?:"+opaque.join("|")+")\\b").test(wa.header+" "+wa.result));
 ok("prefreeze_scope_repair_exact_inverse",f.wrapperAudit.replace(f.scopeDelta.after,f.scopeDelta.before)===f.initialWrapperAudit);
 ok("prefreeze_scope_pins",H.fingerprint(f.initialWrapperAudit).git_blob_sha1===f.scopeDelta.old.git_blob_sha1&&H.fingerprint(f.wrapperAudit).git_blob_sha1===f.scopeDelta.current.git_blob_sha1);
 const identities=Object.fromEntries(named.map(([n,s])=>[n,H.fingerprint(s)]));
 return {schema:"p196-fifteen-eighteen-current-author-checks-v1",status:"SOURCE_ONLY_UNCOMPILED",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,identities,
 interfaces:[
 {module:"OneEightLow111FifteenEighteenExclusion",name:coreName,arity:18,header:core.header,result:core.result,literal_header:ca.header,literal_result:ca.result},
 {module:"OneEightLow111Q4FifteenEighteenExclusion",name:wrapperName,arity:26,header:wrap.header,result:wrap.result,literal_header:wa.header,literal_result:wa.result}],
 query_inventory:Object.fromEntries(qspec.map(([n,s])=>[n,queries(s)])),source_bound_definitions:definitions,
 qualification:"New source-bound author DATA checks only; no Lean, controller, provider rerun, old suite or independent source review."};
}

