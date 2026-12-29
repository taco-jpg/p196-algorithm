function verifyFifteenSixteenCurrent(f,H) {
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


 const coreName="same_fifteen_nine_next_sixteen_first_return",wrapperName="same_low111_one_q_four_fifteen_remaining_high_return";
 const core=declaration(f.core,coreName),ca=declaration(f.coreAudit,"literal_"+coreName);
 const wrap=declaration(f.wrapper,wrapperName),wa=declaration(f.wrapperAudit,"literal_"+wrapperName);
 const old=declaration(f.oldWrapper,"same_low111_one_q_four_fifteen_next_not_eighteen"),olda=declaration(f.oldWrapperAudit,"literal_same_low111_one_q_four_fifteen_next_not_eighteen");
 const old18=declaration(f.repaired207,"same_fifteen_nine_repeat_finite_lower_return");
 const cg=groups(core.header),cag=groups(ca.header),wg=groups(wrap.header),wag=groups(wa.header);
 const named=[["core",f.core],["core_audit",f.coreAudit],["wrapper",f.wrapper],["wrapper_audit",f.wrapperAudit]];
 const params={UpperLow110High01Frame:["P","U","W","L","i"],UpperLow110High01ExitPorts:["U","L","j","base"],UpperLow110High01ReturnAt:["P","U","W","L","k","finish","base"],FifteenSixteenFirstReturn:["P","U","W","L","i"]};
 const U=new Function(f.syntaxUtilities+"\nreturn {eraseScopedLiteralLets,leanTypeAST};")();
 const defs={},definitions={};
 const addDef=(name,args,s)=>{const raw=defbody(s,name);definitions[name]=raw;defs[name]={args,ast:U.leanTypeAST(U.eraseScopedLiteralLets(raw))};};
 for(const[name,args]of Object.entries(params)){addDef(name,args,f.core);ok("source_definition_bound_"+name,definitions[name]===f.expansion.raw[name]);}
 addDef("FifteenNineEntry",["P","U","W","L","i"],f.repaired207);
 addDef("Matched",["A","V","i","base"],f.nineMatched);
 addDef("LowerMismatch",["A","V","i"],f.ancestor);addDef("UpperMismatch",["A","V","i"],f.ancestor);
 addDef("HeadTenTransient",["P","W","i"],f.positive);addDef("HeadTenTransientStep",["P","U","W","i"],f.positive);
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

 for(const[name,s]of named){
  ok(name+"_balanced",balanced(s));ok(name+"_one_public",(s.match(/^theorem /gm)||[]).length===1);
  ok(name+"_no_proof_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(strip(s)));
  ok(name+"_autoimplicit_false",s.includes("set_option autoImplicit false"));
  ok(name+"_no_linter_disable",!/set_option\s+linter/.test(s));
 }
 ok("core18",cg.flatMap(g=>g.names).length===18);ok("literal18",cag.flatMap(g=>g.names).length===18);
 ok("wrapper26",wg.flatMap(g=>g.names).length===26);ok("wrapper_literal26",wag.flatMap(g=>g.names).length===26);
 ok("exact_original18_case16_only",core.header===old18.header.replace("(qRepeat : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9)","(qSixteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=16)"));
 ok("whole_original26_header",wrap.header===old.header);ok("whole_original26_literal_header",wa.header===olda.header);
 ok("core_accepted_imports",JSON.stringify(imports(f.core))===JSON.stringify(["HeadTenTransientReflectedCarries","OneEightLow111FifteenNineRepeatLower"]));
 ok("wrapper_pending_imports",JSON.stringify(imports(f.wrapper))===JSON.stringify(["OneEightLow111Q4FifteenEighteenExclusion","OneEightLow111FifteenSixteenFirstReturn"]));
 ok("core_audit_import",JSON.stringify(imports(f.coreAudit))===JSON.stringify(["OneEightLow111FifteenSixteenFirstReturn"]));
 ok("wrapper_audit_import",JSON.stringify(imports(f.wrapperAudit))===JSON.stringify(["OneEightLow111Q4FifteenRemainingHighReturn"]));
 for(let i=0;i<cg.length;i++){ok("core_names_"+i,cg[i].names.join("|")===cag[i].names.join("|"));ok("full_core_input_"+i,same(cg[i].type,cag[i].type));}
 ok("complete_core_conclusion",same(core.result,ca.result));
 for(const[name,args]of Object.entries(params))ok("complete_literal_definition_"+name,same(name+" "+args.join(" "),f.expansion.expanded[name]));
 ok("full_core_literal_snapshot",ca.result===f.expansion.expanded.FifteenSixteenFirstReturn);
 for(let i=0;i<wg.length;i++){ok("wrapper_ordered_names_"+i,wg[i].names.join("|")===wag[i].names.join("|"));ok("whole_literal_input_retained_"+i,wag[i].type===groups(olda.header)[i].type);}
 const ws=splitAnd(wrap.result),was=splitAnd(wa.result);
 ok("whole_source_parent",unwrap(ws[0])===old.result);ok("whole_literal_parent",unwrap(was[0])===olda.result);
 const oldDef=defbody(f.oldWrapper,"Q4FifteenNoEighteenFirstReturn"),newDef=defbody(f.wrapper,"Q4FifteenRemainingHighFirstReturn");
 ok("whole_old_selected_definition",oldDef===f.wrapperBuild.oldBody);
 ok("same_selected_definition_append",norm(newDef)===norm(oldDef+" ∧ "+f.wrapperBuild.appendix));
 ok("complete_new_appendix_expansion",same(f.wrapperBuild.appendix,f.wrapperBuild.appendedLiteral));
 function splitArrow(s){s=unwrap(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s[i]==="→")return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("No implication");}
 const oldSelected=unwrap(splitArrow(splitAnd(olda.result)[1])[1]),newSelected=unwrap(splitArrow(was[1])[1]);
 ok("previous_selected_literal",same(oldSelected,f.wrapperBuild.oldSelected));
 ok("current_selected_literal",same(newSelected,f.wrapperBuild.newSelected));
 ok("same_outer_inner_existential_scopes",same(newSelected,oldSelected+" ∧ "+f.wrapperBuild.appendedLiteral));
 ok("complete_wrapper_literal_snapshot",wa.result===f.wrapperBuild.full_result);
 ok("inner_finish_base_avoid_capture",f.wrapperBuild.appendedLiteral.includes("∃ runFinish runBase,"));
 ok("one_same_old_witness",(f.wrapper.match(/:= previous\.2 qFour/g)||[]).length===1);
 ok("all_parent_fields_retained",f.wrapper.includes("profiles,ports,notSeven,previousReturns,fifteenReturn,notEighteen,?_⟩"));
 ok("same_actual_inlet_proof",f.oldWrapper.includes(f.wrapperBuild.common)&&f.wrapper.includes(f.wrapperBuild.common));
 for(const n of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"])ok("accepted207_helper_"+n,span(f.core,"private theorem",n)===span(f.repaired207,"private theorem",n));
 for(const n of ["row_bit","initial_fifteen_nine_scalar"])ok("wrapper_helper_"+n,span(f.wrapper,"private theorem",n)===span(f.oldWrapper,"private theorem",n));
 ok("same_authored_upper_edge",span(f.core,"private theorem","upper_transient_edge")===span(f.q15Core,"private theorem","upper_transient_edge"));
 const qspec=[["core",f.core,coreName],["core_audit",f.coreAudit,"literal_"+coreName],["wrapper",f.wrapper,wrapperName],["wrapper_audit",f.wrapperAudit,"literal_"+wrapperName]];
 for(const[label,s,name]of qspec)ok(label+"_ordered_queries",JSON.stringify(queries(s))===JSON.stringify([{command:"check",name},{command:"print axioms",name}]));
 ok("all18_literal_args",f.coreAudit.includes(coreName+"\n    "+cg.flatMap(g=>g.names).join(" ")));
 ok("all26_literal_args",f.wrapperAudit.includes(wrapperName+"\n    "+wg.flatMap(g=>g.names).join(" ")));
 ok("accepted_transient_definition",definitions.HeadTenTransient===f.expansion.transientRaw);
 ok("accepted_all_five_edges",definitions.HeadTenTransientStep===f.expansion.stepRaw);
 ok("one_accepted_first_exit",(f.core.match(/have original := same_head_ten_transient_finite_positive_exit/g)||[]).length===1);
 ok("no_lower_finite_descent",!f.core.includes("same_lower_head_ten_finite_matched_return"));
 ok("one_path_transport_induction",(f.core.match(/induction s using Nat\.strongRecOn/g)||[]).length===1);
 ok("same_supplier_finish_base",f.core.includes("obtain ⟨finish,after,room,atExit,states,steps⟩ := original")&&f.core.includes("obtain ⟨base,positive,bounded,matched,kind⟩ := atExit"));
 ok("all_states_and_edges_kept",definitions.UpperLow110High01ReturnAt.includes("HeadTenTransient P W s")&&definitions.UpperLow110High01ReturnAt.includes("HeadTenTransientStep P U W s"));
 ok("no_fixed_actual_reflected_R_in_frame",!definitions.UpperLow110High01Frame.includes("carry R (L-"));
 ok("actual_reflected_R_row_equality",definitions.UpperLow110High01ReturnAt.includes("Q s=carry R (L-(s+1))"));
 ok("zero_R_cut_only_before_finish",definitions.UpperLow110High01ReturnAt.includes("(∀ s,k≤s → s<finish → carry R (L-(s+1))=0)"));
 ok("zero_Q_only_strict_interior",definitions.UpperLow110High01ReturnAt.includes("(∀ s,k<s → s<finish → Q s=0)"));
 ok("actual_terminal_cut_zero_split",definitions.UpperLow110High01ExitPorts.includes("(carry R (L-j)=0 → base≤7)"));
 ok("actual_terminal_cut_one_split",definitions.UpperLow110High01ExitPorts.includes("(carry R (L-j)=1 → 7≤base)"));
 ok("terminal_strict_room_derived",f.core.includes("room_after_nonhead P W (finish+1) hP room hP0 different")&&definitions.UpperLow110High01ReturnAt.endsWith("finish+2<W"));
 ok("matched_bases5through9",definitions.FifteenSixteenFirstReturn.includes("(base=5 ∨ base=6 ∨ base=7 ∨ base=8 ∨ base=9)"));
 ok("exact_initial_u16_t13_r8_q16",definitions.FifteenSixteenFirstReturn.includes("U (i+1)=16 ∧ T (i+1)=13 ∧ R (i+1)=8 ∧ Q (i+1)=16"));
 ok("initial_R_cut_zero",definitions.FifteenSixteenFirstReturn.includes("carry R (L-(i+2))=0"));
 const opaque=Object.keys(defs).concat(["Q4FifteenRemainingHighFirstReturn","Q4FifteenNoEighteenFirstReturn"]);
 ok("complete_core_literal_expanded",!new RegExp("\\b(?:"+opaque.join("|")+")\\b").test(ca.header+" "+ca.result));
 ok("complete_wrapper_new_predicates_expanded",!new RegExp("\\b(?:"+opaque.join("|")+")\\b").test(wa.header+" "+wa.result));
 ok("initial_assembly_exact_inverse",f.core.replace(f.assemblyHistory.after,f.assemblyHistory.before)===f.initialAssembly);
 return {schema:"p196-fifteen-sixteen-current-author-source-checks-v1",status:"SOURCE_ONLY_UNCOMPILED",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,identities:Object.fromEntries(named.map(([n,s])=>[n,H.fingerprint(s)])),
 interfaces:[{module:"OneEightLow111FifteenSixteenFirstReturn",name:coreName,arity:18,header:core.header,result:core.result,literal_header:ca.header,literal_result:ca.result},{module:"OneEightLow111Q4FifteenRemainingHighReturn",name:wrapperName,arity:26,header:wrap.header,result:wrap.result,literal_header:wa.header,literal_result:wa.result}],
 query_inventory:Object.fromEntries(qspec.map(([n,s])=>[n,queries(s)])),source_bound_definitions:definitions,qualification:"Current author DATA only; no Lean, controller, accepted provider stage, old suite or independent source approval."};
}

