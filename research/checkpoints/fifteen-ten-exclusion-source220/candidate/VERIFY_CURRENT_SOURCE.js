function verifyFifteenCurrentTen(f,H) {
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



 const coreName="same_matched_six_fifteen_current_ten_impossible",wrapperName="same_low111_one_q_four_fifteen_current_not_ten";
 const core=declaration(f.core,coreName),ca=declaration(f.coreAudit,"literal_"+coreName);
 const wrap=declaration(f.wrapper,wrapperName),wa=declaration(f.wrapperAudit,"literal_"+wrapperName);
 const old=declaration(f.oldWrapper,"same_low111_one_q_four_fifteen_remaining_high_return"),olda=declaration(f.oldWrapperAudit,"literal_same_low111_one_q_four_fifteen_remaining_high_return");
 const old18=declaration(f.repaired207,"same_fifteen_nine_repeat_finite_lower_return");
 const cg=groups(core.header),cag=groups(ca.header),wg=groups(wrap.header),wag=groups(wa.header);
 const named=[["core",f.core],["core_audit",f.coreAudit],["wrapper",f.wrapper],["wrapper_audit",f.wrapperAudit]];
 const U=new Function(f.syntaxUtilities+"\nreturn {eraseScopedLiteralLets,leanTypeAST};")();
 const defs={},definitions={};
 const addDef=(name,args,s)=>{const raw=defbody(s,name);definitions[name]=raw;defs[name]={args,ast:U.leanTypeAST(U.eraseScopedLiteralLets(raw))};};
 addDef("FifteenLow011Entry",["P","U","W","L","i"],f.core);
 addDef("Matched",["A","V","i","base"],f.nineMatched);
 let fresh=0;
 function expand(node,env={},stack=[]){
  if(node.atom!==undefined)return env[node.atom]??node;
  if(node.op==="∀"||node.op==="∃"){
   const inner={...env},bind=node.bind.map(n=>{const v="@currentTen_"+fresh++;inner[n]={atom:v};return v;});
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
 const oldg=groups(old18.header);
 ok("generic_common_16_arguments_exact",JSON.stringify(cg.slice(0,-2))===JSON.stringify(oldg.slice(0,-2)));
 ok("generic_broader_entry_explicit",cg.at(-2).type==="FifteenLow011Entry P U W L i");
 ok("generic_current_Q10_guard",cg.at(-1).type==="nextColumns (nextColumns (nextColumns U L) L) L i=10");
 ok("no_generic_current_Q9_or_future_premise",!/(?:FutureBoundary|FifteenNineEntry|qRepeat|qNine)/.test(core.header));
 ok("whole_original26_header",wrap.header===old.header);ok("whole_original26_literal_header",wa.header===olda.header);
 ok("core_sole_accepted_import",JSON.stringify(imports(f.core))===JSON.stringify(["HeadTenTransientReflectedCarries"]));
 ok("wrapper_pending_imports",JSON.stringify(imports(f.wrapper))===JSON.stringify(["OneEightLow111Q4FifteenRemainingHighReturn","OneEightLow111FifteenTenExclusion"]));
 ok("core_audit_import",JSON.stringify(imports(f.coreAudit))===JSON.stringify(["OneEightLow111FifteenTenExclusion"]));
 ok("wrapper_audit_import",JSON.stringify(imports(f.wrapperAudit))===JSON.stringify(["OneEightLow111Q4FifteenOuterRestriction"]));
 for(let i=0;i<cg.length;i++){ok("core_ordered_names_"+i,cg[i].names.join("|")===cag[i].names.join("|"));ok("full_core_input_"+i,same(cg[i].type,cag[i].type));}
 ok("full_core_conclusion",core.result==="False"&&ca.result==="False");
 ok("entry_definition_bound",definitions.FifteenLow011Entry===f.build.entryRaw);
 ok("entry_literal_complete",same("FifteenLow011Entry P U W L i",f.build.entryLiteral));
 for(let i=0;i<wg.length;i++){ok("wrapper_ordered_names_"+i,wg[i].names.join("|")===wag[i].names.join("|"));ok("whole_literal_input_retained_"+i,wag[i].type===groups(olda.header)[i].type);}
 const ws=splitAnd(wrap.result),was=splitAnd(wa.result);
 ok("whole_source_parent",unwrap(ws[0])===old.result);ok("whole_literal_parent",unwrap(was[0])===olda.result);
 const oldDef=defbody(f.oldWrapper,"Q4FifteenRemainingHighFirstReturn"),newDef=defbody(f.wrapper,"Q4FifteenCurrentRestrictedFirstReturn");
 ok("whole_old_selected_definition",oldDef===f.build.oldBody);
 ok("same_selected_definition_append",norm(newDef)===norm(oldDef+" ∧ "+f.build.appendix));
 ok("current_Q_not10_only_guard",norm(f.build.appendix)===norm("(base=9 → U (finish+2)=15 → nextColumns (nextColumns (nextColumns U L) L) L (finish+2)≠10)"));
 function splitArrow(s){s=unwrap(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s[i]==="→")return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("No implication");}
 const oldSelected=unwrap(splitArrow(splitAnd(olda.result)[1])[1]),newSelected=unwrap(splitArrow(was[1])[1]);
 ok("previous_selected_literal_exact",same(oldSelected,f.build.oldSelected));
 ok("current_selected_literal_exact",same(newSelected,f.build.newSelected));
 ok("same_finish_base_scopes",same(newSelected,oldSelected+" ∧ "+f.build.appendix));
 ok("full_source_result_snapshot",wrap.result===f.build.result);
 ok("full_literal_result_snapshot",wa.result===f.build.literalResult);
 ok("one_same_parent_witness",(f.wrapper.match(/previous\.2 qFour/g)||[]).length===1);
 ok("all_parent_fields_retained",f.wrapper.includes("profiles,ports,notSeven,previousReturns,fifteenReturn,notEighteen,sixteenReturn,?_⟩"));
 ok("same_old_ports_selected",(f.wrapper.match(/:= ports nine/g)||[]).length===1);
 ok("matched6_derived_from_U15",f.wrapper.includes("have baseSix : nextBase=6 := by omega"));
 ok("broader_entry_derived",f.wrapper.includes("⟨by omega,matchedSix,uFifteen,ul,tl,rl⟩"));
 ok("no_wrapper_scalar_copy",(f.wrapper.match(/^private theorem /gm)||[]).length===0);
 ok("public_call18_all_arguments",f.wrapper.includes(coreName+"\n    P U W L m hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qTen"));
 for(const n of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"])ok("accepted207_helper_"+n,span(f.core,"private theorem",n)===span(f.repaired207,"private theorem",n));
 const qspec=[["core",f.core,coreName],["core_audit",f.coreAudit,"literal_"+coreName],["wrapper",f.wrapper,wrapperName],["wrapper_audit",f.wrapperAudit,"literal_"+wrapperName]];
 for(const[label,s,name]of qspec)ok(label+"_ordered_queries",JSON.stringify(queries(s))===JSON.stringify([{command:"check",name},{command:"print axioms",name}]));
 ok("all18_literal_arguments",f.coreAudit.includes(coreName+"\n    "+cg.flatMap(g=>g.names).join(" ")));
 ok("all26_literal_arguments",f.wrapperAudit.includes(wrapperName+"\n    "+wg.flatMap(g=>g.names).join(" ")));
 ok("current_row_scalar_all_actual_bits",f.core.includes("t=11 ∧ r=4 ∧ a=1 ∧ b=1 ∧ c=1"));
 ok("next_scalar_actual_high111",f.core.includes("(uHigh : (u+a)/10=1) (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=1)"));
 ok("next_scalar_retains_modulo",f.core.includes("t=(u+1)%10+(u+a)%10")&&f.core.includes("r=(t+1)%10+(t+b)%10"));
 ok("room_derived_not_assumed",f.core.includes("room_after_nonhead P W i hP inside hP0 different"));
 ok("one_same_matched_phase",(f.core.match(/have phase := \(same_matched_ancestor_phase_step/g)||[]).length===1);
 ok("same_phase_bound_and_upper",f.core.includes("have phaseBound : U j≤16 ∧ (U j=16 → UpperMismatch P W j)"));
 ok("three_index_normalized_highs",["U","T","R"].every(n=>f.core.includes("change carry "+n+" (L-(i+1))=("+n+" j+"+({U:"a",T:"b",R:"c"}[n])+")/10 at step")));
 ok("accepted_reflected_zero_same_j",f.core.includes("P U W L j hP hU hLW hGrowP hPU hP0 jInside upper"));
 ok("accepted_reflected_header13",groups(declaration(f.reflected,"same_head_ten_upper_reflected_zero").header).flatMap(g=>g.names).length===13);
 ok("unused_scalar_output_marked",f.core.includes("⟨tEleven,_rFour,uh,th,rh⟩"));
 ok("no_unneeded_next_R_carry_proof",!f.core.includes("have jlR"));
 ok("literal_entry_opaque_free",!/\b(?:FifteenLow011Entry|Matched)\b/.test(ca.header+" "+ca.result));
 ok("literal_new_wrapper_predicates_expanded",!/\b(?:FifteenLow011Entry|Q4FifteenCurrentRestrictedFirstReturn|Q4FifteenRemainingHighFirstReturn)\b/.test(wa.header+" "+wa.result));
 return {schema:"p196-outer-fifteen-current-ten-author-data-v1",status:"SOURCE_ONLY_UNCOMPILED",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,identities:Object.fromEntries(named.map(([n,s])=>[n,H.fingerprint(s)])),
 interfaces:[{module:"OneEightLow111FifteenTenExclusion",name:coreName,arity:18,header:core.header,result:core.result,literal_header:ca.header,literal_result:ca.result},{module:"OneEightLow111Q4FifteenOuterRestriction",name:wrapperName,arity:26,header:wrap.header,result:wrap.result,literal_header:wa.header,literal_result:wa.result}],
 query_inventory:Object.fromEntries(qspec.map(([n,s])=>[n,queries(s)])),source_bound_definitions:definitions,qualification:"Current author DATA only; original26 caller unchanged, generic18 uses explicitly broader entry. No Lean, native, old suite or independent source acceptance."};
}
