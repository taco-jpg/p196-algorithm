function verifyFifteenSixCurrent(f,H) {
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




 const coreNames=["same_matched_nine_low011_finite_high_exit","same_matched_six_fifteen_current_six_reduction"];
 const wrapperName="same_low111_one_q_four_fifteen_current_six_return";
 const wrap=declaration(f.wrapper,wrapperName),wa=declaration(f.wrapperAudit,"literal_"+wrapperName);
 const old=declaration(f.oldWrapper,"same_low111_one_q_four_fifteen_current_not_ten");
 const olda=declaration(f.oldWrapperAudit,"literal_same_low111_one_q_four_fifteen_current_not_ten");
 const named=[["core",f.core],["core_audit",f.coreAudit],["wrapper",f.wrapper],["wrapper_audit",f.wrapperAudit]];
 const params={
  FifteenLow011SixEntry:["P","U","W","L","i"],
  MatchedNineLow011Entry:["P","U","W","L","i"],
  MatchedNineLow011HighExit:["P","U","W","L","i"],
  MatchedNineLow010TripleNine:["P","U","W","L","i"],
  FifteenSixSuccessorReduction:["P","U","W","L","i"]
 };
 const priorParams={
  ZeroNineAlternatingFrame:["P","U","W","L","i"],
  ZeroNineAlternatingEdge:["P","W","i"],
  ZeroNineHighExit:["P","U","W","L","j"],
  ZeroNineFirstExit:["P","U","W","L","start"]
 };
 const U=new Function(f.syntaxUtilities+"\nreturn {eraseScopedLiteralLets,leanTypeAST};")();
 const defs={},definitions={};
 const addDef=(name,args,s)=>{const raw=defbody(s,name);definitions[name]=raw;defs[name]={args,ast:U.leanTypeAST(U.eraseScopedLiteralLets(raw))};};
 for(const[name,args]of Object.entries(params))addDef(name,args,f.core);
 for(const[name,args]of Object.entries(priorParams))addDef(name,args,f.zeroNine);
 addDef("Matched",["A","V","i","base"],f.nineMatched);
 for(const[name,raw]of Object.entries(definitions))ok("source_bound_definition_"+name,raw===f.expansion.raw[name]);
 let fresh=0;
 function expand(node,env={},stack=[]){
  if(node.atom!==undefined)return env[node.atom]??node;
  if(node.op==="∀"||node.op==="∃"){
   const inner={...env},bind=node.bind.map(n=>{const v="@q6_"+fresh++;inner[n]={atom:v};return v;});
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


 const interfaces=[];
 for(const[label,s]of named){
  ok(label+"_balanced",balanced(s));
  ok(label+"_public_count",(s.match(/^theorem /gm)||[]).length===(label.startsWith("core")?2:1));
  ok(label+"_no_proof_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(strip(s)));
  ok(label+"_autoimplicit_false",s.includes("set_option autoImplicit false"));
  ok(label+"_no_linter_disable",!/set_option\s+linter/.test(s));
 }
 ok("accepted208_only_core_import",JSON.stringify(imports(f.core))===JSON.stringify(["OneEightLow111ZeroNineFiniteRun"]));
 ok("wrapper_two_exact_imports",JSON.stringify(imports(f.wrapper))===JSON.stringify(["OneEightLow111Q4FifteenOuterRestriction","OneEightLow111FifteenSixReduction"]));
 ok("core_audit_single_import",JSON.stringify(imports(f.coreAudit))===JSON.stringify(["OneEightLow111FifteenSixReduction"]));
 ok("wrapper_audit_single_import",JSON.stringify(imports(f.wrapperAudit))===JSON.stringify(["OneEightLow111Q4FifteenCurrentSixReturn"]));
 const common=groups(f.common16),arities=[17,18];
 ok("retained_common16",common.flatMap(x=>x.names).length===16);
 for(let n=0;n<coreNames.length;n++){
  const name=coreNames[n],src=declaration(f.core,name),lit=declaration(f.coreAudit,"literal_"+name),sg=groups(src.header),lg=groups(lit.header);
  ok(name+"_source_arity",sg.flatMap(g=>g.names).length===arities[n]);
  ok(name+"_literal_arity",lg.flatMap(g=>g.names).length===arities[n]);
  ok(name+"_binder_group_count",sg.length===lg.length);
  for(let i=0;i<sg.length;i++){
   ok(name+"_ordered_binder_names_"+i,JSON.stringify(sg[i].names)===JSON.stringify(lg[i].names));
   ok(name+"_full_literal_input_"+i,same(sg[i].type,lg[i].type));
   if(i<common.length)ok(name+"_unchanged_common_input_"+i,norm(sg[i].type)===norm(common[i].type)&&JSON.stringify(sg[i].names)===JSON.stringify(common[i].names));
  }
  ok(name+"_complete_literal_result",same(src.result,lit.result));
  ok(name+"_all_ordered_provider_arguments",f.coreAudit.includes(name+"\n    "+sg.flatMap(g=>g.names).join(" ")));
  interfaces.push({module:"OneEightLow111FifteenSixReduction",name,arity:arities[n],header:src.header,result:src.result,literal_header:lit.header,literal_result:lit.result});
 }
 for(const[name,args]of Object.entries({...params,...priorParams,Matched:["A","V","i","base"]}))
  ok("full_definition_literal_expansion_"+name,same(name+" "+args.join(" "),f.expansion.expanded[name]));
 ok("same_broader_original_entry",definitions.FifteenLow011SixEntry===defbody(f.oldCore,"FifteenLow011Entry"));
 const wg=groups(wrap.header),wag=groups(wa.header),og=groups(olda.header);
 ok("original26_source_arity",wg.flatMap(g=>g.names).length===26);
 ok("original26_literal_arity",wag.flatMap(g=>g.names).length===26);
 ok("whole_original26_source_header",wrap.header===old.header);
 ok("whole_original26_literal_header",wa.header===olda.header);
 for(let i=0;i<wg.length;i++){
  ok("wrapper_ordered_names_"+i,JSON.stringify(wg[i].names)===JSON.stringify(wag[i].names));
  ok("whole_parent_literal_input_"+i,wag[i].type===og[i].type);
 }
 const ws=splitAnd(wrap.result),was=splitAnd(wa.result);
 ok("whole_source_parent_retained",unwrap(ws[0])===old.result);
 ok("whole_literal_parent_retained",unwrap(was[0])===olda.result);
 ok("whole_selected_parent_definition",defbody(f.oldWrapper,"Q4FifteenCurrentRestrictedFirstReturn")===f.wrapperBuild.oldBody);
 ok("same_selected_definition_append",norm(defbody(f.wrapper,"Q4FifteenCurrentSixFirstReturn"))===norm(f.wrapperBuild.oldBody+" ∧ "+f.wrapperBuild.appendix));
 ok("complete_new_appendix_literal",same(f.wrapperBuild.appendix,f.wrapperBuild.appendedLiteral));
 function splitArrow(s){s=unwrap(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s[i]==="→")return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("No implication");}
 const oldSelected=unwrap(splitArrow(splitAnd(olda.result)[1])[1]),newSelected=unwrap(splitArrow(was[1])[1]);
 ok("whole_old_selected_literal",same(oldSelected,f.wrapperBuild.oldSelected));
 ok("whole_new_selected_literal",same(newSelected,f.wrapperBuild.newSelected));
 ok("same_outer_existential_scope",same(newSelected,oldSelected+" ∧ "+f.wrapperBuild.appendedLiteral));
 ok("entire_wrapper_literal_snapshot",wa.result===f.wrapperBuild.literalResult);
 ok("all26_ordered_literal_arguments",f.wrapperAudit.includes(wrapperName+"\n    "+wg.flatMap(g=>g.names).join(" ")));
 interfaces.push({module:"OneEightLow111Q4FifteenCurrentSixReturn",name:wrapperName,arity:26,header:wrap.header,result:wrap.result,literal_header:wa.header,literal_result:wa.result});


 for(const n of ["row_bit","row_high","row_low","row_ng","room_after_nonhead","zero_nine_raw_step"])
  ok("exact_accepted208_helper_"+n,span(f.core,"private theorem",n)===span(f.zeroNine,"private theorem",n));
 ok("no_new_finite_induction",!/\binduction\b/.test(strip(f.core)));
 ok("one_accepted_finite_exit_application",(f.core.match(/same_zero_nine_low010_has_finite_first_exit P U W L/g)||[]).length===1);
 ok("same_bridge_state_retained",f.core.includes("have retained := state")&&f.core.includes("refine ⟨retained,?_⟩"));
 ok("base9_low1_uses_exact_saved_raw_step",f.core.includes("zero_nine_raw_step P U W L i 9 1 hP hU hT hR hLW hGrowP hPU hP0"));
 ok("matched0_derived_before_supplier",f.core.includes("have nextZero : Matched P W (i+1) 0 := by")&&f.core.includes("have nineValue := matched.1")&&f.core.includes("have zeroValue := wrong.1"));
 ok("bridge_has_immediate_high_exit_alternative",definitions.MatchedNineLow011HighExit.includes("ZeroNineHighExit P U W L (i+1)")&&definitions.MatchedNineLow011HighExit.includes("Q i=1+(R (i+1)+carry R (L-((i+1)+1)))/10"));
 ok("complete_existing_alternating_path_preserved",definitions.ZeroNineFirstExit.includes("∀ s, start≤s → s≤finish → ZeroNineAlternatingFrame")&&definitions.ZeroNineFirstExit.includes("ZeroNineAlternatingEdge P W s ∧ Q s=0"));
 ok("current_six_forces_t10_r2_and_high011",span(f.core,"private theorem","current_six_scalar").includes("t=10 ∧ r=2 ∧ a=0 ∧ b=1 ∧ c=1"));
 ok("low110_high011_interior_range",span(f.core,"private theorem","low110_high011_bounds").includes("6≤u ∧ u≤8"));
 ok("base0_complete_free_b_relation",span(f.core,"private theorem","low110_high011_bounds").includes("u=6 → a=1 ∧ t=14 ∧ r=9+b"));
 ok("next_same_matched_bases0through2",definitions.FifteenSixSuccessorReduction.includes("∃ nextBase, nextBase≤2 ∧ Matched P W j nextBase ∧ U j=6+nextBase"));
 ok("actual_next_bits_and_emissions_retained",["a≤1 ∧ b≤1 ∧ c≤1","T j=(U j+1)%10+(U j+a)%10","R j=(T j+1)%10+(T j+b)%10","Q j=R j%10+(R j+c)%10","(U j+a)/10=0 ∧ (T j+b)/10=1 ∧ (R j+c)/10=1"].every(s=>definitions.FifteenSixSuccessorReduction.includes(s)));
 ok("base0_b1_c0_branch_retained",definitions.FifteenSixSuccessorReduction.includes("R j=10 ∧ Q j=0 ∧ a=1 ∧ b=1 ∧ c=0 ∧")&&definitions.FifteenSixSuccessorReduction.includes("MatchedNineLow011HighExit P U W L (j+1)"));
 ok("base0_b0_c1_branch_retained",definitions.FifteenSixSuccessorReduction.includes("R j=9 ∧ Q j=9 ∧ a=1 ∧ b=0 ∧ c=1 ∧")&&definitions.FifteenSixSuccessorReduction.includes("MatchedNineLow010TripleNine P U W L (j+1)"));
 ok("triple_nine_exact_state_ports",["i+1<W ∧ Matched P W i 9","U i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9","carry U i=0 ∧ carry T i=1 ∧ carry R i=0","carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧","carry R (L-(i+1))=1"].every(s=>definitions.MatchedNineLow010TripleNine.includes(s)));
 ok("physical_endpoint_no_future_boundary_inference",!span(f.core,"def","MatchedNineLow010TripleNine").includes("FutureBoundary")&&!f.core.includes("OneEightLow111Boundary"));
 ok("width_derived_from_existing_head",f.core.includes("room_after_nonhead P W i hP inside hP0 different")&&f.core.includes("room_after_nonhead P W j hP room hP0 nextNotHead"));
 ok("same_ancestor_phase_for_current6",f.core.includes("same_matched_ancestor_phase_step P U W i 6 hP jInside"));
 ok("same_ancestor_phase_for_base0",f.core.includes("same_matched_ancestor_phase_step P U W i 0 hP room"));
 ok("current_6_reduces_lower_upper_branches",f.core.includes("(LowerMismatch P W j ∧ U j+1=6)")&&f.core.includes("(UpperMismatch P W j ∧ U j=6+10)"));
 ok("single_parent_selected_witness",(f.wrapper.match(/previous\.2 qFour/g)||[]).length===1);
 ok("all_previous_guarded_fields_preserved",f.wrapper.includes("profiles,ports,notSeven,previousReturns,fifteenReturn,notEighteen,sixteenReturn,notTen,?_⟩"));
 ok("base6_derived_from_same_parent_ports",f.wrapper.includes(":= ports nine")&&f.wrapper.includes("have baseSix : nextBase=6 := by omega"));
 ok("same_original_m_selected_application",f.wrapper.includes("same_matched_six_fifteen_current_six_reduction\n    P U W L m")&&f.wrapper.includes("simpa only [indexM] using reduction"));
 ok("new_outer_guard_not_current_q9",!f.wrapperBuild.appendix.includes("L (finish+2)=9")&&f.wrapperBuild.appendix.includes("L (finish+2)=6"));
 ok("capture_avoidance_fresh_inner_names",f.wrapperBuild.appendedLiteral.includes("∃ literalQ6_"));
 const opaque=Object.keys(defs).concat(["Q4FifteenCurrentSixFirstReturn"]);
 for(const name of coreNames){const lit=declaration(f.coreAudit,"literal_"+name);ok(name+"_fully_expanded_literal",!new RegExp("\\b(?:"+opaque.join("|")+")\\b").test(lit.header+" "+lit.result));}
 ok("wrapper_new_predicates_fully_expanded",!new RegExp("\\b(?:"+opaque.join("|")+")\\b").test(wa.header+" "+wa.result));
 const expectedQueries=ns=>ns.flatMap(name=>[{command:"check",name},{command:"print axioms",name}]);
 const qspec=[["core",f.core,coreNames],["core_audit",f.coreAudit,coreNames.map(n=>"literal_"+n)],["wrapper",f.wrapper,[wrapperName]],["wrapper_audit",f.wrapperAudit,["literal_"+wrapperName]]];
 for(const[label,s,ns]of qspec)ok(label+"_complete_query_order",JSON.stringify(queries(s))===JSON.stringify(expectedQueries(ns)));
 const admitted=JSON.parse(f.zeroNineAdmission),peer=JSON.parse(f.parentPeer);
 ok("actual208_admission_status",admitted.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 ok("actual208_module",admitted.module==="OneEightLow111ZeroNineFiniteRun");
 ok("actual208_source_binding",admitted.exact_source===H.fingerprint(f.zeroNine).git_blob_sha1);
 ok("actual208_full_audit_binding",admitted.exact_audit===H.fingerprint(f.zeroNineAudit).git_blob_sha1);
 ok("parent_peer_source_only",peer.status==="PASS_SOURCE_ONLY_NATIVE_VERIFICATION_REQUIRED");
 for(const[name,s]of [["OneEightLow111FifteenTenExclusion.lean",f.oldCore],["OneEightLow111Q4FifteenOuterRestriction.lean",f.oldWrapper],["OneEightLow111Q4FifteenOuterRestrictionAudit.lean",f.oldWrapperAudit]])
  ok("genuine_parent_binding_"+name,H.canon(peer.source_bindings[name])===H.canon(H.fingerprint(s)));
 return {schema:"p196-fifteen-current-six-author-source-checks-v1",status:"SOURCE_ONLY_UNCOMPILED",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,identities:Object.fromEntries(named.map(([n,s])=>[n,H.fingerprint(s)])),interfaces,query_inventory:Object.fromEntries(qspec.map(([n,s])=>[n,queries(s)])),source_bound_definitions:definitions,qualification:"Fresh bounded author DATA only. No Lean, controller, provider stage, old suite, independent source approval or corridor closure is claimed."};
}
