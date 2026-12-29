function reviewFifteenThirteenSource222(f,external,H) {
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




 const source=f["source/OneEightLow111FifteenThirteenMatchedAdvance.lean"],audit=f["source/OneEightLow111FifteenThirteenMatchedAdvanceAudit.lean"];
 const old207=f["reference/OneEightLow111FifteenNineRepeatLower.lean"],old218=f["reference/OneEightLow111FifteenEighteenExclusion.lean"];
 const name="same_fifteen_nine_next_thirteen_matched_advance",literal="literal_"+name;
 const src=declaration(source,name),lit=declaration(audit,literal),sg=groups(src.header),lg=groups(lit.header);
 const defs={},definitions={},U=new Function(external.syntax+"\nreturn {eraseScopedLiteralLets,leanTypeAST};")();
 const add=(n,args,s)=>{const raw=defbody(s,n);definitions[n]=raw;defs[n]={args,ast:U.leanTypeAST(U.eraseScopedLiteralLets(raw))};};
 add("FifteenThirteenMatchedAdvance",["P","U","W","L","i"],source);
 add("FifteenNineEntry",["P","U","W","L","i"],old207);
 add("Matched",["A","V","i","base"],external.matched);

 let fresh=0;
 function expand(node,env={},stack=[]){
  if(node.atom!==undefined)return env[node.atom]??node;
  if(node.op==="∀"||node.op==="∃"){
   const inner={...env},bind=node.bind.map(n=>{const v="@peer222_"+fresh++;inner[n]={atom:v};return v;});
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


 const handoff=JSON.parse(f["SOURCE_HANDOFF.json"]);
 ok("exact_handoff_status",handoff.status==="SOURCE_ONLY_UNCOMPILED_GENUINE_PEER_REQUIRED");
 ok("exact_handoff_module",handoff.module==="OneEightLow111FifteenThirteenMatchedAdvance");
 ok("manifest_body_count",handoff.manifest.length===13&&Object.keys(f).length===14);
 for(const row of handoff.manifest){
  ok("whole_body_present_"+row.path,typeof f[row.path]==="string");
  ok("whole_body_pin_"+row.path,H.canon(H.fingerprint(f[row.path]))===H.canon({bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,mode:row.mode}));
 }
 ok("source_identity",H.fingerprint(source).git_blob_sha1==="4cfecea07fd82163b33beb07fff93049804871a3");
 ok("audit_identity",H.fingerprint(audit).git_blob_sha1==="a5f60b54960e8b36ac870bd25ac92274f82aca85");
 ok("matched_definition_authority",H.fingerprint(external.matched).git_blob_sha1==="90a72fe8753cfe837dcfd596fe04a62f54ccb7de");
 ok("ancestor_definition_authority",H.fingerprint(external.ancestor).git_blob_sha1==="fdceba699779055a93892e2d2d2a0c128eace654");
 for(const[label,s]of [["source",source],["literal",audit]]){
  ok(label+"_delimiters",balanced(s));
  ok(label+"_single_public",(s.match(/^theorem /gm)||[]).length===1);
  ok(label+"_no_proof_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(strip(s)));
  ok(label+"_autoimplicit_false",s.includes("set_option autoImplicit false"));
  ok(label+"_no_linter_disable",!/set_option\s+linter/.test(s));
 }
 ok("source_accepted_import_list",JSON.stringify(imports(source))===JSON.stringify(["HeadTenTransientReflectedCarries","OneEightLow111FifteenNineRepeatLower"]));
 ok("literal_exact_module_import",JSON.stringify(imports(audit))===JSON.stringify(["OneEightLow111FifteenThirteenMatchedAdvance"]));
 const old=declaration(old207,"same_fifteen_nine_repeat_finite_lower_return");
 ok("original18_only_q13_change",src.header===old.header.replace("(qRepeat : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9)","(qThirteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=13)"));
 ok("source18",sg.flatMap(g=>g.names).length===18);
 ok("literal18",lg.flatMap(g=>g.names).length===18);
 ok("same_binder_group_count",sg.length===lg.length);
 for(let i=0;i<sg.length;i++){
  ok("ordered_binder_names_"+i,JSON.stringify(sg[i].names)===JSON.stringify(lg[i].names));
  ok("entire_expanded_input_"+i,same(sg[i].type,lg[i].type));
 }
 ok("complete_expanded_conclusion",same(src.result,lit.result));
 ok("exact_matched_definition",norm(definitions.Matched)===norm("A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)"));
 ok("no_opaque_new_predicates_in_literal",!(/\b(FifteenNineEntry|Matched|FifteenThirteenMatchedAdvance)\b/.test(lit.header+" "+lit.result)));
 ok("all18_actual_provider_arguments",audit.includes(name+"\n    "+sg.flatMap(g=>g.names).join(" ")));
 for(const n of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"])
  ok("accepted218_exact_helper_"+n,span(source,"private theorem",n)===span(old218,"private theorem",n));
 const admission=JSON.parse(f["reference/ACTUAL218_COMPONENT_ADMISSION.json"]);
 ok("actual218_status",admission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 ok("actual218_exact_source",admission.exact_source===H.fingerprint(old218).git_blob_sha1);
 ok("actual218_exact_audit",admission.exact_audit===H.fingerprint(f["reference/OneEightLow111FifteenEighteenExclusionAudit.lean"]).git_blob_sha1);
 ok("one_new_result_definition",(source.match(/^def /gm)||[]).length===1);
 ok("two_new_scalar_helpers",["thirteen_scalar","high_triple_scalar"].every(n=>source.includes("private theorem "+n))&&(source.match(/^private theorem /gm)||[]).length===7);
 ok("source_phase_applications_exactly_two",(source.match(/same_matched_ancestor_phase_step P U W/g)||[]).length===2);
 ok("phase_first_11_arguments",source.includes("same_matched_ancestor_phase_step P U W i 6 hP jInside\n    hGrowP hPU (by decide) matched"));
 ok("phase_second_11_arguments",source.includes("same_matched_ancestor_phase_step P U W j 9 hP kInside\n    hGrowP hPU (by decide) atNine"));
 const phase=declaration(external.ancestor,"same_matched_ancestor_phase_step");
 ok("accepted_phase_11_binders",groups(phase.header).flatMap(g=>g.names).length===11);
 ok("accepted_phase_normal_emission",phase.result.includes("P (i + 1) = base + nextBase"));
 ok("accepted_phase_lower_emission",phase.result.includes("P (i + 1) + 1 = base"));
 ok("accepted_phase_upper_emission",phase.result.includes("P (i + 1) = base + 10"));
 ok("first_room_derived_from_matched6_head",source.includes("room_after_nonhead P W i hP inside hP0 different"));
 ok("second_room_derived_from_same_matched9",source.includes("room_after_nonhead P W j hP jInside hP0 differentJ"));
 ok("explicit_alias_first_rows",source.includes("change Q j=13 at qThirteen")&&source.includes("change carry U (L-(i+1))=(U j+a)/10 at step"));
 ok("explicit_alias_second_rows",source.includes("change carry U (L-(j+1))=(U k+ka)/10 at step")&&source.includes("change Q k=(R k+carry R k)%10+(R k+kc)%10 at step"));
 ok("q13_scalar_preserves_modulo",span(source,"private theorem","thirteen_scalar").includes("Nat.mod_add_div (u+1) 10")&&span(source,"private theorem","thirteen_scalar").includes("Nat.mod_add_div (t+1) 10"));
 ok("q13_scalar_exact_output",span(source,"private theorem","thirteen_scalar").includes("u=15 ∧ t=12 ∧ r=6 ∧ a=1 ∧ b=1 ∧ c=1"));
 ok("next_high111_bound",span(source,"private theorem","high_triple_scalar").includes("16≤u"));
 ok("same_first_matched9_and_rows",definitions.FifteenThirteenMatchedAdvance.includes("Matched P W (i+1) 9")&&definitions.FifteenThirteenMatchedAdvance.includes("U (i+1)=15 ∧ T (i+1)=12 ∧ R (i+1)=6 ∧ Q (i+1)=13"));
 ok("first_actual_reflected111",["carry U (L-(i+2))=1","carry T (L-(i+2))=1","carry R (L-(i+2))=1"].every(s=>definitions.FifteenThirteenMatchedAdvance.includes(s)));
 ok("same_second_matched7through9",definitions.FifteenThirteenMatchedAdvance.includes("i+2<W ∧ ∃ base, 7≤base ∧ base≤9 ∧ Matched P W (i+2) base"));
 ok("same_second_physical_emission",definitions.FifteenThirteenMatchedAdvance.includes("U (i+2)=9+base"));
 ok("second_actual_low110",definitions.FifteenThirteenMatchedAdvance.includes("carry U (i+2)=1 ∧ carry T (i+2)=1 ∧ carry R (i+2)=0"));
 ok("second_all_three_actual_row_equations",["T (i+2)=(U (i+2)+1)%10+(U (i+2)+carry U (L-(i+3)))%10","R (i+2)=(T (i+2)+1)%10+(T (i+2)+carry T (L-(i+3)))%10","Q (i+2)=R (i+2)%10+(R (i+2)+carry R (L-(i+3)))%10"].every(s=>definitions.FifteenThirteenMatchedAdvance.includes(s)));
 ok("result_alias_normalization",source.includes("simpa only [FifteenThirteenMatchedAdvance,j,k,T,R,Q,ka,kb,kc,\n    Nat.add_assoc,Nat.reduceAdd] using result"));
 ok("no_new_finite_descent",!/\binduction\b/.test(strip(source)));
 ok("no_unwarranted_reflectedP_fix",!definitions.FifteenThirteenMatchedAdvance.includes("carry P"));
 ok("no_exclusion_or_canonical_return",!definitions.FifteenThirteenMatchedAdvance.includes("False")&&!definitions.FifteenThirteenMatchedAdvance.includes("FutureBoundary")&&!definitions.FifteenThirteenMatchedAdvance.includes("OneEightLow111Boundary"));
 const sourceQueries=[{command:"check",name},{command:"print axioms",name}],auditQueries=[{command:"check",name:literal},{command:"print axioms",name:literal}];
 ok("full_source_two_queries",JSON.stringify(queries(source))===JSON.stringify(sourceQueries));
 ok("full_literal_two_queries",JSON.stringify(queries(audit))===JSON.stringify(auditQueries));
 const initial=f["history/INITIAL_AUDIT.lean"];
 ok("prefreeze_only_whitespace_audit_delta",norm(initial)===norm(audit));
 ok("prefreeze24_added_indentation_bytes",H.fingerprint(audit).bytes-H.fingerprint(initial).bytes===24);
 ok("wrapper26_explicitly_absent",handoff.original26_wrapper_created===false&&!Object.keys(f).some(p=>p.includes("Q4Fifteen")));
 ok("candidate_native_unrun",handoff.native_status==="UNRUN");
 return {schema:"p196-q13-source222-independent-current-checks-v1",status:"SOURCE_ONLY_NATIVE_PENDING",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,source:H.fingerprint(source),audit:H.fingerprint(audit),interfaces:{source:{header:src.header,result:src.result},literal:{header:lit.header,result:lit.result},expanded_result_ast:ast(src.result),expanded_literal_ast:ast(lit.result)},definitions,query_inventory:{source:sourceQueries,audit:auditQueries},qualification:"New independent source/type/custody DATA only. Author26 and earlier source/native suites were not executed."};
}
