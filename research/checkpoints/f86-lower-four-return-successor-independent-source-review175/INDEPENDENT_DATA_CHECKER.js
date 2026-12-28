
function decls(s) {
 const matches=[...s.matchAll(/^(?:(private) )?(theorem|def) ([^\s(:]+)[\s\S]*?:=/gm)];
 return matches.map((m,i)=>{
   const start=m.index,header=m[0].slice(0,-2).trimEnd(),tail=s.slice(start+m[0].length);
   const endRel=tail.search(/\n(?:(?:private )?(?:theorem|def) |#print|end )/);
   const end=endRel<0?s.length:start+m[0].length+endRel;
   return {name:m[3],kind:m[2],private:!!m[1],header,body:s.slice(start+m[0].length,end).trimEnd(),block:s.slice(start,end).trimEnd()};
 });
}
function telescope(header) {
 const first=header.search(/\b(?:theorem|def) [^\s(:]+/);
 let s=header.slice(first).replace(/^(?:theorem|def) [^\s(:]+/,""),i=0,args=[],groups=[];
 while(i<s.length){
  while(/\s/.test(s[i]||""))i++;
  if(!"([{".includes(s[i]||"\0"))break;
  const start=i,stack=[s[i++]];while(i<s.length&&stack.length){let ch=s[i++];if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch))stack.pop();}
  const group=s.slice(start,i),inner=group.slice(1,-1),colon=inner.indexOf(":");
  if(colon<0)throw Error("binder colon");
  const names=inner.slice(0,colon).trim().split(/\s+/);args.push(...names);groups.push(group);
 }
 while(/\s/.test(s[i]||""))i++;
 if(s[i]!==":")throw Error("result colon");
 return {args,groups,telescope:s.slice(0,i),result:s.slice(i+1).trim()};
}
function balanced(s){const stack=[];for(const ch of s){if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch)){const p=stack.pop();if(!p||"([{".indexOf(p)!==")]}".indexOf(ch))return false;}}return stack.length===0;}
function compact(s){return s.replace(/\s+/g," ").trim();}

function expandAliases(source,templates) {
 let current=source;
 for(const [key,definition] of Object.entries(templates)){
  const pattern=/[A-Za-z_][A-Za-z0-9_'.]*/g;
  let result="",cursor=0,match;
  while((match=pattern.exec(current))!==null){
   if(match[0]!==key)continue;
   let end=pattern.lastIndex,values=[];
   for(let a=0;a<definition.args.length;a++){
    while(/\s/.test(current[end]||""))end++;
    let start=end;
    if(current[end]==="("){
     let depth=1;end++;
     while(end<current.length&&depth){if(current[end]==="(")depth++;else if(current[end]===")")depth--;end++;}
     if(depth)throw Error("unbalanced argument "+key);
    }else{
     const atom=current.slice(end).match(/^(?:[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+)/);
     if(!atom)throw Error("missing argument "+key);end+=atom[0].length;
    }
    values.push(current.slice(start,end));
   }
   const substitutions=Object.fromEntries(definition.args.map((name,i)=>[name,values[i]]));
   const body=definition.body.replace(/[A-Za-z_][A-Za-z0-9_]*/g,token=>substitutions[token]??token);
   result+=current.slice(cursor,match.index)+"("+body+")";cursor=end;pattern.lastIndex=end;
  }
  current=result+current.slice(cursor);
 }
 return current;
}

function strip(s){s=s.trim();for(;;){if(s[0]!=="(")return s;let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;if(depth===0){end=i;break;}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
function split(s){s=strip(s);let depth=0;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;else if(s[i]==="∧"&&depth===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("no top conjunction");}

function verifyLowerFourReturn(files,H) {
 const checks=[], ck=(name,pass,observed=null)=>checks.push({name,pass:!!pass,observed});
 const src=files["LowerFourReturnSuccessor.lean"],aud=files["LowerFourReturnSuccessorAudit.lean"];
 const D=decls(src),A=decls(aud),P=decls(files["reference/PARENT_SOURCE.lean"]),PA=decls(files["reference/PARENT_LITERAL_AUDIT.lean"]);
 const C=JSON.parse(files["SOURCE_CONSTRUCTION.json"]),S=JSON.parse(files["SCOPE_AND_PROVENANCE.json"]);
 const generic=D.find(x=>x.name==="same_four_zero_matched_five_successor"),actual=D.at(-1);
 const G=telescope(generic.header),T=telescope(actual.header),AG=telescope(A[0].header),AT=telescope(A[1].header),PT=telescope(P.at(-1).header),PAT=telescope(PA.at(-1).header);
 const templates={
 Matched:{args:["A","V","i","base"],body:"A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)"},
 LowerMismatch:{args:["A","V","i"],body:"A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0"},
 UpperMismatch:{args:["A","V","i"],body:"A i = 9 ∧ carry A (i + 1) = 0 ∧ carry A (V - i) = 1"}
 };
 const compactEq=(a,b)=>compact(a)===compact(b);
 ck("source_exact_current_sha",H.fingerprint(src).sha256==="e844356438669e44327ee4ca52a62445674ebe4ee832ff50665cee8dc6ffb324");
 ck("audit_exact_current_sha",H.fingerprint(aud).sha256==="6f6de8d6a82bbf6ed03fbe15298a37e948b3ab6f09de5e85cc0107a5d821d927");
 ck("eleven_declarations_two_public",D.length===11&&D.filter(x=>!x.private).length===2);
 ck("generic33",G.args.length===33&&H.canon(G.args)===H.canon(AG.args));
 ck("actual51",T.args.length===51&&H.canon(T.args)===H.canon(AT.args));
 ck("whole_parent_telescope_exact",T.telescope===PT.telescope&&T.telescope===AT.telescope&&AT.telescope===PAT.telescope);
 for(let i=0;i<T.groups.length;i++)ck("actual_binder_"+i,T.groups[i]===PT.groups[i]&&T.groups[i]===AT.groups[i]);
 for(let i=0;i<G.groups.length;i++)ck("generic_literal_binder_"+i,compactEq(expandAliases(G.groups[i],templates),AG.groups[i]));
 const ps=split(T.result),as=split(AT.result),pps=split(PT.result);
 ck("complete_source_parent_first_conjunct",compactEq(strip(ps[0]),PT.result));
 ck("complete_literal_parent_first_conjunct",compactEq(strip(as[0]),PAT.result));
 ck("new_witness_extension_exact_actual_source",compactEq(strip(ps[1]),C.new_witness_extension));
 ck("new_witness_extension_exact_actual_audit",compactEq(strip(as[1]),C.new_literal_witness_extension));
 ck("whole_parent_witness_extension_retained",compactEq(strip(pps[1]),C.parent_witness_extension));
 ck("single_consequence_appended_under_same_existential",compactEq(strip(ps[1]),strip(pps[1])+" ∧ "+C.new_guarded_consequence));
 ck("generic_literal_conclusion_independent_expansion",compactEq(expandAliases(G.result,templates),AG.result));
 ck("same_witness_literal_independent_expansion",compactEq(expandAliases(strip(ps[1]),templates),strip(as[1])));
 const shifted=G.result.replace(/\bi\b/g,"(j + 1)").replace(/\(j \+ 1\) \+ 1/g,"j + 2").replace(/\(j \+ 1\) \+ 2/g,"j + 3");
 ck("generic_result_shifted_at_same_j_plus_one",compactEq(shifted,C.generic_instantiation_at_j_plus_one));
 ck("exact_new_three_returned_guards",compactEq(C.new_guarded_consequence,"(41 < j → base = 4 → U (j + 1) = 4 → ("+shifted+"))"));
 const guard="Q U L 0 ≠ 8 → P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 → LowerMismatch A V 36 → LowerMismatch A V 37 →";
 ck("all_eight_parent_guards_retained",compact(strip(ps[1])).startsWith(guard)&&compact(strip(pps[1])).startsWith(guard));
 for(const name of ["row_bit","row_low","row_high","row_ng","row_grow"]){
  ck("exact_private_copy_"+name,D.find(x=>x.name===name).block===P.find(x=>x.name===name).block);
 }
 const helpers=decls(files["NEW_SCALAR_HELPERS.lean.txt"]),template=decls(files["GENERIC_PROOF.lean.txt"]);
 ck("four_new_private_helpers",helpers.length===4&&helpers.every(x=>x.private));
 for(const x of helpers){
  ck("helper_exact_source_"+x.name,D.find(y=>y.name===x.name).block===x.block);
  ck("helper_used_in_generic_"+x.name,generic.body.includes(x.name+" "));
  ck("helper_balanced_"+x.name,balanced(x.header));
 }
 for(const x of template)ck("whole_generic_template_"+x.name,D.find(y=>y.name===x.name).block===x.block);
 const parentCall="P196.Research.LowerLargeExitSupport.same_u26_nine_one_fourteen_lower_large_exit_support "+T.args.join(" ");
 const applied=files["ACTUAL_PROOF.lean.txt"].replace("@PARENT_APPLICATION@",parentCall);
 ck("actual_template_exact_with_full_parent_call",compactEq(actual.body,"by\n"+applied));
 ck("all51_parent_arguments",actual.body.includes(parentCall));
 ck("same_existing_witness_projection",actual.body.includes("previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37"));
 const tuple="j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,carries,zeroCase,longResult,shortCases,sixShort,remainingBases,sevenQ,eightPorts,fourPorts,fourRoom,sevenSupport,eightSupport";
 ck("exact_same_witness_tuple_forwarded",actual.body.replace(/\s/g,"").includes("obtain⟨"+tuple+"⟩")&&actual.body.replace(/\s/g,"").includes("refine⟨"+tuple+",?_⟩"));
 ck("retained_parent_as_first_proof_conjunct",actual.body.includes("refine ⟨previous,?_⟩"));
 ck("same_base4_port_selected",actual.body.includes("fourPorts long four")&&actual.body.includes("exact second.2"));
 ck("same_reflected_high_row_selected",actual.body.includes("longResult long")&&actual.body.includes("exact ⟨fourRow.2.2.1,fourRow.2.2.2.1⟩"));
 ck("actual_generic_at_same_j_plus_one",actual.body.includes("same_four_zero_matched_five_successor A P U V W L (j + 1)"));
 ck("room_internally_derived",actual.body.includes("(by have width := fourRoom long four; omega)"));
 ck("head_bound_internally_derived",actual.body.includes("hGrowA hGrowP hAP hPU (by omega) hcU hcT hcR"));
 ck("no_replacement_existential",!actual.body.includes("Classical.choose")&&!actual.body.includes("choose "));
 ck("generic_same_ancestor_step",generic.body.includes("same_matched_ancestor_phase_step A P V i 5 hA room hGrowA hAP"));
 ck("generic_same_growing_P_emission",generic.body.includes("row_grow P W i hP")&&generic.body.includes("rw [hPU (i + 1) (by omega),pValue,pLow,nextPBack] at emitU"));
 ck("generic_reflected_P_zero",generic.body.includes("have nextPBack : carry P (W - (i + 1)) = 0 := by omega"));
 ck("generic_P_bounds_explicit",generic.body.includes("have pLower : 4 ≤ P (i + 1)")&&generic.body.includes("have pUpper : P (i + 1) ≤ 9"));
 ck("all_three_matched_terminal_room_applications",(generic.body.match(/matched_terminal_room A V/g)||[]).length===3);
 ck("matched_bases_4_2_3",["4","2","3"].every(b=>generic.body.includes("matched_terminal_room A V (i + 1) "+b+" room hHead hGrowA")));
 ck("lower_mismatch_alternative_has_no_stronger_room",G.result.includes("(U (i + 1) = 14 ∧ P (i + 1) = 4 ∧ LowerMismatch A V (i + 1) ∧\n        carry P (W - (i + 1)) = 0 ∧ carry P (i + 2) = 0)"));
 ck("exact_three_matched_strict_widths",(G.result.match(/i \+ 2 < V/g)||[]).length===3);
 ck("no_added_future_C_premise",!G.telescope.includes("hcC")&&!G.telescope.includes("hsmall")&&!G.telescope.includes("Admissible L (C"));
 ck("three_current_aliases_explicitly_changed",["change T U L i = _ at emitT","change R U L i = _ at emitR","change Q U L i = _ at emitQ"].every(x=>generic.body.includes(x)));
 ck("three_next_aliases_explicitly_changed",["change T U L (i + 1) = _ at nextEmitT","change R U L (i + 1) = _ at nextEmitR","change Q U L (i + 1) = _ at nextEmitQ"].every(x=>generic.body.includes(x)));
 ck("current_mod_api_is_installed",files["extra/NatDivBasic.lean"].includes("theorem mod_eq_sub_mod")&&files["extra/NatDivBasic.lean"].includes("theorem mod_eq_of_lt")&&files["extra/NatDivBasic.lean"].includes("theorem add_mod_right"));
 ck("terminal_room_api_complete",files["extra/UniformOneBoundarySource.lean"].includes("theorem matched_terminal_room")&&files["extra/UniformOneBoundarySource.lean"].includes("(hMatch : Matched A V i base)"));
 ck("source_import_exact",(src.match(/^import .+$/gm)||[]).join("\n")==="import LowerLargeExitSupport");
 ck("audit_import_exact",(aud.match(/^import .+$/gm)||[]).join("\n")==="import LowerFourReturnSuccessor");
 const publics=D.filter(x=>!x.private);
 ck("both_source_axiom_queries",H.canon(src.match(/^#print axioms .+$/gm))===H.canon(publics.map(x=>"#print axioms "+x.name)));
 ck("both_literal_axiom_queries",H.canon(aud.match(/^#print axioms .+$/gm))===H.canon(A.map(x=>"#print axioms "+x.name)));
 for(let i=0;i<2;i++){
  const args=telescope(publics[i].header).args;
  ck("literal_complete_application_"+i,compact(A[i].body).includes("("+publics[i].name+" "+args.join(" ")+")"));
  ck("public_header_balanced_"+i,balanced(publics[i].header));
  ck("literal_header_balanced_"+i,balanced(A[i].header));
 }
 ck("no_forbidden_proof_terms",!/\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(src));
 ck("no_audit_admission",!/\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(aud));
 const refs=JSON.parse(files["REFERENCE_BINDINGS.json"]).files;
 for(const [name,record]of Object.entries(refs)){
  const p=files["reference/"+name],b=H.fingerprint(p),expected=record.binding||record;
  ck("whole_reference_"+name,b.sha256===expected.sha256&&b.git_blob_sha1===expected.git_blob_sha1&&b.bytes===expected.bytes);
 }
 const peer=JSON.parse(files["reference/PARENT_GENUINE_REVIEW.json"]);
 ck("genuine_parent_exact_current",peer.candidate.commit==="dc031ab2200af28ef466bf22e66757e3e27b4791"&&peer.status==="PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED");
 ck("parent_source_peer_pinned",peer.root_binding.whole.some(x=>x.git_blob_sha1===H.fingerprint(files["reference/PARENT_SOURCE.lean"]).git_blob_sha1));
 ck("parent_literal_peer_pinned",peer.root_binding.whole.some(x=>x.git_blob_sha1===H.fingerprint(files["reference/PARENT_LITERAL_AUDIT.lean"]).git_blob_sha1));
 const savedStructural=JSON.parse(files["CURRENT_SOURCE_DATA.json"]),savedScalar=JSON.parse(files["CURRENT_SCALAR_DATA.json"]);
 ck("saved64_authentication_only",savedStructural.passed===64&&savedStructural.failed===0&&savedStructural.checks.length===64);
 ck("saved182_authentication_only",savedScalar.passed===182&&savedScalar.failed===0&&savedScalar.records.length===182);
 ck("source_only_boundary",S.status==="SOURCE_ONLY_UNCOMPILED"&&S.native_calls===0&&S.native_authority===null);
 ck("no_new_public_premises",Array.isArray(S.new_public_premises)&&S.new_public_premises.length===0);
 ck("lower_terminal_retained",S.lower_mismatch_terminal_case_retained===true&&S.branch_closure===false);
 ck("pending_ancestor_current_repair",S.ancestor_current_repair==="52042a889d0adf5d7d2955828878dc9db5690e4d"&&S.parent_dependency_status.includes("remain uncompiled"));
 ck("all_four_pending_native_targets",H.canon(C.required_new_compilation_order)===H.canon(["LowerLongExitAncestorFilter","LowerFourExitInterior","LowerLargeExitSupport","LowerFourReturnSuccessor"]));
 ck("lower_ledger_retained",S.lower_full_history_lower_bound_seconds==="832.00232754599588"&&S.lower_comparable_native_seconds==="564.53848449399588"&&S.historical_first_wrapper_overhead==="UNKNOWN");
 ck("original153_ledger_separate",S.original153_separate_ledger.new_charge_seconds==="0"&&S.original153_separate_ledger.residual_seconds==="22.871589422002404");
 ck("no_global_admission",S.global_pool_admission===false&&S.P196==="UNDECIDED");
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_INDEPENDENT_SOURCE_DATA":"FAIL_INDEPENDENT_SOURCE_DATA",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,author64_executions:0,scalar182_executions:0,native_executions:0,qualification:"Independent current textual/interface/whole-body checks; mathematical proof review is reported separately. No author checker, finite screening, or Lean stage is executed."};
}
