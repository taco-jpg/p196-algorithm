
function decls(s) {
  const starts=[...s.matchAll(/^(?:(private) )?(theorem|def) ([^\s(:]+)/gm)];
  return starts.map(m=>{
    let i=m.index+m[0].length,depth=0,assignment=-1;
    for(;i<s.length-1;i++){
      const c=s[i];
      if("([{".includes(c))depth++;
      else if(")]}".includes(c))depth--;
      if(depth===0&&s.slice(i,i+2)===":="){assignment=i;break;}
    }
    if(assignment<0)throw Error("No top-level declaration assignment: "+m[3]);
    const after=s.slice(assignment+2),rel=after.search(/\n(?:(?:private )?(?:theorem|def) |#print|#check|end )/);
    const end=rel<0?s.length:assignment+2+rel;
    return {name:m[3],kind:m[2],private:!!m[1],header:s.slice(m.index,assignment).trimEnd(),body:s.slice(assignment+2,end).trimEnd(),block:s.slice(m.index,end).trimEnd()};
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

function leanTypeAST(s) {
 const tokens=s.match(/(?:[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|[∀∃¬∧∨→↔≤≥≠=<>+*\/%:,()\[\]{}-])/g)||[];
 const rest=s.replace(/(?:[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|[∀∃¬∧∨→↔≤≥≠=<>+*\/%:,()\[\]{}-]|\s)/g,"");
 if(rest)throw Error("Unsupported type text "+rest.slice(0,50));
 const prec={"→":20,"↔":20,"∨":30,"∧":35,"=":40,"≠":40,"<":40,"≤":40,">":40,"≥":40,"+":65,"-":65,"*":70,"/":70,"%":70};
 const right=new Set(["→","↔","∨","∧"]);let at=0;
 const atomStart=t=>!!t&&(t==="("||t==="∀"||t==="∃"||t==="¬"||/^[A-Za-z_0-9]/.test(t));
 function atom(){
  const t=tokens[at++];
  if(t==="("){const x=expr(0);if(tokens[at++]!==")")throw Error("Missing )");return x;}
  if(t==="∀"||t==="∃"){const bind=[];while(at<tokens.length&&tokens[at]!==",")bind.push(tokens[at++]);if(tokens[at++]!==",")throw Error("Missing quantifier comma");return {op:t,bind,body:expr(0)};}
  if(t==="¬")return {op:"¬",arg:expr(80)};
  if(t&&/^[A-Za-z_0-9]/.test(t))return {atom:t};
  throw Error("Unexpected atom "+t);
 }
 function expr(min){
  let left=atom();
  while(at<tokens.length){
   const t=tokens[at];
   if(atomStart(t)&&100>=min){const value=expr(101);left=left.op==="app"?{op:"app",head:left.head,args:[...left.args,value]}:{op:"app",head:left,args:[value]};continue;}
   const p=prec[t];if(p===undefined||p<min)break;at++;const r=expr(p+(right.has(t)?0:1));left={op:t,left,right:r};
  }
  return left;
 }
 const ast=expr(0);if(at!==tokens.length)throw Error("Unconsumed token "+tokens[at]+" at "+at);return ast;
}

function verifyOneTwoReturnIndependent(files,H) {
 const checks=[],add=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
 const source=files["source/OneEightLow111OneTwoReturn.lean"],audit=files["source/OneEightLow111OneTwoReturnAudit.lean"],E=JSON.parse(files["AUTHOR_SOURCE_EXPORT.json"]);
 const all=decls(source),ds=all.filter(x=>x.kind==="theorem"&&!x.private),da=decls(audit),types=JSON.parse(files["PUBLIC_INTERFACES.json"]),T=JSON.parse(files["LITERAL_DEFINITION_TEMPLATES.json"]);
 const expand=s=>{for(let i=0;i<12;i++){const n=expandAliases(s,T);if(n===s)return s;s=n;}throw Error("Alias expansion incomplete");};
 const equal=(a,b)=>H.canon(a)===H.canon(b),group=x=>x.slice(1,-1).slice(x.slice(1,-1).indexOf(":")+1);
 for(const [kind,s,b] of [["source",source,E.source],["audit",audit,E.audit]]){const fp=H.fingerprint(s);for(const field of ["bytes","sha256","git_blob_sha1"])add(kind+"_"+field,fp[field]===b[field]);}
 add("exact_five_source_declarations",all.length===5);
 add("two_public_and_one_private",ds.length===2&&all.filter(x=>x.private).length===1);
 add("two_literal_declarations",da.length===2);
 for(let i=0;i<2;i++){
  const d=ds[i],a=da[i],t=types[i],dt=telescope(d.header),at=telescope(a.header);
  add("decl_name_"+i,d.name===E.public_declarations[i].name&&a.name==="literal_"+d.name);
  add("decl_arity_"+i,dt.args.length===E.public_declarations[i].arity&&at.args.length===dt.args.length);
  add("full_header_"+i,d.header===t.complete_header);
  add("full_body_"+i,d.body===t.complete_proof);
  add("full_named_type_"+i,d.header.slice(("theorem "+d.name).length)===t.complete_type);
  add("full_literal_header_"+i,a.header===t.complete_literal_header);
  add("full_literal_body_"+i,a.body===t.complete_literal_proof);
  add("full_literal_type_"+i,a.header.slice(("theorem literal_"+d.name).length)===t.complete_literal_type);
  add("argument_names_"+i,equal(dt.args,at.args)&&equal(dt.args,t.arguments));
  add("binder_group_count_"+i,dt.groups.length===at.groups.length);
  for(let j=0;j<dt.groups.length;j++){
   add("expanded_binder_"+i+"_"+j,equal(leanTypeAST(expand(group(dt.groups[j]))),leanTypeAST(group(at.groups[j]))));
  }
  add("expanded_result_"+i,equal(leanTypeAST(expand(dt.result)),leanTypeAST(at.result)));
  add("no_named_alias_in_literal_"+i,Object.keys(T).every(k=>!new RegExp("\\b"+k+"\\b").test(a.header)));
  add("complete_literal_direct_call_"+i,compact(a.body)==="by exact "+d.name+" "+dt.args.join(" "));
  add("balanced_declaration_"+i,balanced(d.header)&&balanced(d.body)&&balanced(a.header));
 }
 const entry=decls(files["reference/UpperEntrySource.lean"]).find(x=>x.name==="same_one_upper_entry");
 const entryAudit=decls(files["reference/UpperEntryAudit.lean"]).find(x=>x.name==="literal_same_one_upper_entry");
 add("exact_old26_source_telescope",telescope(ds[1].header).telescope===telescope(entry.header).telescope);
 add("exact_old26_literal_telescope",telescope(da[1].header).telescope===telescope(entryAudit.header).telescope);
 const apis=JSON.parse(files["RETAINED_API_BINDINGS.json"]);
 for(const a of apis){const d=decls(files[a.file]).find(x=>x.name===a.name);add("api_header_"+a.name,d.header===a.complete_header);add("api_body_"+a.name,d.body===a.complete_body);add("api_arity_"+a.name,telescope(d.header).args.length===a.arity);}
 const privateProof=all.find(x=>x.name==="upper_zero_t_preserved").body;
 add("transient_five_edges",privateProof.includes("rcases edge with a | a | a | a | a"));
 add("upper_edge_only",privateProof.includes("exact ⟨a.2.1,a.2.2⟩"));
 add("same_reflected_zero_supplier",privateProof.includes("P U W L (s+1) hP hU hLW hGrowP hPU hP0 room advance.1"));
 add("same_next_emission",privateProof.includes("folded_emission_no_overflow U L (s+1) inside hU.2.2.2.1 hcU"));
 add("next_low_U_preserved",privateProof.includes("have nextU : carry U (s+2)=1"));
 add("next_low_T_preserved",privateProof.includes("have nextT : carry (nextColumns U L) (s+2)=0"));
 add("next_reflected_T_preserved",privateProof.includes("rw [index,tNine,frame.2.2.2] at reflected")&&privateProof.includes("have nextBack : carry (nextColumns U L) (L-(s+2))=0"));
 const generic=ds[0].body;
 add("same_existing_finite_exit_witness",generic.includes("same_head_ten_transient_finite_positive_exit\n      P U W k hP hGrowP hPU hP0 hk (Or.inr (Or.inr upper))"));
 add("bounded_offset_induction",generic.includes("have propagation : ∀ n, k+n≤finish")&&generic.includes("induction n with"));
 add("existing_edges_only",generic.includes("steps (k+n) (by omega) (by omega)"));
 add("same_selected_finish",generic.includes("propagation (finish-k)")&&generic.includes("k+(finish-k)=finish"));
 add("positive_exit_support",generic.includes("obtain ⟨base,basePositive,baseBound,matched,exitRows⟩ := positive"));
 add("upper_emission_selected",generic.includes("have emission : U (finish+1)+1=base"));
 add("next_carry_bit_bounded",generic.includes("carry_bounded U L hU.2.2.1 (L-(finish+2)) (Nat.sub_le _ _)"));
 add("exact_small_return_emission",generic.includes("2*U (finish+1)+1+carry U (L-(finish+2))"));
 add("same_reflected_T_zero_at_exit",generic.includes("rw [index,endpoint.2.2.2] at tHigh"));
 add("bound_five_claim",generic.includes("have boundFive : base≤5 := by omega"));
 add("retained_entire_run",generic.includes("propagation (s-k)")&&generic.includes("⟨finish,base,after,finishRoom,basePositive,boundFive,matched,emission,?_⟩"));
 const wrapper=ds[1].body;
 add("Q2_is_conclusion_guard",telescope(ds[1].header).result.startsWith("nextColumns (nextColumns (nextColumns U L) L) L (i+2)=2 →")&&wrapper.includes("intro qTwo"));
 add("same_upper_entry_arguments",wrapper.includes("P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC\n    hsmall hFuture hExit hOne hHigh"));
 add("same_correlated_Q2_branch",wrapper.includes("rcases correlated with ⟨_b0,_c0,q1⟩ | ⟨b0,_c1,_q2⟩ | ⟨_b1,_c1,q4⟩"));
 add("exact_inherited_room_projection",wrapper.includes("hExit.2.2.1.1 upper"));
 add("successor_indices_normalized",wrapper.split("Nat.add_assoc,Nat.reduceAdd").length-1===3);
 const query=s=>s.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
 add("source_two_queries",equal(query(source),ds.map(d=>"#print axioms "+d.name)));
 add("audit_four_queries",equal(query(audit),da.flatMap(d=>["#check "+d.name,"#print axioms "+d.name])));
 add("source_import_exact",equal(source.match(/^import .+$/gm),["import OneEightLow111OneImmediateReturn"]));
 add("audit_import_exact",equal(audit.match(/^import .+$/gm),["import OneEightLow111OneTwoReturn"]));
 add("source_namespace_closed",source.trimEnd().endsWith("end P196.Research.OneEightLow111OneTwoReturn"));
 add("audit_namespace_closed",audit.trimEnd().endsWith("end P196.Research.OneEightLow111OneTwoReturnAudit"));
 add("no_proof_escape_or_known_bad_tactic",!/\b(sorry|admit|axiom|unsafe|by_contra|native_decide)\b|Nat\.strong_induction_on/.test(source));
 add("source_only_author_scope",E.status==="SOURCE_ONLY_UNCOMPILED_PENDING_GENUINE_REVIEW"&&E.native_runs===0);
 return {schema:"p196-u1-q-two-independent-source-data-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",counts:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,native_runs:0,author_suite_runs:0,historical_suite_runs:0};
}
