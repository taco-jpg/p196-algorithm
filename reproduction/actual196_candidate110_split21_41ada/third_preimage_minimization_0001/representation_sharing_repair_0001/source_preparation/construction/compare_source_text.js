function compareThirdSharingText(before, after, operations, H) {
  const checks=[];
  const check=(id,condition,evidence)=>{checks.push({id,pass:!!condition,evidence});if(!condition)throw Error(id);};
  function block(text,name,kind="def") {
    const re=new RegExp("^(?:private )?"+kind+" "+name+"(?=\\s|:)","m");
    const m=re.exec(text);if(!m)throw Error("missing declaration "+name);
    const suffix=text.slice(m.index+1);
    const n=suffix.search(/^(?:@\[[^\n]+\]\n)?(?:(?:private )?(?:structure|def|abbrev|theorem)|#check|#print|namespace|end|set_option|import)\b/m);
    return text.slice(m.index,n<0?text.length:m.index+1+n).trimEnd();
  }
  let inverse=after;for(const op of [...operations].reverse())inverse=inverse.split(op.to).join(op.from);
  check("whole_source_exact_inverse",inverse===before,{before:H.pinText(before),after:H.pinText(after)});
  check("602_noinline_attributes",(after.match(/^@\[noinline\]$/gm)||[]).length===602,{count:602});
  const families=["originalTransitions","originalTerminalMasks","stateMap","quotientTransitions","quotientTerminalMasks"];
  for(const name of families){
    const a=block(before,name+"_tree","abbrev").split(":=")[1];
    const b=block(after,name+"_tree","def").split(":=")[1];
    check("tree_rhs_"+name,a===b,{name,pin:H.pinText(a)});
  }
  const publicNames=Array.from(before.matchAll(/^def\s+(\w+)/gm)).map(m=>m[1]);
  check("public_definition_count",publicNames.length===14,{names:publicNames});
  for(const name of publicNames){const a=block(before,name),b=block(after,name);check("public_definition_"+name,a===b,{name,pin:H.pinText(a)});}
  const theoremNames=Array.from(before.matchAll(/^(?:private )?theorem\s+(\w+)/gm)).map(m=>m[1]);
  for(const name of theoremNames){const a=block(before,name,"theorem"),b=block(after,name,"theorem");check("theorem_"+name,a===b,{name,pin:H.pinText(a)});}
  check("31_finite_predicate_blocks",theoremNames.filter(n=>/^transition_mask_block_/.test(n)).length===31,{count:31,evaluated:0});
  const eps=Array.from(after.matchAll(/^theorem\s+(\w+)/gm)).map(m=>m[1]);
  check("two_public_endpoints",JSON.stringify(eps)===JSON.stringify(["transition_mask_certificate","quotient_language_eq"]),{names:eps});
  const dataNames=Array.from(before.matchAll(/^private def ((?:originalTransitions|originalTerminalMasks|stateMap|quotientTransitions|quotientTerminalMasks)_(?:leaf|node)_\d+)/gm)).map(m=>m[1]);
  const a=dataNames.map(n=>block(before,n)),b=dataNames.map(n=>block(after,n));
  check("595_leaf_node_bodies_exact",dataNames.length===595&&a.every((x,i)=>x===b[i]),{count:dataNames.length,before:H.pinText(a.join("\n\n")),after:H.pinText(b.join("\n\n"))});
  function arrays(text) {
    const out=[];const re=/#\[/g;let m;
    while((m=re.exec(text))!==null){let depth=1,i=m.index+2;for(;i<text.length&&depth;i++){if(text[i]==="[")depth++;else if(text[i]==="]")depth--;}if(depth)throw Error("unterminated array text");out.push(text.slice(m.index,i));re.lastIndex=i;}
    return out;
  }
  const av=arrays(before),bv=arrays(after);
  check("all_literal_array_text_spans_exact",av.length===bv.length&&av.every((x,i)=>x===bv[i]),{count:av.length,before:H.pinText(av.join("\n")),after:H.pinText(bv.join("\n")),table_evaluations:0});
  for(const name of ["literalLeaf","literalJoin"]){const a=block(before,name),b=block(after,name);check("builder_body_"+name,a===b,{name,pin:H.pinText(a)});}
  for(const kind of ["import","set_option","#check","#print"]){
    const re=new RegExp("^"+kind+" .+$","gm");
    const a=before.match(re)||[],b=after.match(re)||[];
    check("unchanged_"+kind,JSON.stringify(a)===JSON.stringify(b),{count:a.length,entries:kind==="#check"?undefined:a});
  }
  check("predicate_abbrev_exact",block(before,"transitionMaskRow","abbrev")===block(after,"transitionMaskRow","abbrev"),{pin:H.pinText(block(before,"transitionMaskRow","abbrev"))});
  check("all_post_data_proof_text_exact",after.slice(after.indexOf("def mapState (s : Nat)"))===before.slice(before.indexOf("def mapState (s : Nat)")),{pin:H.pinText(before.slice(before.indexOf("def mapState (s : Nat)")))});
  check("no_new_admission_or_runtime_override",!/(^|\n)\s*(?:axiom|opaque|unsafe|noncomputable)\b/.test(after)&&!after.includes("implemented_by")&&!after.includes("native_decide")&&!after.includes("sorry"),{new_axioms:false,new_unsafe:false});
  check("byte_delta_exact",H.pinText(after).bytes===H.pinText(before).bytes+602*12-15,{added_bytes:7209});
  return {schema:"p196.third_preimage.representation_sharing_repair1.static_checks.v1",status:"PASS_EXACT_SOURCE_TEXT_ONLY",checks,check_count:checks.length,failures:checks.filter(x=>!x.pass).length,subject_execution:0,compiler:0,syntax_check:0,finite_predicate_evaluation:0,source:H.pinText(after)};
}