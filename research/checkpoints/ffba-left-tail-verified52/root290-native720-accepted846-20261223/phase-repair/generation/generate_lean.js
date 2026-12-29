function generateHighThreeFactoredSource(oldSource,model,support){
 const lit=x=>JSON.stringify(x);
 const edgeLit=es=>"["+es.map(e=>"("+e.join(",")+")").join(",")+"]";
 const params=p=>p.join(" ");
 const audits=[],declarations=[];
 const emit=(name,text,kind,origin)=>{declarations.push({name,kind,origin,text});audits.push(name);return text+"\n#print axioms "+name+"\n\n";};
 let added="/- Factored local certificates for the measured closed-evaluation failure.\nEach finite calculation covers one cell only. Saved paths are composed through\naccepted DAG coverage; generalized empty prefixes retain arbitrary suffixes. -/\n"+support+"\n";
 const helperNames=Array.from(support.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm),m=>m[1]);
 for(const name of helperNames){audits.push(name);added+="#print axioms "+name+"\n";}
 added+="\nprivate abbrev hi3_outer_pred (s : Nat) (prefix : List Nat)\n    (row : EndpointRow) : Prop :=\n  phase26PrefixPossible (prefix++row.1)=true →\n    prefix++row.1∈highThreePredecessorRows s\n\n";
 for(const t of model.transitions){
  const name="hi3_step_"+t.id;
  added+=emit(name,"private theorem "+name+" :\n    prefixPortTransitions "+t.y+" "+lit(t.seed)+" "+params(t.parameters)+"="+edgeLit(t.edges)+" := by\n  decide +kernel\n","one_cell",t.id);
 }
 const split=(edges,terms)=>{
  let text="  intro edge hedge\n";
  if(!edges.length)return text+"  cases hedge\n";
  text+="  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge\n";
  text+="  rcases hedge with "+edges.map(()=>"rfl").join(" | ")+"\n";
  if(edges.length===1)return text+"  exact "+terms[0]+"\n";
  return text+terms.map(t=>"  · exact "+t+"\n").join("");
 };
 for(const c of model.cores){
  const name="hi3_empty_"+c.id,tail="("+lit(c.prefix.slice(1))+"++tail)";
  let text="private theorem "+name+" (tail : List Nat) :\n    PrefixPortCover ("+lit(c.prefix)+"++tail) "+lit(c.seed)+" "+params(c.parameters)+"\n      (fun _ => False) := by\n";
  text+="  refine prefix_cons_cover_of_edges "+c.prefix[0]+" "+tail+" "+lit(c.seed)+" "+params(c.parameters)+"\n    "+edgeLit(c.children.map(x=>x.edge))+" (fun _ => False) hi3_step_"+c.transition+" ?_\n";
  text+=split(c.children.map(x=>x.edge),c.children.map(x=>"hi3_empty_"+x.core+" ("+lit(x.extra)+"++tail)"));
  added+=emit(name,text,"shared_empty_prefix",c.id);
 }
 for(const x of model.excluded){
  const name="hi3_excluded_"+x.id,w=lit(x.word);
  let text="private theorem "+name+" (rows : List (List Nat)) :\n    phase26PrefixPossible "+w+"=true → "+w+"∈rows := by\n";
  text+="  exact hi3_row_of_empty "+w+" rows\n";
  for(const r of x.roots)text+="    (hi3_raw_empty_of_ports "+w+" [] 0 0 0 "+r.port+" 0\n      (hi3_empty_"+r.core+" "+lit(r.suffix)+"))\n";
  added+=emit(name,text,"excluded_outer_word",x.id);
 }
 for(const l of model.leaves.filter(x=>x.kind==="allowed")){
  const name="hi3_allowed_"+l.id,w=lit(l.word);
  added+=emit(name,"private theorem "+name+" :\n    phase26PrefixPossible "+w+"=true → "+w+"∈highThreePredecessorRows "+l.side+" := by\n  intro _\n  decide +kernel\n","allowed_outer_word",l.id);
 }
 const pred=(side,prefix)=>"(hi3_outer_pred "+side+" "+lit(prefix)+")";
 const leafTerm=p=>{
  const l=model.leaves[p.leaf],proof=l.kind==="allowed"?"hi3_allowed_"+l.id:"(hi3_excluded_"+l.excluded+" (highThreePredecessorRows "+l.side+"))";
  return "prefix_nil_cover "+lit(p.seed)+" "+params(p.parameters)+"\n      "+pred(p.side,p.prefix)+" "+proof;
 };
 const childTerm=(side,prefix,ref)=>{
  if(ref.kind==="empty"){
   const c=model.cores[ref.core],ys=c.prefix.concat(ref.suffix);
   return "hi3_cover_false_elim "+lit(ys)+" "+lit(c.seed)+" "+params(c.parameters)+"\n      "+pred(side,prefix)+" (hi3_empty_"+ref.core+" "+lit(ref.suffix)+")";
  }
  const child=model.paths[ref.path];
  return child.kind==="leaf"?leafTerm(child):"hi3_path_"+ref.path;
 };
 for(const p of model.paths.filter(x=>x.kind==="cons")){
  const name="hi3_path_"+p.id;
  let text="private theorem "+name+" :\n    PrefixPortCover "+lit(p.ys)+" "+lit(p.seed)+" "+params(p.parameters)+"\n      "+pred(p.side,p.prefix)+" := by\n";
  text+="  refine prefix_cons_cover_of_edges "+p.ys[0]+" "+lit(p.ys.slice(1))+" "+lit(p.seed)+" "+params(p.parameters)+"\n    "+edgeLit(p.children.map(c=>c.edge))+" "+pred(p.side,p.prefix)+" hi3_step_"+p.transition+" ?_\n";
  text+=split(p.children.map(c=>c.edge),p.children.map(c=>childTerm(p.side,p.prefix.concat(c.edge[0]),c.reference)));
  added+=emit(name,text,"outer_path",p.id);
 }
 const oldBody="by\n  have hCases : s=0 ∨ s=1 := by omega\n  rcases hCases with rfl | rfl <;> decide +kernel";
 if(oldSource.split(oldBody).length!==2)throw Error("Exact failed body occurrence");
 const rootTerms=model.roots.map(r=>{if(r.reference.kind!=="path")throw Error("Positive outer root");return "hi3_path_"+r.reference.path;});
 const newBody="by\n  have hCases : s=0 ∨ s=1 := by omega\n  rcases hCases with rfl | rfl\n"+
  "  · exact hi3_filter_check_of_ports highThreeTargetPrefix [] 1 0 0 0 7\n"+
  "      (highThreePredecessorRows 0) phase26PrefixPossible "+rootTerms[0]+"\n"+
  "  · exact hi3_filter_check_of_ports highThreeTargetPrefix [] 1 0 0 1 8\n"+
  "      (highThreePredecessorRows 1) phase26PrefixPossible "+rootTerms[1];
 const marker="/-- Two finite checks, indexed by the actual reflected phase28 image port.";
 const at=oldSource.indexOf(marker);if(at<0)throw Error("Exact insertion boundary");
 const importLine="import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedDAGCoverage\n";
 let current=oldSource.slice(0,at)+added+oldSource.slice(at);
 current=current.replace(oldBody,newBody);
 current=current.replace("import Init.Data.List.TakeDrop\n",importLine+"import Init.Data.List.TakeDrop\n");
 const reverse=current.replace(importLine,"").replace(newBody,oldBody).replace(added,"");
 if(reverse!==oldSource)throw Error("Whole exact inverse");
 const theoremNames=Array.from(current.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm),m=>m[1]);
 const auditNames=Array.from(current.matchAll(/^#print axioms ([A-Za-z0-9_]+)$/gm),m=>m[1]);
 if(theoremNames.length!==auditNames.length||new Set(theoremNames).size!==theoremNames.length||
    theoremNames.some(n=>auditNames.filter(a=>a===n).length!==1))throw Error("Complete declaration audits");
 return {source:current,added,old_body:oldBody,new_body:newBody,added_import:importLine,
   declarations:declarations.map(d=>({name:d.name,kind:d.kind,origin:d.origin})),helper_names:helperNames,
   theorem_names:theoremNames,audit_names:auditNames,
   stats:{bytes_characters:current.length,theorems:theoremNames.length,audits:auditNames.length,
    helpers:helperNames.length,one_cell_checks:model.transitions.length,small_membership_checks:model.leaves.filter(x=>x.kind==="allowed").length,
    empty_prefixes:model.cores.length,excluded_words:model.excluded.length,outer_path_lemmas:model.paths.filter(x=>x.kind==="cons").length},
   qualification:"Source-only deterministic proof generation from fixed saved nodes. No Lean, kernel, native or original-log invocation."};
}
