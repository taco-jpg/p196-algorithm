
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
   const substitutions=Object.fromEntries(definition.args.map((name,i)=>[name,"("+values[i]+")"]));
   const body=definition.body.replace(/[A-Za-z_][A-Za-z0-9_]*/g,token=>substitutions[token]??token);
   result+=current.slice(cursor,match.index)+"("+body+")";cursor=end;pattern.lastIndex=end;
  }
  current=result+current.slice(cursor);
 }
 return current;
}

function verifyComplementaryEntryReview(F,H){
 const checks=[],ck=(id,value)=>checks.push({id,pass:!!value}),j=p=>JSON.parse(F[p]),same=(a,b)=>H.canon(a)===H.canon(b);
 const pin=(p,r)=>{const x=H.fingerprint(F[p]);return x.bytes===r.bytes&&x.sha256===r.sha256&&x.git_blob_sha1===r.git_blob_sha1;};
 const B=j("RAW_GIT_BINDINGS.json"),C=B.current_author_publication,O=B.original_author_publication;
 for(const [prefix,tree,count]of [["original/",B.original_packet,33],["candidate/",B.current_packet,9]]){
  const rows=tree.tree.filter(x=>x.type==="blob");ck(prefix+"untruncated",!tree.truncated);ck(prefix+"count",rows.length===count);
  for(const r of rows){const h=H.fingerprint(F[prefix+r.path]);ck(prefix+r.path,r.mode==="100644"&&r.sha===h.git_blob_sha1&&r.size===h.bytes);}
 }
 for(const [label,actual,expected]of [["original",B.original_commit,O.candidate],["current",B.current_commit,C.candidate],["side",B.current_readback_commit,C.readback]]){
  ck(label+"/raw_commit",actual.sha===expected.commit&&actual.tree.sha===expected.tree&&actual.parents.length===1&&actual.parents[0].sha===expected.parent);
 }
 ck("original_packet_sha",B.original_packet.sha===O.candidate.packet_tree);
 ck("current_packet_sha",B.current_packet.sha===C.candidate.packet_tree);
 ck("current_side_pin",pin("author_readback/CURRENT_SOURCE_READBACK.json",C.readback.source_readback));
 ck("original_side_pin",pin("author_readback/ORIGINAL_SOURCE_READBACK.json",O.readback.source_readback));
 const sp="source/NormalSixteenHighBoundaryComplementaryEntry.lean",ap="source/NormalSixteenHighBoundaryComplementaryEntryAudit.lean";
 const source=F["candidate/"+sp],old=F["original/"+sp],audit=F["candidate/"+ap],ds=decls(source),od=decls(old),da=decls(audit);
 const pd=decls(F["original/parent/source.lean"]),pa=decls(F["original/parent/FullTypeAudit.lean"]),pub=ds.filter(x=>!x.private&&x.kind==="theorem");
 const oldpub=pd.filter(x=>!x.private&&x.kind==="theorem").at(-1),olda=pa.filter(x=>!x.private&&x.kind==="theorem").at(-1);
 const delta=j("candidate/SOURCE_DELTA.json"),scope=j("candidate/SOURCE_SCOPE.json"),types=j("original/PUBLIC_TYPES.json"),templates=j("original/LITERAL_TEMPLATES.json");
 ck("source_pin",pin("candidate/"+sp,C.source));ck("audit_pin",pin("candidate/"+ap,C.audit));
 ck("before_body",F["candidate/history/SOURCE_BEFORE.lean.txt"]===old);
 ck("unique_before_span",old.split(delta.before).length===2);ck("unique_after_span",source.split(delta.after).length===2);
 ck("whole_forward",old.replace(delta.before,delta.after)===source);ck("whole_inverse",source.replace(delta.after,delta.before)===old);
 ck("exact35bytes",H.fingerprint(source).bytes-H.fingerprint(old).bytes===35&&delta.after==="  change B (i + 1) ≤ 6 at bUpper\n"+delta.before);
 ck("entire_audit_exact",audit===F["original/"+ap]);
 ck("eleven_headers",ds.length===11&&same(ds.map(x=>x.header),od.map(x=>x.header)));
 ck("ten_other_declarations",ds.filter((x,i)=>x.block===od[i].block).length===10);
 ck("sole_changed_proof",ds.filter((x,i)=>x.block!==od[i].block).map(x=>x.name).join()==="high_future_two_nines_enter_complementary");
 ck("whole_actual51_proof_exact",pub[2].block===od.find(x=>x.name===pub[2].name).block);
 ck("normalized_alias_at_division",pub[1].body.includes("change B (i + 1) ≤ 6 at bUpper\n  have blAfter")&&pub[1].body.includes("exact equation.trans (Nat.div_eq_of_lt (by omega))"));
 ck("one_direct_import",same(source.match(/^import .*$/gm),["import NormalSixteenMatchedReturnHighBoundary"]));
 ck("audit_direct_import",same(audit.match(/^import .*$/gm),["import NormalSixteenHighBoundaryComplementaryEntry"]));
 ck("explicit_implicit_option",source.includes("set_option autoImplicit false")&&audit.includes("set_option autoImplicit false"));
 ck("no_forbidden_terms",! /\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(source+"\n"+audit));
 ck("no_new_enumeration",! /\b(decide|fin_cases|interval_cases)\b/.test(source));
 ck("three_public_and_literal",pub.length===3&&da.length===3);
 for(let i=0;i<3;i++){
  const p=pub[i],a=da[i],t=telescope(p.header),at=telescope(a.header),m=types.public_interfaces[i];
  ck(p.name+"/arity",t.args.length===[13,14,51][i]&&m.arity===t.args.length);
  ck(p.name+"/whole_source_type",m.complete_source_type.trimEnd()===p.header);
  ck(p.name+"/whole_literal_type",m.complete_literal_type.trimEnd()===a.header);
  ck(p.name+"/literal_arguments",same(t.args,at.args));
  ck(p.name+"/literal_application",compact(a.body).includes("NormalSixteenHighBoundaryComplementaryEntry."+p.name+" "+t.args.join(" ")));
  ck(p.name+"/balanced",balanced(p.header)&&balanced(a.header));
  if(i<2)ck(p.name+"/independent_expansion",compact(expandAliases(p.header.replace("theorem "+p.name,"theorem "+a.name),templates))===compact(a.header));
 }
 for(const name of ["row_bit","row_high","row_low","row_ng","row_grow"])ck("exact_private_copy/"+name,ds.find(x=>x.name===name).block===pd.find(x=>x.name===name).block);
 ck("new_predicate_definition",ds.find(x=>x.name==="ComplementaryPolarityEntry").body.trim()===templates.ComplementaryPolarityEntry.body);
 ck("free_polarity",templates.ComplementaryPolarityEntry.body.includes("b ≤ 1")&&templates.ComplementaryPolarityEntry.body.includes("(b = 0 →"));
 ck("inherited_templates",Object.entries(j("parent_review/LITERAL_TEMPLATES.json")).every(([k,v])=>same(v,templates[k])));
 const ot=telescope(oldpub.header),ol=telescope(olda.header),nt=telescope(pub[2].header),nl=telescope(da[2].header),ps="("+ot.result+") ∧",pl="("+ol.result+") ∧";
 ck("same_source_telescope",nt.telescope===ot.telescope);ck("same_literal_telescope",nl.telescope===ol.telescope);
 ck("entire_source_parent",nt.result.startsWith(ps));ck("entire_literal_parent",nl.result.startsWith(pl));
 const appendix=nt.result.slice(ps.length).trim(),literal=nl.result.slice(pl.length).trim();
 ck("independent_full_appendix_expansion",compact(expandAliases(appendix,templates))===compact(literal));
 ck("eight_original_guards",appendix.startsWith("(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →\n      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 → U 39 = 9 →"));
 ck("two_new_equalities_still_guards",appendix.includes("Q U L (j + 1) = 9 → Q U L (j + 2) = 9 →"));
 ck("same51_parent_application",compact(pub[2].body).includes("NormalSixteenMatchedReturnHighBoundary."+oldpub.name+" "+nt.args.join(" ")));
 ck("same_j_base_projection",pub[2].body.includes("obtain ⟨j,base,after,returned,next,noEleven,highBoundary,run,later⟩ :=")&&pub[2].body.includes("previous.2 q30 u31 q32 u33 q34 q35 u37 u39"));
 ck("same_j_base_return",pub[2].body.includes("refine ⟨j,base,after,returned,next,noEleven,highBoundary,?_,run,later⟩"));
 ck("room_from_existing_high_boundary",pub[2].body.includes("have room : j + 2 < V := (highBoundary high).2.2.2.1"));
 ck("closed_room_lemma_application",pub[2].body.includes("(future_room_from_ancestor V W L j hWV hLW room)")&&ds.find(x=>x.name==="future_room_from_ancestor").header.includes("(room : i + 2 < V) : i + 3 < L"));
 ck("same_returned_future_entry",pub[2].body.includes("_rows,_nonNine,entry,_room,_next,_futureNext⟩ := returned"));
 const scalar=ds.find(x=>x.name==="four_to_six_next_carry");
 ck("scalar_two_exact_equations",scalar.header.includes("(cv : c = b % 10 + (b + x) % 10)")&&scalar.header.includes("(dv : d = (c + 1) % 10 + (c + y) % 10) (small : d ≤ 9)"));
 ck("scalar_normalizes_moduli",scalar.body.includes("rw [bm,bxm] at cv")&&scalar.body.includes("Nat.mod_eq_of_lt"));
 ck("scalar_eight_obstruction",scalar.body.includes("by_cases eight : c = 8")&&scalar.body.includes("rw [eight,last] at dv"));
 ck("scalar_exact_output",scalar.header.endsWith("9 ≤ c ∧ c ≤ 13 ∧ (c + 1) / 10 = 1"));
 ck("first_step_parent_api",pub[0].body.includes("future_entry_high_carry_transition q L i hq hB room hg hB0 entry (Or.inr high)"));
 ck("first_step_explicit_local_bound",pub[0].body.includes("change B (i + 1) = _ at bValue"));
 ck("first_step_smallness_same_history",pub[0].body.includes("(hsmall (i + 1) (by omega))"));
 ck("first_step_C_carry_from_recurrence",pub[0].body.includes("exact equation.trans bounds.2.2"));
 ck("second_step_polarity_from_actual_carry",pub[1].body.includes("let b := carry q (L - (i + 1))"));
 ck("second_step_reflected_carry_transport",pub[1].body.includes("have qhAfter : carry q (L - (i + 2)) = b"));
 ck("second_step_actual_emission",pub[1].body.includes("row_grow q L (i + 1) hq (by omega) hg"));
 ck("second_step_all_entry_ports",pub[1].body.includes("⟨bb,afterNine,qlAfter,qhAfter,bAfter,blAfter,fun _ => clAfter⟩"));
 ck("low_C_at_entry_retained",pub[1].body.includes("⟨b,initial,clAfter,step.1"));
 ck("third_nine_conditional",pub[1].body.includes("intro thirdNine"));
 ck("zero_polarity_condition",pub[1].body.includes("intro zero\n  simpa only [zero,Nat.sub_zero] using cl"));
 const dep=j("original/DEPENDENCY_BINDINGS.json"),sd=decls(F["original/supplier/ComplementaryFutureNineStep.lean"]).find(x=>x.name==="future_nine_step_with_polarity"),sr=j("original/supplier/LEAN_VERIFICATION.json"),srb=j("original/supplier/ORIGINAL_SOURCE_READBACK.json");
 ck("supplier_exact18_header",telescope(sd.header).args.length===18&&sd.header===dep.checked_supplier.complete_public_header.trimEnd());
 ck("supplier_exact_application",compact(pub[1].body).includes(compact(dep.checked_supplier.application)));
 ck("supplier_source_pin",pin("original/supplier/ComplementaryFutureNineStep.lean",sr.source)&&sr.source.sha256===dep.checked_supplier.source.sha256);
 ck("supplier_audit_pin",pin("original/supplier/ComplementaryFutureNineStepAudit.lean",sr.audit));
 ck("supplier_saved_three_stages",sr.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&same(sr.stages.map(x=>x.stage),["compile","official_replay","imported_audit"])&&sr.stages.every(x=>x.returncode===0&&!x.timed_out));
 ck("supplier_same_object",sr.stages.every(x=>same(x.object,sr.object))&&sr.object.sha256===dep.checked_supplier.object.sha256);
 ck("supplier_standard_axioms",same([...sr.axioms].sort(),["Classical.choice","Quot.sound","propext"]));
 for(const name of ["ComplementaryFutureNineStep.lean","ComplementaryFutureNineStepAudit.lean"]){const row=srb.whole_readbacks.find(x=>x.path==="future_step/"+name);ck("supplier_original_whole/"+name,!!row&&row.pass&&row.complete_body&&pin("original/supplier/"+name,row));}
 ck("supplier_original_commit",srb.candidate.commit===dep.checked_supplier.origin.commit);
 const pr=j("parent_review/INDEPENDENT_SOURCE_REVIEW.json");
 ck("genuine_parent_source",pin("original/parent/source.lean",pr.source)&&pr.candidate.commit===scope.current_parent.commit);
 ck("genuine_parent_audit",pin("original/parent/FullTypeAudit.lean",pr.audit));
 ck("genuine_parent_side",pin("parent_review/SOURCE_READBACK.json",B.parent_genuine_review.readback));
 ck("parent_uncompiled_qualified",pr.native_acceptance===false&&pr.new_object===null&&scope.current_parent.compiled===false);
 ck("current_uncompiled_qualified",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_executions===0&&scope.new_object===null);
 ck("static_not_native_failure",delta.no_native_failure_inferred===true&&scope.observed_native_failure===false);
 const a79=j("original/AUTHOR_DATA_REPORT.json"),a104=j("original/history/AUTHOR_104_DRAFT_REPORT.json"),a12=j("candidate/AUTHOR_CURRENT_DELTA_REPORT.json");
 ck("saved_author79",a79.passed===79&&a79.failed===0&&a79.records.every(x=>x.pass));
 ck("saved_author104",a104.passed===104&&a104.failed===0&&a104.records.every(x=>x.pass));
 ck("saved_author12",a12.passed===12&&a12.failed===0&&a12.checks.every(x=>x.pass));
 ck("old_suites_not_rerun",scope.old104_and79_not_rerun&&a79.old104_not_rerun);
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_INDEPENDENT_SOURCE_ONLY_REVIEW":"FAILED_INDEPENDENT_SOURCE_CHECK",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,records:checks,source_only:true,compiled:false,native_executions:0,author_checkers_executed:0,supplier_stages_executed:0};
}
