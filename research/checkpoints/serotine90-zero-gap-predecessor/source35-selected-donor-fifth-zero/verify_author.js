"use strict";
function verifySelectedDonorFifthZero(input) {
  const checks=[];
  const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const U=Function(input.byte_utility+";return P196RawDataBytes;")();
  function identity(s){const v=U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));return {git_blob:v.computed_git_blob,bytes:v.bytes,sha256:v.sha256};}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const occ=(s,x)=>s.split(x).length-1;
  const parse=k=>JSON.parse(input.files[k].content);
  function args(h){
    let i=h.indexOf("\n"),names=[];
    while(i<h.length){while(/\s/.test(h[i]||"")&&i<h.length)i++;if(h[i]===":")return names;
      if(h[i]!=="(")throw Error("public binder");
      const st=++i;let depth=1;while(i<h.length&&depth){if(h[i]==="(")depth++;if(h[i]===")")depth--;i++;}
      const b=h.slice(st,i-1);names.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));}
    throw Error("public result");
  }
  const api=parse("api"),types=parse("types"),cl=parse("closure"),contract=parse("contract"),inv=input.complete_inverse;
  const source=input.files.source.content,audit=input.files.audit.content;
  const header=api.full_public_header,parentHeader=input.parent.full_header;
  const module="P196.Actual196NongrowthAdjacency.ZeroGapSource35SelectedDonorFifthZero";
  const parentModule="P196.Actual196NongrowthAdjacency.ZeroGapSource35FourteenParentFifthContext";
  const supplierModule="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine";
  const name="source35_selected_nongrowing_donor_fifth_parameter_zero";
  const parentName="source35_selected_nongrowing_donor_fifth_context_incoming_nine";
  const expectedArgs=["T","L","e","q","z","y","x","r","hT","hq","hDonor","hq4","he"];
  check("input exact schema",input.schema==="p196-source35-selected-donor-fifth-zero-author-input-v1");
  check("frozen byte utility",identity(input.byte_utility).git_blob===input.byte_utility_source&&input.byte_utility_source==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  check("seven complete files",Object.keys(input.files).length===7);
  for(const [key,f]of Object.entries(input.files)){
    check("full byte identity "+key,eq(identity(f.content),{git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256}));
    check("checkpoint source path "+key,f.path.startsWith("research/checkpoints/serotine90-zero-gap-predecessor/source35-selected-donor-fifth-zero/")&&!f.path.includes(".."));
  }
  check("exact selected new source",input.files.source.git_blob==="e90d84c99842b5ef2a448620388a66fe9092a1ad");
  check("one full13 endpoint",api.full_explicit_arguments===13&&types.full_explicit_arguments===13);
  check("literal thirteen caller names",eq(args(header),expectedArgs)&&eq(api.argument_names,expectedArgs)&&eq(types.argument_names,expectedArgs));
  check("complete source/public type match",types.full_public_header===header&&occ(source,header+" := by")===1);
  check("explicit exact delimiter",api.delimiter===" := by"&&types.delimiter===" := by");
  check("same original parent caller",eq(args(parentHeader),expectedArgs)&&header.slice(header.indexOf("\n"),header.indexOf(" :\n"))===parentHeader.slice(parentHeader.indexOf("\n"),parentHeader.indexOf(" :\n")));
  const renamed=parentHeader.replace(parentName,name);
  check("full parent result retained as literal prefix",header.startsWith(renamed+" ∧\n"));
  check("exact five appended clauses",header.slice(renamed.length)===" ∧\n      e = 0 ∧\n      columnSum r (L-1) 4 = 9 ∧\n      columnSum q L 4 = 2 ∧\n      columnSum d (L-1) 4 = 9 ∧\n      carry (columnSum d (L-1)) ((L-1)-5) = 1");
  check("SAME retained parent source",identity(input.parent.source).git_blob==="fa938f844e146c10d8a48efda000803d9eb97cfb"&&eq(identity(input.parent.source),input.parent.source_identity));
  check("parent literal complete header",occ(input.parent.source,parentHeader+" := by")===1);
  check("parent full imported audit still exact",input.parent.audit.includes(parentHeader.replace(/^theorem \S+/,"example")+" := by"));
  check("parent immutable403 index",identity(input.parent.index).git_blob===input.parent.parent_packet_immutable_index&&input.parent.parent_packet_immutable_index==="856c039c2afc07df5e36c2dad9bb7ac95c6a7ceb");
  check("parent/API complete pin",eq(api.retained_parent.source,identity(input.parent.source))&&api.retained_parent.full_header===parentHeader);
  const example=header.replace(/^theorem \S+/,"example")+" := by\n  exact "+module+"."+name+" "+expectedArgs.join(" ");
  check("complete imported example",occ(audit,example)===1&&(audit.match(/^example\b/gm)||[]).length===1);
  check("audit sole new module import",eq(audit.match(/^import .+$/gm),["import "+module]));
  check("complete axiom commands",occ(source,"#print axioms "+name+"\n")===1&&occ(audit,"#print axioms "+module+"."+name+"\n")===1);
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 2000000"])
    check("literal source/audit option "+option,source.includes("set_option "+option+"\n")&&audit.includes("set_option "+option+"\n"));
  check("new source no unsafe proof placeholder",!/\b(sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe|opaque|variable|variables)\b/m.test(source));
  check("only one new theorem/no helper reproof",(source.match(/^theorem\b/gm)||[]).length===1&&!/^private theorem\b/m.test(source));
  check("selected exact-nine supplier source",identity(input.selected_supplier.source).git_blob==="6c9d1f31a4503fa309e3acdd3f5b0e1990d6cd1d");
  check("supplier exact public header",occ(input.selected_supplier.source,input.selected_supplier.full_header+" := by")===1);
  check("supplier full9",args(input.selected_supplier.full_header).length===9);
  check("supplier complete API/type body",types.exact_nine_supplier.full_public_header===input.selected_supplier.full_header&&api.selected_exact_nine_supplier.full_header===input.selected_supplier.full_header);
  check("supplier selected SAME d fifth conclusion",input.selected_supplier.full_header.endsWith("e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9"));
  check("no first-departure dependency or invented induction",!source.includes("FirstDeparture")&&!/\binduction\b/.test(source));
  const oldTerms=["hDonorOld","hr4Old","d","hd","hdAdm","hdNG","hdWidth","hdr","hdPrefix","hdLow","hdHigh"];
  const newTerms=[...oldTerms,"he0","hr4","hq4two","hd4","hdh5"];
  check("exact11 parent constructor names",eq(types.old_constructor_terms,oldTerms)&&eq(inv.old_constructor_terms,oldTerms)&&eq(input.parent.constructor_terms,oldTerms));
  check("exact16 result constructor names",eq(types.new_constructor_terms,newTerms)&&eq(inv.new_constructor_terms,newTerms));
  const obtain=/obtain ⟨([\s\S]*?)⟩ :=\n    source35_selected_nongrowing_donor_fifth_context_incoming_nine/.exec(source);
  check("exact retained parent tuple extraction",!!obtain&&eq(obtain[1].split(",").map(x=>x.trim()),oldTerms));
  const returned=/  exact ⟨([\s\S]*?)⟩\n\n#print/.exec(source);
  check("complete SAME constructor preserved",!!returned&&eq(returned[1].split(",").map(x=>x.trim()),newTerms));
  check("complete full13 parent call unchanged",source.includes("source35_selected_nongrowing_donor_fifth_context_incoming_nine\n      T L e q z y x r hT hq hDonor hq4 he"));
  check("full9 call uses SAME d/k/width",source.includes("actual196_five_two_seven_nine_fifth_exact_nine\n      (T-18) d (L-1) hd (by omega) hd0 hd1 hd2 hd3"));
  const exactExtract=/obtain ⟨(_p,[\s\S]*?)⟩ :=\n    actual196_five_two_seven_nine_fifth_exact_nine/.exec(source);
  check("exact-nine three witnesses/nineteen fields",!!exactExtract&&exactExtract[1].split(",").length===22&&exactExtract[1].trim().endsWith("hd4"));
  check("literal copied width bound body",occ(source,inv.copied_width_proof.body)===1&&occ(input.parent.source,inv.copied_width_proof.body)===1);
  check("copied width source identity",eq(inv.copied_width_proof.source,identity(input.parent.source)));
  for(const frag of [
    "have hL6 : 6 ≤ L := by omega",
    "have hdl4 : carry (columnSum d (L-1)) 4 = 0 :=",
    "have hdh4 : carry (columnSum d (L-1)) ((L-1)-4) = 1 :=",
    "have hdh5Bound : carry (columnSum d (L-1)) ((L-1)-5) ≤ 1 :=",
    "carry_bounded (columnSum d (L-1)) (L-1) hdAdm.2.2.1",
    "((L-1)-5) (Nat.sub_le (L-1) 5)",
    "have htransition := (folded_carry_transition",
    "(columnSum d (L-1)) (L-1) 4 (by omega) hdAdm.2.2.2.1).2",
    "have hindex : (L-1)-1-4 = (L-1)-5 := by omega",
    "rw [hindex, hd4, hdh4] at htransition",
    "have hdh5 : carry (columnSum d (L-1)) ((L-1)-5) = 1 := by omega",
    "have hem := folded_emission_no_overflow",
    "(columnSum d (L-1)) (L-1) 4 (by omega) hdAdm.2.2.2.1 hdNG",
    "rw [hdr 4 (by omega), hindex, hd4, hdl4, hdh5] at hem",
    "have he0 : e = 0 := by omega",
    "have hq4two : columnSum q L 4 = 2 := by omega"
  ])check("physical width/carry/emission boundary "+frag.split("\n")[0],source.includes(frag));
  check("complete retained donor definition38",types.inherited_definition.local_name==="DonorNongrowingRows"&&types.inherited_definition.declaration.split(" ∧\n").length===38);
  check("literal inherited donor definition",occ(input.source_closure_bodies[types.inherited_definition.module],types.inherited_definition.declaration)===1);
  check("complete source graph23/33",cl.nodes.length===23&&cl.node_count===23&&cl.edges.length===33&&cl.edge_count===33);
  check("complete graph body pool",Object.keys(input.source_closure_bodies).length===23);
  check("explicit standard-library boundary",eq(cl.external_toolchain_imports,["Std"])&&cl.toolchain==="leanprover/lean4:v4.19.0");
  const pos=new Map(cl.nodes.map((n,i)=>[n.module,i])),edges=[];
  for(const [i,n]of cl.nodes.entries()){
    const b=input.source_closure_bodies[n.module],imports=[...b.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]);
    check("graph exact body "+n.module,eq(identity(b),n.source));
    check("graph literal imports "+n.module,eq(imports,n.imports));
    check("graph dependency order "+n.module,n.topological_ordinal===i&&imports.every(x=>x==="Std"||pos.has(x)&&pos.get(x)<i));
    check("graph no new runtime authority "+n.module,n.current_runtime_authority===null);
    edges.push(...imports.filter(x=>x!=="Std").map(x=>({from:n.module,to:x})));
  }
  check("all graph edges complete",eq(edges,cl.edges));
  check("API closure literal identity",eq(api.source_closure,identity(input.files.closure.content)));
  check("new direct imports only parent/exact-nine",eq(cl.nodes.at(-1).imports,[parentModule,supplierModule]));
  check("selected inherited parent untouched",input.source_closure_bodies[parentModule]===input.parent.source);
  check("selected inherited exact-nine untouched",input.source_closure_bodies[supplierModule]===input.selected_supplier.source);
  check("source/audit API exact pins",eq(api.source,identity(source))&&eq(api.full_audit,identity(audit)));
  check("no caller age/bit/palindrome added",eq(args(header),expectedArgs)&&!header.includes("Palindrome")&&!header.includes("(hL"));
  check("global12 remains explicitly unresolved",api.original_global_caller.arity===12&&api.original_global_caller.modified===false&&api.original_global_caller.selected_branch_projection_proved===false);
  check("full selected context still public",header.includes("(hT : 110 ≤ T)")&&header.includes("(hDonor : DonorNongrowingRows T L q z y x r 0 1 1 1)")&&header.includes("(hq4 : columnSum q L 4 = 2+9*e) (he : e ≤ 1)"));
  check("new native/runtime null",Object.values(api.runtime_authority).every(x=>x===null)&&Object.values(contract.new_runtime).every(x=>x===null));
  check("no native/provider/ref execution",Object.values(input.operations).every(x=>x===0));
  check("bounded duplicate-search qualification",contract.duplicate_check.scope===input.duplicate_scope.qualification&&contract.duplicate_check.scope.includes("not a repository-wide absence claim"));
  check("no original81 explicit e13-zero result in held source",!/\be13\s*(?:=\s*0|≠\s*1|<\s*1)/.test(input.duplicate_scope.original81_source));
  check("held Source35 scope exact count",Object.keys(input.duplicate_scope.held_source35_bodies).length===11);
  check("held Source35 no exact e13-zero public token",Object.values(input.duplicate_scope.held_source35_bodies).every(b=>!/\be13\s*(?:=\s*0|≠\s*1|<\s*1)/.test(b)));
  check("original fifth supplier retains conditional e0",input.duplicate_scope.source35_fifth.includes("(e=0 ∧ w=1 → carry a (L-5)=1)"));
  check("full inverse identity",eq(identity(JSON.stringify(inv,null,2)+"\n"),input.complete_inverse_identity));
  check("seven complete creation pairs",inv.pairs.length===7&&inv.whole_file_pairs===7&&inv.creation_stages===7);
  for(const pair of inv.pairs){
    const f=input.files[pair.key];
    check("whole creation body "+pair.key,pair.before===""&&pair.after===f.content&&pair.path===f.path);
    check("creation identity "+pair.key,eq(pair.before_identity,identity(""))&&eq(pair.after_identity,identity(f.content)));
    check("full forward/inverse "+pair.key,pair.forward.before===""&&pair.forward.after===f.content&&pair.inverse.before===f.content&&pair.inverse.after==="");
  }
  let current=parentHeader;
  for(const [i,s]of inv.header_derivation.stages.entries()){
    check("full header stage input "+i,s.before===current);
    if(s.span)check("literal one-span header stage "+i,occ(s.before,s.span.before)===1&&s.before.replace(s.span.before,s.span.after)===s.after);
    else check("literal append header stage "+i,s.before+s.append===s.after);
    current=s.after;
  }
  check("complete two-stage public header derivation",current===header&&inv.header_derivation.stages.length===2);
  check("full public-header inverse",inv.header_derivation.inverse.before===header&&inv.header_derivation.inverse.after===parentHeader);
  check("historical source mutations zero",inv.historical_sources_modified===0);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-source35-selected-donor-fifth-zero-source-checks-v1",status:failed.length?"FAIL":"PASS",check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,qualification:"Pure JavaScript complete-source/API/inverse checks; not Lean elaboration or a global caller projection.",checks};
}
