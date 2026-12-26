function verifyOriginal88FiniteMirrorTail(input) {
  const results=[],check=(name,ok)=>results.push({name,passed:!!ok}),eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b));
  const U=new Function(input.byte_utility.raw+";return P196RawDataBytes;")();
  const P=new Function(input.parser.raw+";return {declaration,parseExpression,flattenRight,maskComments};")();
  const id=s=>U.rawIdentity(U.utf8Encode(s));
  function identity(name,raw,pin){const a=id(raw);check(name+".git",a.computed_git_blob===(pin.git_blob||pin.computed_git_blob));check(name+".bytes",pin.bytes===undefined||a.bytes===pin.bytes);check(name+".sha",pin.sha256===undefined||a.sha256===pin.sha256);}
  function spine(x){if(x.kind==="∃")return[{kind:"witness",raw:x.binder},...spine(x.body)];if(x.kind==="∧")return[{kind:"fact",raw:x.left.raw},...spine(x.right)];return[{kind:"fact",raw:x.raw}];}
  const fs=input.files,gs=fs.generic_source.content,as=fs.actual_source.content;
  const types=JSON.parse(fs.types.content),api=JSON.parse(fs.api.content),closure=JSON.parse(fs.closure.content),contract=JSON.parse(fs.contract.content);
  const gn="growing_nine_mirror_boundary_forces_high_output_cut",an="original88_retained_donor_next_cell_fifteen_of_first_bit_zero",pn="original88_retained_donor_next_cell_of_first_bit_zero";
  const gd=P.declaration(gs,gn),ad=P.declaration(as,an),pd=P.declaration(input.parent.source.content,pn);
  const extra=["carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1","columnSum d (((K-1)-1)-1) 6 = 15","columnSum p (((K-1)-1)-1) 6 = 17","carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0","carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0","columnSum a17c (((K-1)-1)-1) 6 = 11","columnSum r16c ((K-1)-1) 6 = 4"];
  const extraNames=["tailQHigh7One","tailDFifteen","tailPSeventeen","tailPHigh7Zero","tailDHigh7Zero","tailAEleven","tailRFour"];

  check("schema",input.schema==="p196-original88-finite-mirror-tail-author-input-v1");
  check("nine_artifacts",Object.keys(fs).length===9);
  for(const[role,f]of Object.entries(fs))identity("artifact."+role,f.content,f);
  identity("parser",input.parser.raw,input.parser);identity("utility",input.byte_utility.raw,input.byte_utility);
  const audits={};
  for(const[kind,d,n,raw]of [["generic",gd,gn,gs],["actual",ad,an,as]]){
    const t=types[kind],ep=api.endpoints.find(x=>x.name===n),au=fs[kind+"_audit"].content;
    const ex=P.declaration(au.replace(/^example(?=\s)/m,"theorem imported_example"),"imported_example");audits[kind]=ex;
    check(kind+".comments",typeof P.maskComments(raw)==="string"&&typeof P.maskComments(au)==="string");
    check(kind+".type_header",t.full_header===d.header);check(kind+".type_result",t.full_result===d.result);eq(kind+".type_arguments",t.arguments,d.arguments);
    check(kind+".api_header",ep.full_header===d.header);check(kind+".api_result",ep.result===d.result);eq(kind+".api_arguments",ep.arguments,d.arguments);
    check(kind+".arity",d.arguments.length===t.explicit_arguments&&ep.explicit_arguments===t.explicit_arguments);
    check(kind+".audit_full_header",ex.header.replace(/^theorem imported_example/,"theorem "+n)===d.header);
    check(kind+".audit_type_header",t.imported_example_header===ex.header.replace(/^theorem imported_example/,"example"));
    check(kind+".audit_import",au.startsWith("import "+t.module+"\n"));
    check(kind+".source_axioms",raw.includes("#print axioms "+n));check(kind+".audit_axioms",au.includes("#print axioms "+n));
    identity(kind+".api_source",raw,ep.source);identity(kind+".api_audit",au,ep.audit);
    const imports=[...raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);eq(kind+".imports",imports,api.imports[t.module]);
    const masked=P.maskComments(raw).replace(/^#print axioms.*$/gm,"");
    check(kind+".one_public",[...masked.matchAll(/^theorem\s+/gm)].length===1);
    check(kind+".ordinary_proof",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra|norm_num)\b/.test(masked));
    check(kind+".no_resource_override",!/\b(?:maxRecDepth|maxHeartbeats|compiler\.extract_closed)\b/.test(masked));
  }
  check("two_full16_18",gd.arguments.length===16&&ad.arguments.length===18&&types.scope.argument_total===34);
  eq("generic_argument_names",gd.arguments.map(x=>x.name),["v","q","V","Q","s","hv","hq","hvG","hWidth","hvq","hs","hsV","hHead","hPrevious","hLow","hHigh"]);
  const genericTypes={hs:"1 ≤ s",hsV:"s ≤ V",hHead:"v 0 ≠ 9",hPrevious:"v (s-1) = 9",hLow:"carry v s = 1",hHigh:"carry v (V-s) = 0",hWidth:"V+1 = Q",hvq:"∀ i, i < Q → nextColumns v V i = q i"};
  for(const[n,t]of Object.entries(genericTypes))check("generic.premise."+n,gd.arguments.find(x=>x.name===n).type===t);
  check("generic.actual_cut_result",gd.result==="carry q (Q-s) = 1");
  check("generic.Foundation_only",api.imports[types.generic.module].length===1&&api.imports[types.generic.module][0]==="P196.Foundations.LychrelDigitSums");
  check("generic.audit_application",audits.generic.proof.includes("exact "+gn+"\n    v q V Q s hv hq hvG hWidth hvq hs hsV hHead hPrevious hLow hHigh"));
  check("actual.audit_application",audits.actual.proof.includes("exact "+an+"\n    t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c\n    hK hRows he hPrefix hwOne"));
  for(const ns of ["DecimalDigits","FoldedDecimal","Lychrel196","SevenColumnProjection","P196Research82.Source35OriginalRowIdentification","ZeroGapTwoElevenIncomingClock","ZeroGapGrowingNineCorridorFirstDeparture"])check("actual.audit_namespace."+ns,fs.actual_audit.content.includes(ns));

  eq("actual.full18_caller",ad.arguments,pd.arguments);
  for(let i=0;i<18;i++)eq("actual.caller."+i,ad.arguments[i],pd.arguments[i]);
  check("actual.free_first_bit",ad.arguments.some(x=>x.name==="u17c"&&x.type==="Nat"));
  check("actual.no_added_guard",!ad.arguments.some(x=>["hD6","hQHigh7","hHead","hTail","hr","hT110"].includes(x.name)||/110/.test(x.type)));
  const a=P.flattenRight(P.parseExpression(pd.result).root,"∧"),b=P.flattenRight(P.parseExpression(ad.result).root,"∧");
  check("outer15",a.length===15&&b.length===15);
  for(let i=0;i<14;i++)check("literal_outer."+i,a[i].raw===b[i].raw);
  check("same_u0_guard",a[14].kind==="→"&&b[14].kind==="→"&&a[14].left.raw==="u17c = 0"&&b[14].left.raw===a[14].left.raw);
  const sa=spine(a[14].right),sb=spine(b[14].right);
  check("spine143_to150",sa.length===143&&sb.length===150);
  for(let i=0;i<143;i++)eq("retained_spine."+i,sa[i],sb[i]);
  eq("same_witness_groups",sa.filter(x=>x.kind==="witness"),sb.filter(x=>x.kind==="witness"));
  check("old139_facts",sa.filter(x=>x.kind==="fact").length===139);check("new146_facts",sb.filter(x=>x.kind==="fact").length===146);
  eq("types.parent_spine",types.actual.parent_guarded_spine,sa);eq("types.current_spine",types.actual.guarded_spine,sb);
  eq("types.seven_new_fields",types.actual.new_physical_fields,extra);
  for(let i=0;i<7;i++)check("new_physical_field."+i,sb[143+i].raw===P.parseExpression(extra[i]).root.raw);
  check("only_result_append",ad.result===pd.result.slice(0,-3)+" ∧\n        "+extra.join(" ∧\n        ")+")))");
  const ctor=pr=>pr.slice(pr.lastIndexOf("  exact ⟨d,"));
  const parseC=s=>s.slice(s.indexOf("⟨")+1,s.lastIndexOf("⟩")).split(",").map(x=>x.trim());
  const oldC=ctor(pd.proof),newC=ctor(ad.proof),oldTerms=parseC(oldC),newTerms=parseC(newC);
  check("constructor151_to158",oldTerms.length===151&&newTerms.length===158);
  for(let i=0;i<151;i++)check("retained_constructor."+i,oldTerms[i]===newTerms[i]);
  eq("new_seven_constructor_terms",newTerms.slice(151),extraNames);

  check("same_parent_destructure",ad.proof.includes("obtain ⟨"+oldTerms.join(", ")+"⟩ := hNextCell huZero"));
  check("parent_called_once",ad.proof.split(pn).length-1===1);check("generic_called_once",ad.proof.split(gn).length-1===1);
  check("parent_application_all18",ad.proof.includes(pn+"\n      t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c\n      hK hRows he hPrefix hwOne"));
  check("clock_copied",ad.proof.includes("have tailClockCopy := dep_hclock"));
  check("clock_actual_G",ad.proof.includes("rcases tailClockCopy with ⟨_, _, _, tailVG, _, _⟩"));
  check("actual_v0_from_head",ad.proof.includes("(List.cons.inj dep_hvHead).1"));
  check("same_growing_join_applied",ad.proof.includes("dep_hvAdm dep_hqAdm tailVG dep_hVQ dep_hvq"));
  check("same_previous_low_high",ad.proof.includes("(by decide) (by omega) tailVNotNine cellVNine cellVLow7 cellVHigh7Zero"));
  check("actual_parent_D15_implication",ad.proof.includes("cellD15High7Zero tailDFifteen"));
  const localForm=s=>s.replace(/\b(p|q|v|V)\b/g,x=>({p:"dep_p",q:"dep_q",v:"dep_v",V:"dep_V"})[x]);
  const canonical=s=>P.parseExpression(s).root.raw.replace(/\s+/g," ").trim();
  for(let i=0;i<7;i++){
    const marker="have "+extraNames[i]+" :",start=ad.proof.indexOf(marker),end=ad.proof.indexOf(" :=",start);
    check("actual.typed."+extraNames[i],start>=0&&end>start&&canonical(ad.proof.slice(start+marker.length,end))===canonical(localForm(extra[i])));
  }
  for(const key of ["source","audit","types","api"])identity("parent."+key,input.parent[key].content,input.parent[key]);
  check("parent_d1f140",input.parent.source.git_blob==="d1f140f1034e85047d3d9d053500c12c9b85b035");
  check("parent840",input.parent.author_checks===840);check("parent577",input.parent.independent_checks===577&&input.parent.independent_index==="212f084c0136d98ac612f0a1facb54b4cab41825");
  check("parent_unchanged",input.parent.modified===false);
  check("api_parent_full18",api.public_parent.full_header===pd.header&&api.public_parent.explicit_arguments===18);

  const snippets={
    carry_bit:"have hqBit := carry_bounded q Q hq.2.2.1 (Q-s) (Nat.sub_le Q s)",
    positive_previous:"have hPreviousNext : i-1+1 = i := by omega",
    reflected_previous:"have hPreviousReflect : V-1-(i-1) = V-i := by omega",
    delayed_nine:"have hDelay : extended v V (V-i) = 9 := by",
    physical_delay:"rw [hPreviousNext, hPreviousReflect, hPrevious, hHigh] at h",
    emission:"have hEmission : q i = (v i + 1) % 10 + 9 := by",
    same_join:"simpa only [hLow, hDelay] using hj.symm.trans h",
    output_backward:"rw [hQHigh, hQReflect] at hqUpper",
    v_bound:"have hvBound := hv.2.2.1 i hiV",
    actual_step:"exact ⟨hvNine, hvNextLow, hvNextHigh, hqNextHigh⟩",
    finite_prop:"have hprop : ∀ j, s+j ≤ V →",
    actual_base:"exact ⟨hPrevious, hLow, hHigh, hqZero⟩",
    induction_guard:"obtain ⟨hPrevious, hLow, hHigh, hQHigh⟩ := ih (by omega)",
    finite_last:"have hFinal := hprop (V-s) (by omega)",
    last_index:"have hEndIndex : s+(V-s) = V := by omega",
    last_value:"have hLast : v (V-1) = 9 := hFinal.1",
    symmetry:"simpa only [Nat.sub_zero] using hv.2.2.2.1 0 hVPositive",
    contradiction:"exact hHead (hSymmetric.trans hLast)"
  };
  for(const[n,s]of Object.entries(snippets))check("generic.proof."+n,gd.proof.includes(s));
  check("no_false_terminal_carry",!gd.proof.includes("hTerminalZero"));
  check("one_induction",(gd.proof.match(/induction j with/g)||[]).length===1);
  check("no_donor_application",!gd.proof.includes(input.donor.name));
  for(const[n,c]of [["carry_bounded",3],["folded_delay_update",1],["folded_emission_overflow",1],["folded_carry_transition",3]])check("generic.calls."+n,gd.proof.split(n).length-1===c);
  const foundation=input.source_closure_bodies["P196.Foundations.LychrelDigitSums"];
  check("four_foundation_interfaces",api.foundation_interfaces.length===4);
  for(const row of api.foundation_interfaces){const fd=P.declaration(foundation,row.name);check("foundation."+row.name+".header",fd.header===row.full_header);check("foundation."+row.name+".arity",fd.arguments.length===row.explicit_arguments);}
  identity("donor_source",input.donor.source.content,input.donor.source);
  const dd=P.declaration(input.donor.source.content,input.donor.name);
  check("donor_header",dd.header===input.donor.full_header&&api.induction_reference.full_header===dd.header);
  check("donor_opposite_ports",dd.header.includes("carry v 5 = 0")&&dd.header.includes("carry v (V-5) = 1"));
  check("donor_terminal_argument",dd.proof.includes("have hTerminalZero : carry v V = 0"));
  check("donor_unmodified",input.donor.modified===false&&input.donor.public_theorem_applied===false);

  const pool=input.source_closure_bodies;check("union29",Object.keys(pool).length===29&&closure.nodes.length===29);
  check("actual_root",closure.root===types.actual.module&&pool[types.actual.module]===as);
  check("generic_root",pool[types.generic.module]===gs);
  const edges=[];
  for(const node of closure.nodes){
    const raw=pool[node.module];check("closure.body."+node.module,typeof raw==="string");if(typeof raw!=="string")continue;
    identity("closure.identity."+node.module,raw,node);
    const im=[...raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);eq("closure.imports."+node.module,im,node.imports);
    for(const to of im.filter(x=>/^P196(?:\.|Research)/.test(x))){check("closure.exists."+node.module+"->"+to,typeof pool[to]==="string");edges.push({from:node.module,to});}
  }
  check("closure42",edges.length===42&&closure.project_edge_count===42);eq("closure.edges",edges,closure.edges);
  const order=closure.topological_order;check("closure.order_members",order.length===29&&new Set(order).size===29&&Object.keys(pool).every(x=>order.includes(x)));
  for(const e of edges)check("closure.order."+e.from+"->"+e.to,order.indexOf(e.to)<order.indexOf(e.from));
  check("generic_two_node_closure",closure.per_root[types.generic.module].nodes.length===2&&closure.per_root[types.generic.module].edges===1);
  check("closure_f2aad",closure.nodes.find(x=>x.module==="P196Research82.Source35OriginalRowIdentification").git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4");
  check("no_babc",!closure.nodes.some(x=>x.git_blob==="babc3348d95c38e983c948a7913ece850b6a7bda"));
  check("no_conditional14",!closure.nodes.some(x=>x.git_blob==="628d86cece4dae89289d995aab9397e9b25a0863"));
  const ds=input.external_dependency_status;
  check("known_f2aad_failure_recorded",ds.selected_source==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"&&ds.status==="KNOWN_NATIVE_FAILURE_IN_MANAGER82_R1_CONTEXT");
  check("external_repair_not_duplicated",ds.repair_owner==="external295"&&ds.selected_source_unchanged===true&&ds.new_object_observed===false);
  const inv=input.complete_inverse;identity("inverse_whole",JSON.stringify(inv,null,2)+"\n",input.complete_inverse_identity);
  const pairs=[...inv.files,...inv.header_correspondences,inv.constructor_correspondence,inv.induction_reference];check("inverse14_pairs",pairs.length===14);
  let stages=0;
  for(const p of pairs){
    identity("inverse."+p.label+".before",p.before,p.before_identity);identity("inverse."+p.label+".after",p.after,p.after_identity);
    let s=p.before,ok=true;
    for(const t of p.stages){ok=ok&&Number.isInteger(t.offset)&&t.offset>=0&&s.slice(t.offset,t.offset+t.before.length)===t.before;s=s.slice(0,t.offset)+t.after+s.slice(t.offset+t.before.length);stages++;}
    check("inverse."+p.label+".forward",ok&&s===p.after);
    for(const t of [...p.stages].reverse()){ok=ok&&s.slice(t.offset,t.offset+t.after.length)===t.after;s=s.slice(0,t.offset)+t.before+s.slice(t.offset+t.after.length);}
    check("inverse."+p.label+".reverse",ok&&s===p.before);
  }

  check("inverse16_stages",stages===16&&inv.counts.stages===16&&inv.counts.positions===16);
  for(const p of inv.files)check("inverse.selected."+p.role,p.before===""&&p.after===fs[p.role].content);
  check("inverse.parent_full18",inv.header_correspondences[1].before===pd.header&&inv.header_correspondences[1].after===ad.header);
  check("inverse.generic_audit",inv.header_correspondences[0].before===gd.header&&inv.header_correspondences[0].after===types.generic.imported_example_header);
  check("inverse.actual_audit",inv.header_correspondences[2].after===types.actual.imported_example_header);
  check("inverse.full_constructor",inv.constructor_correspondence.before===oldC&&inv.constructor_correspondence.after===newC);
  eq("inverse.old_names",inv.constructor_correspondence.old_terms,oldTerms);eq("inverse.new_names",inv.constructor_correspondence.new_terms,newTerms);
  check("inverse.reference_complete",inv.induction_reference.before===input.donor.source.content&&inv.induction_reference.after===gs&&inv.induction_reference.operational_source_mutation===false);
  check("no_proof_correction",inv.source_proof_corrections.length===0&&inv.existing_accepted_source_edits===false);
  const creation=inv.files.find(x=>x.role==="generic_source"),early=creation.stages[0].after,annotation=creation.stages[1];
  identity("early_generic",early,inv.source_annotation_history.early_generic_source);
  check("annotation_exact",annotation.before==="terminal-carry conclusion"&&annotation.after==="terminal-carry argument");
  const ed=P.declaration(early,gn);check("annotation_header_unchanged",ed.header===gd.header);check("annotation_proof_unchanged",ed.proof===gd.proof);
  check("contract_actual_no_new_caller",contract.actual.caller_premises_added===0);
  eq("contract_actual_callers",contract.actual.caller,ad.arguments);
  eq("contract_generic_callers",contract.generic.arguments,gd.arguments);
  check("contract151_to158",contract.actual.parent_constructor_terms===151&&contract.actual.current_constructor_terms===158);
  check("contract_same_distinct_rows",contract.actual.same_rows.includes("distinct physical rows"));
  check("contract_no_false_terminal_argument",contract.generic.finite_end.includes("symmetry"));
  for(const[k,v]of Object.entries(contract.boundaries))check("boundary."+k,v===false);
  for(const[k,v]of Object.entries(input.operations))check("operation."+k,v===false);
  check("runtime_null",contract.native_run===null&&contract.runtime_base===null&&contract.provider_carrier===null);
  check("manual_nine_sections",input.mathematical_read.length===9);
  const s=input.symbolic_ports;
  check("delay_from_actual_ports",(s.previous+s.high_v)%10===s.delayed&&s.delayed===9);
  check("mirror_next_low",Math.floor((s.forced_v+s.low_v)/10)===s.next_low_v&&s.next_low_v===1);
  check("mirror_next_high",Math.floor((s.forced_v+s.next_high_v)/10)===s.high_v&&s.high_v===0);
  check("output_next_high",Math.floor((s.forced_q+s.next_high_q)/10)===s.contrary_high_q&&s.contrary_high_q===0);
  check("actual_head_not_nine",s.actual_head===10&&s.actual_head!==9);
  check("actual_D_from_qhigh",s.actual_d6-14===1);check("actual_P_from_D",s.actual_p6===s.actual_d6+2);
  check("actual_A_from_D",s.actual_a6+19===2*s.actual_d6);check("actual_R_from_A",s.actual_r6+7===s.actual_a6);
  check("not_scalar_enumeration",s.scalar_enumeration===false);
  const failed=results.filter(x=>!x.passed);
  return{status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",checks:results.length,failed,scope:{new_sources:2,public_endpoints:2,explicit_arguments:[16,18],argument_total:34,retained_witnesses:12,retained_actual_facts:139,new_actual_facts:7,old_constructor_terms:151,new_constructor_terms:158,source_nodes:29,source_edges:42},inverse:{full_pairs:14,complete_creations:9,stages,positions:stages},dependency_status:ds.status,native_executed:false,scalar_census:false,results};
}
