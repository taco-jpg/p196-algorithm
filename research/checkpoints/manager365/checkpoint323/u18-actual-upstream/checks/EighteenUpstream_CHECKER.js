function check410(I,H,E,R,X,F){
 const checks=[],eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),...(JSON.stringify(a)===JSON.stringify(b)?{}:{actual:a,expected:b})}),yes=(id,v)=>checks.push({id,pass:!!v});
 const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),M=JSON.parse(I.ARGUMENT),S=JSON.parse(I.SUPPLY);
 eq("source.identity",H.ident(I.SOURCE),A.source);
 const own=[...I.SOURCE.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_]\w*)/gm)].map(m=>E.apiDecl(I.SOURCE,m[1],A.source.git_blob));
 const pub=own.filter(d=>!d.declaration.startsWith("private "));
 eq("own.declaration_count",own.length,13);
 eq("own.public_names",pub.map(d=>d.name),["EightEighteenUpstreamData","eight_eighteen_upstream"]);
 eq("own.public_arities",pub.map(d=>d.arity),[7,16]);
 for(const d of A.public.concat(A.private)){
  const x=own.find(v=>v.name===d.name);
  for(const k of ["header","binders","type","args","arity","body","declaration","opens","offset"])eq("own."+d.name+"."+k,x[k],d[k]);
  eq("own."+d.name+".private",x.declaration.startsWith("private "),d.private);
 }
 for(const d of A.imported){
  const source=I.OWNERS[d.source_key],x=E.apiDecl(source,d.name,d.source_identity.git_blob);
  eq("import."+d.name+".source",H.ident(source),d.source_identity);
  for(const k of ["header","binders","type","args","arity","body","declaration","opens","offset","qualified"])eq("import."+d.name+"."+k,x[k],d[k]);
 }
 eq("imported.count",A.imported.length,25);
 const carry=E.apiDecl(I.OWNERS.foundation,"carry",A.carry.source_identity.git_blob);
 eq("carry.exact_owner",carry.declaration,A.carry.declaration.declaration);
 eq("carry.canonical_namespace",carry.qualified,"DecimalDigits.carry");
 eq("join.audit_identity",H.ident(I.JOIN_AUDIT),A.growing_join.carrier);
 eq("join.literal_body_occurrences",I.JOIN_AUDIT.split(A.growing_join.complete_example).length-1,1);
 yes("join.original_axiom_query",I.JOIN_AUDIT.includes("#print axioms "+A.growing_join.qualified));
 eq("join.source_pin_not_invented",A.growing_join.standalone_defining_source_pin,"NOT_HELD_NOT_INVENTED");
 for(const d of A.copied_helpers){
  const actual=own.find(x=>x.name===d.name);
  const donor=E.apiDecl(I.COPY_DONOR,d.name,d.donor.git_blob);
  eq("copy."+d.name+".donor_identity",H.ident(I.COPY_DONOR),{bytes:d.donor.bytes,sha256:d.donor.sha256,git_blob:d.donor.git_blob});
  eq("copy."+d.name+".literal",actual.declaration,donor.declaration);
  eq("copy."+d.name+".api",actual.declaration,d.selected_declaration);
 }
 eq("copy.count",A.copied_helpers.length,6);
 const parse=b=>{const at=R.topBoundary(b,"assign"),h=b.slice(7,at).trim(),c=R.topBoundary(h,"colon");if(at<0||c<0)throw Error("audit boundary");return{block:b,binders:h.slice(0,c).trim(),type:h.slice(c+1).trim(),args:E.binderArgs(h.slice(0,c)),proof:b.slice(at+2).trim().replace(/^by\s*/,"")};};
 const audit=s=>({examples:X(s).map(parse),queries:[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1])});
 const PA=audit(I.PUBLIC),IA=audit(I.IMPORTED),FA=audit(I.FULL);
 const inspect=(d,x,id)=>{
  eq(id+".binders",x.binders,d.binders);
  eq(id+".arguments",x.args,d.args);
  if(d.kind==="def"){
   eq(id+".body_type",norm(x.type),norm(d.qualified+" "+d.args.join(" ")+(d.type==="Prop"?" ↔\n":" =\n")+"("+d.body+")"));
   eq(id+".body_proof",x.proof,d.type==="Prop"?"exact Iff.rfl":"rfl");
  }else{
   eq(id+".full_type",x.type,d.type);
   eq(id+".complete_application",x.proof,"exact "+d.qualified+" "+d.args.join(" "));
  }
 };
 pub.forEach((d,i)=>inspect(d,PA.examples[i],"audit.public."+d.name));
 A.imported.forEach((d,i)=>inspect(d,IA.examples[i],"audit.imported."+d.name));
 eq("audit.public_queries",PA.queries,pub.map(d=>d.qualified));
 eq("audit.imported_queries",IA.queries,A.imported.map(d=>d.qualified).concat([A.growing_join.qualified,"DecimalDigits.carry","DecimalDigits.carry"]));
 eq("audit.join_exact",IA.examples[25].block,A.growing_join.complete_example);
 eq("audit.carry_application_binders",IA.examples[26].binders,"(q : Nat → Nat) (i : Nat)");
 eq("audit.carry_application_type",IA.examples[26].type,"Nat");
 eq("audit.carry_application_proof",IA.examples[26].proof,"exact DecimalDigits.carry q i");
 eq("audit.carry_body_binders",IA.examples[27].binders,"(q : Nat → Nat)");
 eq("audit.carry_body_type",norm(IA.examples[27].type),norm("DecimalDigits.carry q 0 = 0 ∧ ∀ i, DecimalDigits.carry q (i + 1) = (q i + DecimalDigits.carry q i) / 10"));
 eq("audit.carry_body_proof",IA.examples[27].proof,"exact ⟨rfl, fun _ => rfl⟩");
 eq("audit.full_blocks",FA.examples.map(x=>x.block),PA.examples.concat(IA.examples).map(x=>x.block));
 eq("audit.full_queries",FA.queries,PA.queries.concat(IA.queries));
 const inv=a=>({assertions:a.examples.length,binders:a.examples.reduce((n,x)=>n+x.args.length,0),body_assertions:a.examples.filter(x=>x.proof==="exact Iff.rfl"||x.proof==="rfl"||x.proof==="exact ⟨rfl, fun _ => rfl⟩").length,axiom_queries:a.queries.length});
 for(const [key,ad,body]of [["public",PA,I.PUBLIC],["imported",IA,I.IMPORTED],["full",FA,I.FULL]]){
  eq("audit."+key+".inventory",inv(ad),A.inventories[key]);
  eq("audit."+key+".identity",H.ident(body),A.audits[key]);
  eq("audit."+key+".imports",[...body.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[A.module]);
  yes("audit."+key+".canonical_carry_query",!body.includes("#print axioms FoldedDecimal.carry"));
 }
 const main=pub.find(d=>d.name==="eight_eighteen_upstream"),data=pub.find(d=>d.name==="EightEighteenUpstreamData");
 const fields=F.rightSpineFields(data.body,R.maskLeanPreservingLength);
 eq("data.field_count",fields.length,30);
 eq("data.literal_fields",fields,A.data_fields);
 eq("main.input_names",main.args,["L","W","P","a","r","u","v","q","h","p","g","b","system","joined","incoming","eighteen"]);
 eq("main.supply_binders",main.binders,S.binders);
 eq("main.supply_arguments",main.args,S.args);
 eq("main.conclusion_fields",F.rightSpineFields(main.type,R.maskLeanPreservingLength).map(x=>norm(x.text)),[
 "EightEntrySystem L W P a r u v q h p g","GrowingTenJoin L 0 a r u","EightAcceptedIncoming L a b","EightFirstExitData W P u v q h p g","EightEighteenUpstreamData L W a r u v q"]);
 eq("main.data_constructor",F.proofTupleNames(main.body,"exact ⟨eighteen",true),["eighteen","q516","a518","r59","rb6","al6","ab5","aPhase","r6lower","r6upper","rl7","ul6","ub6","v517","vl6","vb6","u6lower","u6upper","v6lower","v6upper","ul7","vl7","rEq","uEq","vEq","q6lower","q6upper","q6notNine","ql6","ql7"]);
 yes("main.retained_records_first",main.body.includes("refine ⟨retainedSystem, retainedJoin, retainedIncoming, first, ?_⟩"));
 eq("main.first_exit_supplier_once",(main.body.match(/\beight_entry_first_exit_data\b/g)||[]).length,1);
 eq("main.high_fifth_supplier_once",(main.body.match(/\beight_entry_accepted_high_fifth\b/g)||[]).length,1);
 eq("main.ng_cells",[...main.body.matchAll(/actual_ng_cell W ([ruv]) ([567]) /g)].map(m=>m[1]+m[2]),["u5","v5","r6","u6","v6","r7","u7"]);
 eq("main.growing_cells",[...main.body.matchAll(/actual_growing_cell L a ([67]) /g)].map(m=>m[1]),["6","7"]);
 eq("main.reflected_recurrences",[...main.body.matchAll(/actual_back W ([rv]) ([67]) /g)].map(m=>m[1]+m[2]),["r6","r7","v7"]);
 const required=[
 ["A6 source inlet","change GCell (a 6) (a 5) (r 6) (carry a 6) (carry a (L - 5))\n    (carry a 7) (carry a (L - 6)) (carry a (L - 7)) at ac6"],
 ["A7 shifted reflected inlet","change GCell (a 7) (a 6) (r 7) (carry a 7) (carry a (L - 6))\n      (carry a 8) (carry a (L - 7)) (carry a (L - 8)) at ac7"],
 ["R7 same reflected ports","change Cell (r 7) (u 7) (carry r 7) (carry r (W - 7))\n      (carry r 8) (carry r (W - 8)) at rc7"],
 ["U7 same reflected ports","change Cell (u 7) (v 7) (carry u 7) (carry u (W - 7))\n      (carry u 8) (carry u (W - 8)) at uc7"],
 ["V6 forced pair","have vSix : v 6 = 14 ∧ carry v (W - 7) = 0 := by omega"],
 ["U6 forced pair","have uSix : u 6 = 16 ∧ carry u (W - 7) = 1 := by omega"],
 ["R6 forced pair","have rSix : r 6 = 8 ∧ carry r (W - 7) = 0 := by omega"],
 ["whole reflected contradiction","have vback7 := actual_back W v 7 av (by omega)\n    rw [vSix.2] at vback7\n    omega"],
 ["normal carry after exclusion","have ql7 : carry q 7 = q 6 / 10 := by"],
 ["existing first-exit conclusion","have first := eight_entry_first_exit_data L W P a r u v q h p g system"]
 ];
 for(const [id,s]of required)yes("proof."+id,main.body.includes(s));
 for(const [map,i]of [["mapU",5],["mapV",5],["mapA",6],["mapR",6],["mapU",6],["mapV",6],["mapA",7],["mapR",7],["mapU",7]])yes("same_map."+map+i,main.body.includes("rw ["+map+" "+i+" (by omega)] at"));
 const sys=A.imported.find(d=>d.name==="EightEntrySystem"),ports=A.imported.find(d=>d.name==="EightEntryPorts"),guard=A.imported.find(d=>d.name==="SourceGuard");
 eq("retained.system_fields",F.rightSpineFields(sys.body,R.maskLeanPreservingLength).length,16);
 eq("retained.ports_fields",F.rightSpineFields(ports.body,R.maskLeanPreservingLength).length,24);
 yes("retained.physical_room",sys.body.startsWith("8 < L ∧ W = L + 1"));
 yes("retained.whole_guard",guard.body.includes("∀ i, i < L + 1 →")&&guard.body.includes("carry (nextColumns q L) (L - i)"));
 yes("retained.true_center",A.imported.find(d=>d.name==="Admissible").body.includes("i = L - 1 - i → q i % 2 = 0"));
 const fileBodies={};
 fileBodies["sources/P196/Direct196Nongrowth/TwoEntryTenEightEighteenUpstreamCore.lean"]=I.SOURCE;
 fileBodies["audits/EighteenUpstream_PUBLIC_FULL_2_23_1.lean"]=I.PUBLIC;
 fileBodies["audits/EighteenUpstream_IMPORTED_FULL_28_164_19.lean"]=I.IMPORTED;
 fileBodies["audits/EighteenUpstream_FULL_30_187_20.lean"]=I.FULL;
 eq("inverse.file_count",V.files.length,4);
 for(const f of V.files){
  eq("inverse."+f.path+".before",f.before,"");
  eq("inverse."+f.path+".before_identity",H.ident(f.before),f.before_identity);
  eq("inverse."+f.path+".after",f.after,fileBodies[f.path]);
  eq("inverse."+f.path+".after_identity",H.ident(f.after),f.after_identity);
  eq("inverse."+f.path+".remove",fileBodies[f.path].slice(f.after.length),"");
 }
 eq("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts"]);
 eq("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
 eq("source.public_axiom_queries",[...I.SOURCE.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),pub.map(d=>d.name));
 yes("scope.no_proof_holes",!(/\b(sorry|admit|axiom|unsafe|native_decide)\b/).test(R.maskLeanPreservingLength(I.SOURCE)));
 yes("scope.no_actual_wrapper",!I.SOURCE.includes("retain_same_")&&!I.SOURCE.includes("Canonical")&&!I.SOURCE.includes("previous_columns"));
 yes("scope.no_classifier_enumeration",!I.SOURCE.includes("interval_cases")&&!I.SOURCE.includes("Finset")&&!I.SOURCE.includes("wordKey"));
 yes("scope.no_independent_return",!I.SOURCE.includes("Classical.choose")&&!I.SOURCE.includes("Nat.find"));
 eq("scope.math_topics",M.topics.length,17);
 eq("scope.source_status",A.status,"SOURCE_ONLY_UNCOMPILED");
 eq("scope.native",A.execution.native,0);
 eq("scope.host",A.execution.host,0);
 eq("scope.provider",A.execution.provider,0);
 eq("scope.enumeration",A.execution.enumeration,0);
 eq("scope.ref",A.execution.ref,0);
 eq("downstream.original_identity",H.ident(I.DOWNSTREAM),V.unchanged_existing_sources[2]);
 yes("downstream.exception_retained_in_original",I.DOWNSTREAM.includes("(q j = 9 →"));
 yes("downstream.zero_case_original",I.DOWNSTREAM.includes("(q j = 2 ∧ q i + q j = 18")&&I.DOWNSTREAM.includes("(q j = 11 ∧ q i + q j = 27"));
 eq("supply.actual_wrapper_absent",S.actual_wrapper,"NONE. Root's separate unified SAME-witness parent remains the integration authority.");
 return {schema:"p196.392.u18-upstream.author-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_DATA_API_ONLY_UNCOMPILED":"SOURCE_DATA_COMPARISON_FINDINGS",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,execution:{cloud_JS_DATA:true,Lean_parser:0,host:0,native:0,provider:0,enumeration:0,ref:0}};
}
