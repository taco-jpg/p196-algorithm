function(F,H,P,provided){
 const initial=(function(F,H,P,provided){
 const checks=[];
 const check=(name,pass,detail)=>checks.push({name,pass:Boolean(pass),...(detail===undefined?{}:{detail})});
 const eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b));
 const git=x=>x.git_blob??x.git_blob_computed;
 const pin=(name,text,id)=>{const a=H.id(text);eq(name+".bytes",a.bytes,id.bytes);eq(name+".sha256",a.sha256,id.sha256);eq(name+".git_blob",a.git_blob,git(id));};
 const J=p=>JSON.parse(F[p]);
 const source=F["RootEightPhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources.lean"];
 const diag=F["RootEightPhaseFortyThreeSevenEightElevenOneMiddleSeventeenCutDiagnostic.lean"];
 const identity=J("source_identity.json"),manifest=J("MANIFEST.json"),binding=J("BYTE_BINDING.json");
 pin("primary",source,identity.primary);pin("companion",diag,identity.companion);
 eq("source_standalone",source,provided.source);eq("author_report_standalone",F["author_report.json"],provided.report);eq("binding_standalone",F["BYTE_BINDING.json"],provided.binding);
 eq("author_file_count",Object.keys(F).length,35);
 eq("manifest_paths",manifest.files.map(x=>x.path).sort(),Object.keys(F).filter(x=>!["MANIFEST.json","BYTE_BINDING.json"].includes(x)).sort());
 eq("binding_paths",binding.files.map(x=>x.path).sort(),Object.keys(F).filter(x=>x!=="BYTE_BINDING.json").sort());
 for(const row of manifest.files)pin("author_manifest."+row.path,F[row.path],row);
 for(const row of binding.files)pin("author_binding."+row.path,F[row.path],row);
 const decls=J("complete_new_declarations.json");
 eq("primary_declaration_count",decls.length,11);
 eq("primary_body_count",decls.filter(x=>x.kind==="theorem").length,9);
 eq("primary_private_bodies",decls.filter(x=>x.kind==="theorem"&&x.private).length,3);
 eq("primary_definitions",decls.filter(x=>x.kind!=="theorem").length,2);
 for(const d of decls){
  const actual=P.decl(source,d.name);
  eq("declaration."+d.name+".kind",actual.kind,d.kind);
  eq("declaration."+d.name+".header",actual.header,d.header);
  eq("declaration."+d.name+".body_or_definition",P.rhs(actual),d.definition);
  eq("declaration."+d.name+".offset",source.indexOf(actual.header),d.start);
 }
 const audits=source.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14).trim());
 const prefix="UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources.";
 eq("primary_audits",audits,decls.filter(x=>x.kind==="theorem"&&!x.private).map(x=>prefix+x.name));
 eq("companion_audits",diag.split("\n").filter(x=>x.startsWith("#print axioms ")).length,1);
 eq("companion_body_count",[...diag.matchAll(/^theorem /gm)].length,1);
 check("closed_diagnostic_proof",P.decl(diag,"partial_phase46_phase48_target_eleven_witness").full.endsWith(":= by\n  decide"));
 check("primary_no_forbidden_proof_commands",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(source.replace(/^#print axioms .*$/gm,"")));
 check("companion_no_forbidden_proof_commands",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(diag.replace(/^#print axioms .*$/gm,"")));
 check("unchanged_4M_option",source.includes("set_option maxHeartbeats 4000000"));
 const bank=J("full_project_sources.json"),contracts=J("project_contracts.json"),suppliers=J("supplier_bindings.json");
 eq("full_project_texts",Object.keys(bank).length,19);eq("project_contract_count",contracts.length,33);eq("supplier_count",suppliers.length,18);
 for(const [module,s] of Object.entries(bank)){eq("full_source."+module+".module",s.module,module);pin("full_source."+module,s.text,s);}
 for(const c of contracts){
  const full=bank[c.module];check("contract."+c.name+".supplier_exists",Boolean(full));
  pin("contract."+c.name+".supplier_identity",full.text,c.full_source_identity);
  pin("contract."+c.name+".contract_identity",c.complete_contract,c.contract_identity);
  check("contract."+c.name+".literal_full_source",full.text.includes(c.complete_contract));
  eq("contract."+c.name+".offset",full.text.indexOf(c.complete_contract),c.source_offset);
  const d=P.decl(full.text,c.name);
  eq("contract."+c.name+".complete_boundary",c.kind==="definition"?d.full:d.header,c.complete_contract);
 }
 const core=J("authority/core655.json");eq("accepted_count",core.accepted_count,655);eq("authority_complete_current_core",F["authority/core655.json"],provided.core655);
 eq("accepted_supplier_count",suppliers.filter(x=>x.accepted_ordinal!==null).length,8);
 for(const s of suppliers){
  pin("supplier."+s.module,bank[s.module].text,s.identity);
  if(s.accepted_ordinal!==null){
   const row=core.pairs[s.accepted_ordinal-1];eq("accepted_tuple."+s.module,row,s.accepted_pair);eq("accepted_source."+s.module,row.source_sha256,s.identity.sha256);eq("accepted_module."+s.module,row.module,s.module);eq("accepted_status."+s.module,s.status,"ACCEPTED_INPUT_ONLY");
  }else eq("pending_status."+s.module,s.status,"SOURCE_REVIEWED_NATIVE_PENDING");
 }
 const standards=J("standard_contracts.json"),stdSources=J("full_standard_sources.json");
 eq("standard_count",standards.length,32);eq("full_standard_count",Object.keys(stdSources).length,7);
 for(const [path,s] of Object.entries(stdSources))pin("standard_source."+path,s.text,s);
 for(const s of [...standards,...provided.standardSupplement]){
  const text=stdSources[s.full_source_path].text;
  pin("standard."+s.qualified_name+".source",text,s.full_source_identity);
  pin("standard."+s.qualified_name+".declaration",s.complete_text,s.identity);
  check("standard."+s.qualified_name+".literal",text.includes(s.complete_text));
 }
 const constructors=J("constructor_bindings.json");eq("constructors",constructors.length,4);
 for(const c of constructors){pin("constructor."+c.name,c.text,c.identity);const candidates=Object.values(stdSources).filter(x=>H.id(x.text).sha256===c.source.sha256);eq("constructor."+c.name+".full_source_match",candidates.length,1);check("constructor."+c.name+".literal",candidates[0].text.includes(c.text));}
 const aliases=J("pure_aliases.json");eq("pure_alias_count",aliases.length,3);
 for(const a of aliases){
  pin("alias."+a.name+".definer",bank[a.defining_module].text,a.defining_source);
  pin("alias."+a.name+".target_source",bank[a.target_module].text,a.current_target_source);
  pin("alias."+a.name+".macro",a.complete_macro,a.macro_identity);
  check("alias."+a.name+".literal_macro",bank[a.defining_module].text.includes(a.complete_macro));
  const nm=a.target_qualified_name.split(".").pop(),d=P.decl(bank[a.target_module].text,nm);
  eq("alias."+a.name+".target_header",d.header,a.complete_target_header);
  eq("alias."+a.name+".target_body",d.full,a.current_complete_target_body);
  eq("alias."+a.name+".historical_body_preserved",a.complete_target_body,a.current_complete_target_body);
  check("alias."+a.name+".pure_identifier",a.complete_macro.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore"));
 }
 const parents=J("physical_parent_preservation.json"),parentText=bank["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleRemaining"].text;
 eq("whole_physical_parent_count",parents.length,2);
 for(const r of parents){
  const d=P.decl(source,r.child),p=P.decl(parentText,r.parent);
  eq("physical."+r.child+".all_binders",P.parameters(d),P.parameters(p));
  eq("physical."+r.child+".whole_first_conjunct",P.strip(P.split(P.result(d),"∧")[0]),P.strip(P.result(p)));
  eq("physical."+r.child+".child_metadata",P.result(d),r.child_type.trim());
  eq("physical."+r.child+".parent_metadata",P.result(p),r.parent_type.trim());
  check("physical."+r.child+".whole_parent_constructor",d.full.includes("refine ⟨hKeep,?_⟩"));
  check("physical."+r.child+".same_actual_projection",d.full.includes("hMiddle.1.1 ho"));
 }
 const get=n=>{const c=contracts.find(x=>x.name===n);return P.decl(bank[c.module].text,n);};
 const mid=P.rhs(get("ElevenOneMiddleActualTrace")),early=P.rhs(get("ElevenOneEarlierSources"));
 eq("projection.Middle.earlier",P.project(mid,[2,1,1]),"ElevenOneEarlierSources Q");
 eq("projection.Middle.actual_rows",P.project(mid,[2,2,2,1]),"MiddlePhase46ActualRows Q");
 eq("projection.Middle.targets",P.project(mid,[2,2,1]),"MiddleTargets Q");
 eq("projection.Earlier.one",P.project(early,[1]),"SevenEightElevenOneFollowingTrace Q");
 eq("projection.Earlier.even",P.project(early,[2,1]),"SevenEvenOpeningTrace Q");
 eq("projection.Earlier.eight",P.project(early,[2,2,1]),"SevenEightOpeningFacts Q");
 eq("projection.Earlier.phase48",P.project(early,[2,2,2]),"SevenEightElevenPhase48Trace Q");
 eq("projection.Remaining.actual",P.project(P.rhs(get("ElevenOneMiddleRemainingTrace")),[1,1]),"ElevenOneMiddleActualTrace Q");
 eq("EvenOpening.field_count",P.ex(P.rhs(get("SevenEvenOpeningTrace"))).fields.length,33);
 eq("FollowingOne.field_count",P.ex(P.rhs(get("SevenEightElevenOneFollowingTrace"))).fields.length,51);
 eq("Phase48.field_count",P.ex(P.rhs(get("SevenEightElevenPhase48Trace"))).fields.length,6);
 eq("EightOpening.field_count",P.fields(P.rhs(get("SevenEightOpeningFacts"))).length,11);
 const complete=P.result(P.decl(source,"middle_seventeen_complete_fifth_sources"));
 eq("raw_nonempty_source",P.project(complete,[1]),"S≠[]");eq("raw_nonempty_aligned",P.project(complete,[2,1]),"B≠[]");
 check("raw_complete_terminal_four",P.decl(source,"middle_seventeen_complete_fifth_sources").header.includes("eightElevenPhase48Tail 17 U=(t::T)++[4]"));
 check("raw_true_alignment_inlets",P.decl(source,"middle_seventeen_complete_fifth_sources").header.includes("B=aligned S 1 1")&&P.decl(source,"middle_seventeen_complete_fifth_sources").header.includes("U=aligned L 0 1"));
 eq("raw_whole_parent_retained",P.project(P.result(P.decl(source,"eleven_one_middle_seventeen_sources")),[1]),"ElevenOneMiddleRemainingTrace Q");
 const pred=P.rhs(P.decl(source,"MiddleSeventeenFifthRows"));
 const expectedRows="(t=11 ∧ s=9 ∧ c=1 ∧ b=0 ∧ l=6 ∧ q=0) ∨\n  (t=11 ∧ s=14 ∧ c=0 ∧ b=9 ∧ l=6 ∧ q=0) ∨\n  (t=14 ∧ s=10 ∧ c=0 ∧ b=1 ∧ l=7 ∧ q=1) ∨\n  (t=14 ∧ s=14 ∧ c=1 ∧ b=10 ∧ l=7 ∧ q=1) ∨\n  (t=15 ∧ s=10 ∧ c=1 ∧ b=2 ∧ l=8 ∧ q=0) ∨\n  (t=15 ∧ s=15 ∧ c=0 ∧ b=11 ∧ l=8 ∧ q=0)";
 eq("six_exact_correlated_rows",pred,expectedRows);
 const alias=P.rhs(P.decl(source,"MiddleSeventeenActualFifthRows"));
 eq("actual_coordinate_order",alias,"MiddleSeventeenFifthRows ((Q 49).tail.tail.tail.headD 0)\n    ((Q 45).tail.tail.tail.tail.headD 0)\n    (exitCarry (Q 45).tail.tail.tail.tail.tail.reverse 1)\n    ((Q 46).tail.tail.tail.headD 0)\n    ((Q 47).tail.tail.tail.headD 0)\n    (exitCarry (Q 47).tail.tail.tail.tail.reverse 1)");
 const prior=provided.root200;
 const priorB=JSON.parse(prior.files["BYTE_BINDING.json"]);
 for(const row of priorB.files)pin("adopted.Root200."+row.path,prior.files[row.path],row);
 eq("Root200.full_report_literal",prior.files["review.json"],F["adopted_peers/Root200_review.json"]);
 eq("Root200.full_binding_literal",prior.files["BYTE_BINDING.json"],F["adopted_peers/Root200_binding.json"]);
 const cap433=J("adopted_peers/Cap433_binding.json");
 pin("adopted.Cap433.report",F["adopted_peers/Cap433_review.json"],cap433.report);
 pin("adopted.Cap433.subject",bank["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineSeventeen"].text,JSON.parse(F["adopted_peers/Cap433_review.json"]).subject);
 eq("Root200.subject_exact",JSON.parse(F["adopted_peers/Root200_review.json"]).source.sha256,H.sha256(parentText));
 const histories=J("history/source_changes.json");
 pin("first_draft",F["history/first_uncompiled_draft.lean.txt"],histories.reuse.old);
 pin("pre_namespace_draft",F["history/pre_namespace_correction.lean.txt"],histories.reuse.current);
 const openLine="open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven\n";
 eq("namespace_only_inverse",source.replace(openLine,""),F["history/pre_namespace_correction.lean.txt"]);
 for(const d of decls.filter(x=>x.name.startsWith("returning_"))){
  eq("history.physical_binders."+d.name,P.parameters(P.decl(F["history/first_uncompiled_draft.lean.txt"],d.name)),P.parameters(P.decl(source,d.name)));
  eq("history.physical_result."+d.name,P.result(P.decl(F["history/first_uncompiled_draft.lean.txt"],d.name)),P.result(P.decl(source,d.name)));
 }
 return {schema:"p196-o17-cap-independent-validation/v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,subject_execution:0,author_validator_execution:0,prior_proof_replay:0};
})(F,H,P,provided);
 const name="returning_phase12_two_second9_seven_eight_eleven_one_middle_seventeen_sources";
 const source=F["RootEightPhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources.lean"];
 const d=P.decl(source,name),body=P.rhs(d);
 const a=JSON.parse(F["complete_new_declarations.json"]).find(x=>x.name===name);
 const trailer=a.definition.slice(body.length);
 const targeted=[
 {name:"boundary.correct_complete_body_is_literal",pass:source.includes(d.full)&&a.definition.startsWith(body)},
 {name:"boundary.excluded_text_is_only_exact_namespace_and_audits",pass:trailer.trim()===source.slice(source.indexOf(d.full)+d.full.length).trim()},
 {name:"boundary.exact_proof_ends_at_parent_application",pass:body.endsWith("exact eleven_one_middle_seventeen_actual_fifth_sources Q hMiddle.1.1 ho")}
 ];
 const checks=[...initial.checks.filter(x=>x.name!=="declaration."+name+".body_or_definition"),...targeted];
 return {schema:"p196-o17-cap-independent-validation/v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,initial_checks:initial.checks.length,initial_failures:initial.failed,resolved_by:"Exact declaration-boundary supplement; author and source unchanged.",source_execution:0,author_validator_execution:0,prior_proof_replay:0};
}