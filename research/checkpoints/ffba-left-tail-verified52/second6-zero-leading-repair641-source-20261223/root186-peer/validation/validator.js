function validateD0Delta(files,H,P,currentCore,currentSources){
 const checks=[],ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ident=t=>({bytes:H.bytesOf(t).length,sha256:H.sha256(t),git_blob:H.gitBlob(t)}),parse=k=>JSON.parse(files[k]);
 const s=files["RootEightPhaseFortyThreeSevenSixZeroLeading.lean"],old=files["history/failed24cbd.lean"],nd=P.declarations(s),od=P.declarations(old),byOld=new Map(od.map(d=>[d.name,d])),changed=["leading_zero_scalar","phase46_zero_scalar"];
 ck("subject_exact",H.sha256(s)==="d0b314d9a6584f583f5561d453d64758cca4cde55f59061dc91ea6370b4769ac"&&H.bytesOf(s).length===30522&&H.gitBlob(s)==="e6081ad558405114b3fbe13bc2b624502ce7044e");
 ck("failed_subject_exact",H.sha256(old)==="24cbd2175cc0574176df1ca46bc4884a1356e350e3fee506768682e8bfd98fe6");
 ck("exact_declaration_sequence",eq(nd.map(d=>[d.name,d.kind,d.private]),od.map(d=>[d.name,d.kind,d.private]))&&nd.length===21&&nd.filter(d=>d.kind==="theorem").length===15);
 ck("only_two_body_changes",eq(nd.filter(d=>d.definition!==byOld.get(d.name).definition).map(d=>d.name),changed));
 let inverse=s;
 for(const d of nd){const o=byOld.get(d.name);ck("literal_header:"+d.name,d.header===o.header);if(!changed.includes(d.name))ck("literal_other_body:"+d.name,d.definition===o.definition);else{ck("unique_delta_body:"+d.name,s.split(d.definition).length===2&&old.split(o.definition).length===2);inverse=inverse.replace(d.definition,o.definition);}}
 ck("complete_source_inverse",inverse===old&&H.bytesOf(s).length-H.bytesOf(old).length===437);
 ck("literal_imports_options_audits",eq(s.split("\n").filter(l=>/^(import |set_option |#print axioms )/.test(l)),old.split("\n").filter(l=>/^(import |set_option |#print axioms )/.test(l)))&&s.match(/^#print axioms /gm).length===9);
 ck("source_no_holes_or_new_axioms",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(P.mask(s)));
 ck("four_million_guard_literal",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000")&&s.includes("set_option autoImplicit false"));
 const binding=parse("BYTE_BINDING.json");ck("binding_covers_all_other_files",binding.files.length===34&&Object.keys(files).length===35&&new Set(binding.files.map(r=>r.path)).size===34);
 for(const r of binding.files){const t=files[r.path];ck("author_member:"+r.path,typeof t==="string"&&eq(ident(t),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));}
 const oldMap=parse("history/full_original_author_map.json"),of=oldMap.files;
 ck("full_old_subject_and_report_adopted",of["RootEightPhaseFortyThreeSevenSixZeroLeading.lean"]===old&&H.sha256(files["adopted_peers/tail468_full_review.json"])==="d12901059efaafd8a1d4c81eb813550417fa7e98daa2ec081b0dd738ce709b57");
 for(const[a,b]of[["old_project_contracts.json","project_contracts.json"],["old_supplier_bindings.json","supplier_bindings.json"],["pure_aliases_inherited.json","pure_aliases.json"]])ck("literal_prior_packet:"+a,files[a]===of[b]);
 const cb=new Map(currentCore.pairs.map((p,i)=>[p.module,{...p,ordinal:i+1}]));
 for(const c of parse("old_project_contracts.json")){
  const a=cb.get(c.module);ck("current_contract_authority:"+c.module+"."+c.name,!!a&&(a.source_sha256===c.source_sha256||(currentSources[c.module]&&H.sha256(currentSources[c.module])===a.source_sha256&&currentSources[c.module].includes(c.contract.trim()))));
 }
 for(const r of parse("standard_contracts.json")){const full=files["standard/"+r.path],excerpt=full.split("\n").slice(r.start_line-1,r.end_line).join("\n");ck("standard_full_source:"+r.name,eq(ident(full),r.full_source));ck("standard_complete_excerpt:"+r.name,excerpt===r.text&&eq(ident(r.text),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));}
 const parent=files["support/RootEightPhaseFortyThreeSevenSixReverseZero.lean"],parentModule="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixReverseZero",pd=P.declarations(parent);
 ck("exact_accepted665_parent",cb.get(parentModule).ordinal===665&&H.sha256(parent)===cb.get(parentModule).source_sha256);
 for(const r of parse("whole_parent_retention.json")){const child=nd.find(d=>d.name===r.child),par=pd.find(d=>d.name===r.parent),ct=P.typeParts(child),pt=P.typeParts(par);ck("physical_binders_literal:"+r.child,P.norm(ct.binders)===P.norm(pt.binders));ck("whole_physical_parent:"+r.child,P.norm(P.strip(P.conjunction(ct.result)[0]))===P.norm(P.strip(pt.result)));ck("physical_decl_unchanged:"+r.child,child.definition===byOld.get(child.name).definition&&child.header===byOld.get(child.name).header);}
 const first=nd.find(d=>d.name===changed[0]),second=nd.find(d=>d.name===changed[1]);
 ck("leading_range_context_isolated",first.definition.includes("clear hd he hr hR hx hv hj hJ hu ht hf hz\n    omega"));
 ck("leading_bits_context_isolated",first.definition.includes("clear hk hK hd he hr hR hx hv hj hJ hkset"));
 ck("leading_actual_equations_retained",["cases hK","subst d","subst e","subst r","cases hR","subst x","subst v","subst j","rcases hzset with rfl | rfl","cases hJ"].every(x=>first.definition.includes(x)));
 ck("leading_predicate_explicit_closed_decision",first.definition.endsWith("all_goals unfold SixZeroLeadingRows\n  all_goals decide"));
 ck("phase46_range_context_isolated",second.definition.includes("clear hq hv ha he hk hset\n    omega"));
 ck("phase46_actual_equations_retained",["clear hP ha he hk hset hpset","cases hP","subst a","subst e","subst k","rcases hset with hs | hs | hs | hs","cases hs"].every(x=>second.definition.includes(x)));
 ck("phase46_predicate_explicit_closed_decision",second.definition.endsWith("all_goals unfold SixZeroPhase46Rows\n  all_goals decide"));
 ck("full_saved_failure_exact",H.sha256(files["evidence/compile.log"])==="aa2fcc237024e456fc935554119919d7d78d41c3de80f5ee9728aa0cea3d6113"&&H.bytesOf(files["evidence/compile.log"]).length===6213);
 ck("accepted667_literal",files["authority/core667.json"]===JSON.stringify(currentCore,null,2)+"\n"&&!currentCore.pairs.some(p=>p.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLeading"));
 return checks;
}
