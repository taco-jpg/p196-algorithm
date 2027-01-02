function checkBadCell(I,H){
 const rows=[],eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob,ck=(topic,name,p)=>rows.push({topic,name,pass:!!p});
 const owners=[...I.complete_project_owners,...I.complete_standard_owners],map=new Map(owners.map(o=>[o.module||o.name,o]));
 for(const o of owners)ck("owner_identity",o.module||o.name,eq(H.ident(o.text),o.identity));
 for(const[n,r]of[["source",I.source],["driver",I.driver],...Object.entries(I.complete_original_qualification)])ck("selected_identity",n,eq(H.ident(r.text),r.identity));
 for(const c of [...I.project_contracts,...I.standard_contracts]){const o=map.get(c.owner);ck("contracts",c.needle,!!o&&o.text.slice(c.start,c.end)===c.text&&eq(H.ident(c.text),c.identity));}
 for(const c of I.alias_contracts)ck("alias_contracts",c.name,owners.some(o=>o.identity.git_blob===c.owner_identity.git_blob&&o.text.includes(c.full_declaration)));
 const source=I.source.text,driver=I.driver.text,find=n=>I.complete_project_owners.find(o=>o.module.endsWith(n));
 const bad=find(".HistoryTenBadSingleton"),base=find(".FixedDepthTwoBase"),family=find(".FirstHit89QuietGapFamily");
 const table=t=>JSON.parse(t.slice(t.indexOf("[",t.indexOf(":=",t.indexOf("private def safeRows"))),t.indexOf("\n]",t.indexOf("private def safeRows"))+2));
 const T=table(bad.text),B=table(base.text),region=I.finite_certificate.states,G=new Set(region);
 ck("original_table","literal_base_copy",JSON.stringify(T)===JSON.stringify(B));ck("original_table","523x19",T.length===523&&T.every(r=>r.length===19&&r.every(x=>x>=0&&x<523)));
 const captured=source.match(/q\.val ∈ \(\[([0-9, ]+)\] : List Nat\)/);
 ck("region","exact39",region.length===39&&G.size===39&&G.has(23)&&!!captured&&JSON.stringify(JSON.parse("["+captured[1]+"]"))===JSON.stringify(region));
 let tests=0;const covered=new Set();
 for(let b=0;b<17;b++){
  let valid=true;for(let i=0;i<32;i++){const q=(32*b+i)%523;covered.add(q);for(let x=0;x<19;x++){tests++;if(G.has(T[q][x])&&(!G.has(q)||x>9))valid=false;}}
  ck("finite_blocks","block"+b,valid);
  ck("Lean_blocks","block"+b,source.includes("private theorem safe_step_block_"+b+" :\n    ∀ (i : Fin 32) (x : Fin 19),\n      safeFamilyRegion (safeObserver.step (segmentState "+b+" i) x.val) →\n        safeFamilyRegion (segmentState "+b+" i) ∧ x.val ≤ 9 := by\n  unfold safeFamilyRegion segmentState\n  decide +kernel"));
  ck("Lean_block_assembly","block"+b,source.includes("have he : segmentState "+b+" i = q := by")&&source.includes("have hs := safe_step_block_"+b+" i x"));
 }
 ck("region","complete_original_alphabet",tests===10336&&covered.size===523);
 const cap=[8,8,1,3,2,0,0,0,2,3,1,8,8];let q=0;for(const x of cap)q=T[q][x];
 ck("zero_induction","actual_cap",family.text.includes("⟨[8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] ++ List.replicate k 0, some 0⟩"));
 ck("zero_induction","cap_and_loop",q===23&&T[23][0]===23);
 ck("zero_induction","arbitrary_k",source.includes("rw [List.replicate_succ, DFA.run_cons, zero_state_checked, ih]")&&source.includes("rw [DFA.run_append, cap_state_checked, zeros_state]"));
 ck("alias_reuse","exact_three",source.includes("use_bad_singleton_coordinate safeObserver full_base_refines_safe ready_pair_bound\n"));
 ck("alias_reuse","exact_owner_scope",source.includes("`P196.OriginalCountObserver.HistoryTenBadSingleton ++ id.getId")&&source.includes("let _ ← Lean.getConstInfo nm")&&source.includes("OpenDecl.explicit id.getId nm"));
 ck("alias_reuse","no_proof_or_table_clone",!/^private (def safeObserver|def safeRows|theorem full_base_refines_safe|theorem ready_pair_bound)\b/m.test(source));
 for(const a of I.exact_private_aliases)ck("alias_reuse",a.local_name,a.exact_private_name==="_private."+a.owner_module+".0."+a.owner_module+"."+a.local_name);
 for(const [n,s]of[
 ["Ready_bound","(ready_pair_bound v hv) hg"],["center","have hc : v.center = (family k).center := congrArg Prod.snd hb"],["original_Bad","apply finiteBad_sound\n  apply Or.inl\n  intro i\n  apply getD_small"],["raw_to_observer","(counted_strong_observer_projection v (family k) he)"],["observer_to_base","observer_preserves_base fullBase imageObserver v (family k)"],["base_to_Safe523","full_base_refines_safe v.pairs (family k).pairs hbase"],["accepted_same_parent","obtain ⟨p, hp, hn, he, _⟩ := family_safe_five k"],["all_cells_same_p","exact hn (full_raw_family_cell_bad j p hp.1 hj)"],["original_same_edge","exact hs 0 (congrArg fullRawSignature he)"]])ck("proof_contract_joins",n,source.includes(s));
 const names=["base_observation_family_cell_bad","full_raw_family_cell_bad","family_cell_has_safe_external_predecessor","family_cell_complement_not_forward_closed"],N="P196.OriginalCountObserver.QuietGapSignatureBadCell";
 const dirs=t=>[...t.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(m=>m[1]);
 ck("public_types","four_types_and_predicate",names.every(n=>driver.includes("theorem check_"+n+" :"))&&driver.includes("outsideFamilyCells v ↔"));
 ck("audits","four_inline",JSON.stringify(dirs(source))===JSON.stringify(names.map(n=>"#print axioms "+n)));
 ck("audits","four_imported_fully_qualified",JSON.stringify(dirs(driver))===JSON.stringify(names.map(n=>"#print axioms "+N+"Audit.check_"+n)));
 ck("source_scope","ordinary_proofs",!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s|#eval|#reduce/m.test(source)&&I.source_inventory.filter(x=>x.kind==="theorem").length===29);
 const seen=new Set();for(const o of I.project_source_DAG){ck("DAG",o.module,o.imports.every(p=>!p.startsWith("P196.")||seen.has(p)));seen.add(o.module);}ck("DAG","26_dependencies",seen.size===26);
 const br=JSON.parse(I.complete_original_qualification.bad_original_receipt.text),ba=JSON.parse(I.complete_original_qualification.bad_root_adoption.text),fr=JSON.parse(I.complete_original_qualification.family_original_receipt.text),fa=JSON.parse(I.complete_original_qualification.family_root_adoption.text);
 ck("actual_qualifications","bad_same_source",br.exact_source_utf8===bad.text&&eq(ba.source,bad.identity));
 ck("actual_qualifications","bad_original_rejection_retained",br.status==="IMPORTED_AXIOM_AUDIT_REJECTED"&&!br.imported_axiom_audit.passed);
 ck("actual_qualifications","bad_corrected_adoption",ba.official_same_object_kernel_pass&&ba.all_original_process_exit_codes_zero&&ba.exact_corrected_imported_audit.passed&&ba.full_type_assertions===11);
 ck("actual_qualifications","family_same_source",fr.exact_source_utf8===family.text&&eq(fa.source,family.identity));
 ck("actual_qualifications","family_three_gates",Object.values(fr.stages).every(s=>s.exit_code===0)&&fr.inline_axiom_audit.passed&&fr.imported_axiom_audit.passed);
 const reject=(tab,n)=>{for(let a=0;a<523;a++)for(let x=0;x<n;x++){const t=(tab[a][x]??0)%523;if(G.has(t)&&(!G.has(a)||x>9))return[a,x,t];}return null;};
 const mutant=T.map(r=>r.slice());mutant[23][10]=23;
 const coeffs=cap.concat([10],cap.slice().reverse()),notBad=!coeffs.every(x=>x<=9)&&!(coeffs[0]===11&&coeffs.every(x=>x===0||x===11));
 const negatives=[{name:"high_label_into_region",witness:reject(mutant,19)},{name:"remove_Ready_alphabet_bound",witness:reject(T,20)},{name:"drop_true_center_equality",witness:notBad?{pairs:cap,center:10,safeState:23,bad:false}:null}];
 ck("negative_boundaries","three_counterexamples",negatives.every(x=>x.witness!==null));
 return{schema:"P196_QUIET_GAP_SIGNATURE_BAD_CELL_STATIC_CHECKS_V1",comparisons:rows.length,topics:[...new Set(rows.map(x=>x.topic))].length,passed:rows.every(x=>x.pass),finite_transition_checks:tests,unique_state_symbol_pairs:9937,negative_fixtures:negatives,rows};
}
