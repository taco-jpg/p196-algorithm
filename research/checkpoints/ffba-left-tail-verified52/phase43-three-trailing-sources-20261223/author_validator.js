function validateTrailing(input,H) {
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const s=input.source,ins=H.inspectLeanSource(s),core=JSON.parse(input.core607),sources=Object.values(input.sources);
 add("fixed_source_sha256",H.sha256(s)==="63b41f818ae133e97c1f0257776480786b37294cd1f89c4ecc56c6d5844ef14f");
 add("source_bytes",H.utf8(s).length===14456);
 add("single_direct_import",JSON.stringify(ins.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeFiveFollowing"]));
 add("eight_bodies_three_audits",Object.keys(ins.declarations).length===8&&ins.audits.length===3);
 add("all_frozen_headers",JSON.stringify(ins.declarations)===JSON.stringify(input.headers));
 add("no_unproved_or_evaluated_code",!/\b(sorry|admit|axiom|native_decide)\b|#eval/.test(s));
 add("source_comments_English",!/[\u4e00-\u9fff]/.test(s));
 add("exact607_core",H.sha256(input.core607)==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"&&core.accepted_count===607&&core.pairs.length===607);
 add("twenty_three_full_sources",sources.length===23);
 let accepted=0,pending=0;
 for(const x of sources){
  add("source_hash:"+x.module,H.sha256(x.text)===x.sha256);
  add("source_bytes:"+x.module,H.utf8(x.text).length===x.utf8_bytes);
  const t=core.pairs.find(y=>y.module===x.module);
  if(x.status==="ACCEPTED_IN_EXACT607"){
   accepted++;add("accepted_source:"+x.module,t&&t.source_sha256===x.sha256);
   add("accepted_object:"+x.module,t&&x.accepted_tuple.object_sha256===t.object_sha256);
   add("accepted_imports:"+x.module,t&&JSON.stringify(x.accepted_tuple.imports)===JSON.stringify(t.imports));
  }else{pending++;add("pending_not_promoted:"+x.module,!t&&/NATIVE_PENDING/.test(x.status));}
 }
 add("nineteen_accepted_four_pending",accepted===19&&pending===4);
 add("forty_four_full_contracts",input.contracts.length===44);
 for(const a of input.contracts){const x=input.sources[a.module];add("api_source:"+a.name,x&&a.source_sha256===x.sha256&&a.source_git_blob===x.git_blob);add("api_literal:"+a.name,x&&x.text.includes(a.full_text));}
 add("three_definitions",input.definitions.length===3);
 for(const d of input.definitions)add("definition_literal:"+d.name,s.includes(d.full_text));
 const oldh=input.parentHeader,newh=Object.values(ins.declarations).find(x=>x.header.startsWith("theorem returning_phase43_three_trailing_sources")).header,marker=" :\n    Head12CompleteTrace";
 const oldargs=oldh.slice(oldh.indexOf("\n"),oldh.indexOf(marker)),newargs=newh.slice(newh.indexOf("\n"),newh.indexOf(marker));
 const oldbody=oldh.slice(oldh.indexOf(marker)+4).replace(/\s*:=$/,""),newbody=newh.slice(newh.indexOf(marker)+4).replace(/\s*:=$/,"");
 add("same_physical_parameters",oldargs===newargs);
 add("literal_twelve_to_thirteen_prefix",newbody===oldbody+" ∧ ThreeTrailingTrace Q");
 add("same_parent_call_once",(s.match(/:= returning_phase43_three_five_following Q h hsix hp hk3/g)||[]).length===1);
 add("twelve_prior_constructor_fields",s.includes("exact ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,\n    hSeven,hSame,hFollowing,hnew⟩"));
 add("full_phase52_equation_kept",s.includes("phase52FifteenResidual Y=S++[10] ∧\n      exitCarry J 0=1 ∧ Phase52TrailingSources J Y"));
 add("full_phase50_equation_kept",s.includes("phase50SevenResidual X 15=J++[16] ∧\n      exitCarry D 0=0 ∧ Phase50TrailingSources D X"));
 add("phase52_rows_exact",s.includes("j=12 ∧ exitCarry P 0=0 ∧ y=5 ∧ exitCarry Y 1=0")&&s.includes("j=16 ∧ exitCarry P 0=1 ∧ y=14 ∧ exitCarry Y 1=1"));
 add("phase50_rows_exact",s.includes("d=4 ∧ exitCarry P 0=0 ∧ x=8 ∧ exitCarry X 1=0")&&s.includes("d=8 ∧ exitCarry P 0=1 ∧ x=17 ∧ exitCarry X 1=1"));
 add("phase52_true_aligned_prefix_quotient",s.includes("aligned P 0 ((j+1)/10)"));
 add("phase50_true_aligned_prefix_quotient",s.includes("aligned P 0 (d/10)"));
 add("J_nil_rejected_by_actual_forward_port",s.includes("have hbad : (0:Nat)=1")&&s.includes("simpa only [hnil,exitCarry] using hJf"));
 add("D_nil_rejected_by_full_terminal16",s.includes("have hbad : (14:Nat)=16")&&s.includes("congrArg (fun A : List Nat => A.reverse.headD 0) hmap"));
 add("generic_last_cell_retains_full_target",s.includes("headpad::(digits (P++[a]).reverse high).reverse)=T++[terminal]"));
 add("prefix_nil_not_excluded",!Object.values(ins.declarations).filter(x=>x.header.startsWith("theorem phase5")).some(x=>x.header.includes("≠[]")||x.header.includes("≠ []")));
 add("uses_existing_aligned_append",s.includes("using aligned_append P [a] low high"));
 add("uses_exact_list_zip_append",s.includes("List.zipWith_append (f := fun a b : Nat => a+b)"));
 add("physical_forward_port_from_same_accepted_trace",s.includes("have hlate : FortySixFiftyTrace Q := hHead12.2.2.2.2.2.1")&&s.includes("using h49fold"));
 add("same_Q49_head7_transport",s.includes("simpa only [h49,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h49fold"));
 add("literal_Q_tail_conclusion",s.includes("Phase50TrailingSources (Q 49).tail (Q 50).tail ∧\n    Phase52TrailingSources (Q 51).tail (Q 52).tail"));
 add("pending86d_full_env_peer",H.sha256(input.parentPeer)==="3c6d4f563d5c77ffe10073dd1fdf8d1c89a6a582bd02a9195a94f5f94bf5a11c");
 add("preflight_binder_inverse",s.replace(/\bheadpad\b/g,"first")===input.staging);
 return {schema:"p196-author-source-data-checks-v1",status:checks.every(x=>x.pass)?"PASS_DATA_ONLY":"FAIL_DATA_ONLY",checks_count:checks.length,checks,execution:{compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,proof_replays:0,finite_word_queries:0,scalar_enumerations:0,ref_actions:0}};
}
