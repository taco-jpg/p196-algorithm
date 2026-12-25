function validate(input,H){
 const checks=[],check=(n,p)=>checks.push({name:n,pass:Boolean(p)}),a=input.author,s=a["RootEightPhaseSixThirteenTwelveSevenLower.lean"],b=input.bindings;
 for(const r of input.author_rows){check("author_sha:"+r.path,H.sha256(a[r.path])===r.sha256);check("author_size:"+r.path,H.utf8(a[r.path]).length===r.utf8_bytes);}
 for(const r of input.support_rows){check("support_sha:"+r.path,H.sha256(input.support[r.path])===r.sha256);check("support_size:"+r.path,H.utf8(input.support[r.path]).length===r.utf8_bytes);}
 const core=JSON.parse(input.support["accepted501_core.json"]);check("exact501",core.pairs.length===501&&H.sha256(input.support["accepted501_core.json"])===b.accepted_core_sha256);
 const authorBindings=JSON.parse(a["dependency_bindings.json"]);
 for(const r of authorBindings.accepted_transitive_api_snapshots){check("accepted_tuple:"+r.tuple.module,(()=>{const e=core.pairs.find(x=>x.module===r.tuple.module),t=r.tuple;return e&&e.module===t.module&&e.source_sha256===t.source_sha256&&e.object_sha256===t.object_sha256&&JSON.stringify(e.imports)===JSON.stringify(t.imports)&&JSON.stringify(Object.keys(e).sort())===JSON.stringify(Object.keys(t).sort());})());check("accepted_source:"+r.tuple.module,H.sha256(a[r.snapshot.path])===r.tuple.source_sha256);}
 check("parent_source_exact",H.sha256(a[b.direct_pending_parent.source.path])===b.direct_pending_parent.source.sha256);
 check("parent_review_exact",H.sha256(a[b.direct_pending_parent.review.path])===b.direct_pending_parent.review.sha256);
 const full={...a,...Object.fromEntries(Object.entries(input.support).map(([k,t])=>["review_support/"+k,t]))};
 for(const r of b.complete_contracts){const d=H.inspectLeanSource(full[r.path]).declarations[r.name];check("complete_api:"+r.name,d&&d.header===r.header&&H.sha256(full[r.path])===r.source_sha256);}
 const old=b.parent_header.replace("returning_phase0_seven_thirteen_twelve_sixteen_two_sources","returning_phase0_seven_thirteen_twelve_seven_lower").replace(/\s*:=\s*$/,"");
 check("literal156_field_header",b.current_header.startsWith(old));
 check("exact156_constructor_prefix",b.parent_constructor_fields.length===156&&b.current_constructor_fields.length===158&&JSON.stringify(b.parent_constructor_fields)===JSON.stringify(b.current_constructor_fields.slice(0,156))&&JSON.stringify(b.current_constructor_fields.slice(-2))===JSON.stringify(["hlower","heleven"]));
 const i=H.inspectLeanSource(s),m=JSON.parse(a["manifest.json"]);
 check("two_exact_public_headers",Object.keys(i.declarations).length===2&&JSON.stringify(i.audits)===JSON.stringify(m.public_endpoints));
 check("single_direct_import",JSON.stringify(i.imports)===JSON.stringify([b.direct_pending_parent.module]));
 check("exact_seven_peel_definition",input.support["RootEightOpeningThirteenTwelvePhaseFourPeel.lean"].includes(b.seven_thirteen_abbrev));
 check("exact_four_opening_definition",input.support["RootEightOpeningThirteenTwelvePhaseFour.lean"].includes(b.four_opening_abbrev));
 for(const[n,t]of [
 ["actual_J_reverse1","(hJr : exitCarry J.reverse 1=0)"],
 ["actual_aligned_K","(himage : K=N152CarrySeparation.NeutralRunInverse.aligned J 1 1)"],
 ["neutral_tail_inlet","aligned N ((j+1)/10) 1"],
 ["actual_suffix_carry","let c := exitCarry N.reverse 1"],
 ["actual_K_reverse_carry","let d := exitCarry L.reverse 0"],
 ["explicit_c_normalization","exit_append,exitCarry,c"],
 ["explicit_d_normalization","exit_append,exitCarry,d"],
 ["same_original_producer","returning_phase0_seven_thirteen_twelve_sixteen_two_sources Q h F7 hrow7"],
 ["same_J_seven_peel","hJlower,hJupper⟩ := hseven ht"],
 ["exact_physical_bound_arguments","J K hJ hK hKfixed hports.2.2.2 hJlower"],
 ["exact_real_low_inlet","[ht,hports.2.2.1,Nat.reduceDiv,Nat.reduceAdd]"],
 ["full_terminal4","phase6Residual K 6=F7++[4]"],
 ["explicit_target_nonempty","exact False.elim (hF7ne rfl)"],
 ["t7_lower","have hlower : t=7 → 12≤F7.headD 0"],
 ["head11_restriction","have heleven : F7.headD 0=11 → m=6 ∧ (t=3 ∨ t=13)"],
 ["unchanged_heartbeat","set_option maxHeartbeats 4000000"]
 ])check(n,s.includes(t));
 check("no_proof_shortcuts",!/\b(?:sorry|admit|native_decide|run_tac|evalTactic|by_contra)\b/.test(s));
 check("no_bad_reduction_rw",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce/s.test(s));
 check("no_external_census_in_source",!/\bFin\s+\d+|\binterval_cases\b/.test(s));
 check("outside36_native_pending",m.selected_in_completion36===false&&m.native_gate==="PENDING"&&b.scope==="OUTSIDE_FIXED_COMPLETION36");
 return {schema:"p196-independent-source-data-checks/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,checks,compiler_executed:false,numeric_enumeration_executed:false};
}