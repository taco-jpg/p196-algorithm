function checkTenPredecessorComposition(I,H,parse){
 const checks=[],ck=(name,p)=>checks.push({name,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const A=I.api,ds=parse(I.source),f=A.endpoints[0],d=ds[0],raw=d.header.slice(("theorem "+d.name).length);
 ck("one_public_no_private",ds.length===1&&!d.private&&f===A.module+"."+d.name);
 for(const r of ["source","audit"])ck(r+"_pin",eq(H.pin(I[r]),{bytes:A[r].bytes,sha256:A[r].sha256,git_blob_sha1:A[r].git_blob_sha1}));
 ck("paired_origins",A.source.commit===A.audit.commit&&A.source.commit===A.paired_source_commit);
 const ex=I.audit.indexOf("\nexample"),ar=I.audit.slice(ex+8,I.audit.indexOf(":=",ex));
 ck("literal_full_type",raw===ar&&raw===A.raw_public_types[f]&&raw.trim()===A.full_public_types[f]&&ar.trim()===A.full_expanded_types[f]);
 ck("nine_actual_audit_callers",A.explicit_argument_counts[f]===9&&I.audit.includes("exact "+f+" k W d hk hc hW h0 h1 h2"));
 ck("three_exact_imports",eq(I.source.match(/^import .+$/gm),I.providers.map(p=>"import "+p.module)));
 ck("three_real_public_calls",(I.body.match(/^\s+P196\.Actual196NongrowthAdjacency\./gm)||[]).length===3);
 for(const p of I.providers){
  ck("provider_source_"+p.role,H.pin(p.source_text).git_blob_sha1===p.source.git_blob_sha1&&H.pin(p.source_text).sha256===p.source.sha256);
  ck("provider_audit_"+p.role,H.pin(p.audit_text).git_blob_sha1===p.audit.git_blob_sha1&&H.pin(p.audit_text).sha256===p.audit.sha256);
  const n=p.used_endpoint.split(".").pop(),q=parse(p.source_text).find(x=>!x.private&&x.name===n);
  ck("provider_full_type_"+p.role,q.header.slice(("theorem "+n).length).trim()===p.full_used_type);
  const call=p.audit_text.indexOf("exact "+p.used_endpoint),start=p.audit_text.lastIndexOf("\nexample",call),at=p.audit_text.slice(start+8,p.audit_text.indexOf(":=",start));
  ck("provider_literal_audit_"+p.role,call>=0&&at.trim()===p.full_used_type);
  ck("actual_provider_call_"+p.role,I.body.includes(p.used_endpoint+"\n      "+I.reuse.actual_provider_calls.find(c=>c.provider===p.role).arguments));
 }
 ck("ten_original_times",(raw.match(/Canonical \(orbit 196 \(k-/g)||[]).length===10);
 ck("ten_admissible_rows",(raw.match(/Admissible /g)||[]).length===10);
 ck("ten_exact_widths",(raw.match(/nextWidth /g)||[]).length===10);
 ck("ten_complete_joins",(raw.match(/nextColumns /g)||[]).length===10);
 ck("ten_declared_rows",I.rows.length===10&&I.rows.every((r,i)=>r.n===i+1));
 ck("width_sequence",eq(I.rows.map(r=>r.w),["W","W","W","(W-1)","(W-1)","(W-2)","(W-2)","(W-2)","(W-3)","(W-3)"]));
 ck("clock_sequence",eq(I.rows.map(r=>r.clock),[0,0,0,1,0,1,0,0,1,0]));
 ck("guard_at_least10",raw.includes("(hk : 10 ≤ k)")&&I.body.includes("have hk32 : 3 ≤ k-4 := by omega")&&I.body.includes("have hkd31 : 4 ≤ k-6 := by omega"));
 ck("derived_width9",raw.includes("9 ≤ W ∧")&&I.body.includes("have hW9 : 9 ≤ W := by omega"));
 ck("same_fourth_input",I.body.includes("(k-4) (W-1) d4 hk32 c4 hWm1 hd40 hd41 hd42"));
 ck("same_sixth_input",I.body.includes("(k-6) (W-2) x y d6 hkd31 c6 hWm2 hx hy hd60 hd61 hd62"));
 ck("six_time_normalizations",["ht5","ht6","ht7","ht8","ht9","ht10"].every(t=>I.body.includes("have "+t+" :")&&I.body.includes("rw ["+t)));
 ck("both_width_normalizations",I.body.includes("have hw2 : (W-1)-1 = W-2")&&I.body.includes("have hw3 : (W-2)-1 = W-3"));
 ck("all_sixth_width_fields",I.body.includes("rw [hw2] at a6 w6 j6 g6 p6 l6 r6"));
 ck("all_last_width_fields",I.body.includes("rw [hw3] at a9 g9 w9 j9 p9 l9 r9 a10 g10 w10 j10 p10 l10 r10"));
 ck("selected_bits_substituted",["subst x","subst y","subst c"].every(s=>I.body.includes(s)));
 ck("sixth_exact_selected_prefix",raw.includes("[14,3,6]")&&raw.includes("[0,1,0,0]")&&raw.includes("[1,0,0,h6]"));
 ck("ninth_bit_correlation",raw.includes("[12,7+9*b,9+9*b]")&&raw.includes("[0,1,b,b]")&&raw.includes("[1,b,b,h9]")&&raw.includes("h9 ≤ b"));
 ck("all_residual_arms",raw.includes("[6,3+5*b,9+5*e]")&&raw.includes("e ≤ 1 ∧ b+e ≤ 1")&&raw.includes("[0,0,0,e]")&&raw.includes("[0,0,1-b,1-b]"));
 ck("all80_returned_fields",I.body.includes(I.expected_return));
 ck("whole_source_assembly",I.assembly.parts.map(p=>p.text).join("")===I.source);
 ck("source_assembly_part_pins",I.assembly.parts.every(p=>H.pin(p.text).git_blob_sha1===p.git_blob_sha1));
 for(const peer of I.peers){const p=I.providers.find(p=>p.source.commit===peer.data.reviewed_commit);
  ck("genuine_provider_"+peer.git_blob_sha1,!!p&&peer.data.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.data.checks_failed===0&&peer.data.blockers.length===0&&peer.data.full_public_types[p.used_endpoint]===p.full_used_type);
 }
 for(const r of ["source","audit"]){
  ck(r+"_one_inside_print",(I[r].match(/^#print axioms /gm)||[]).length===1&&I[r].indexOf("#print axioms "+f)<I[r].indexOf("\nend "+A.module));
  ck(r+"_options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(s=>I[r].includes("set_option "+s)));
 }
 ck("no_placeholders",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/).test(I.source));
 ck("no_scalar_or_private_reproof",I.reuse.private_copies===0&&I.reuse.new_scalar_proofs===0&&I.reuse.new_scalar_assignments===0&&I.reuse.accepted_scalar_reruns===0);
 ck("source_only_native_pending",A.native_acceptance===false&&I.reuse.native_acceptance===false);
 return{schema:"p196-eleven-nine-ten-predecessor-author-check-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false,independent_source_review:"ASSIGNED_TO_R134_PENDING",scalar_executions:0};
}
