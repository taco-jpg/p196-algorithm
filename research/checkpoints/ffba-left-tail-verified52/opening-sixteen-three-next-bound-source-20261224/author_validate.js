function validate(input,p,H) {
 const checks=[], ck=(name,pass)=>checks.push({name,pass:!!pass});
 for(const r of input.files)ck("exact-file:"+r.path,typeof p[r.path]==="string"&&H.sha256(p[r.path])===r.sha256&&H.utf8(p[r.path]).length===r.utf8_bytes);
 const s=p[input.source_path],i=H.inspectLeanSource(s),headers=x=>Object.fromEntries(Object.entries(x.declarations).map(([k,v])=>[k,v.header]));
 ck("current-source-pin",H.sha256(s)===input.source_sha256&&H.utf8(s).length===input.source_utf8_bytes);
 ck("current-source-cloud-readback",input.source_blob_readback_exact);
 ck("direct-imports",JSON.stringify(i.imports)===JSON.stringify(input.expected_direct_imports));
 ck("two-audits",i.audits.length===2&&JSON.stringify(i.audits)===JSON.stringify(input.expected_endpoints));
 ck("four-complete-headers",Object.keys(i.declarations).length===4&&JSON.stringify(headers(i))===JSON.stringify(input.expected_declarations));
 const old=p["history/namespace_37d/source.lean"];
 ck("original-preflight-pin",H.sha256(old)===input.original_source_sha256);
 ck("exact-namespace-delta",s.replace("end OpeningSixteenThreeNextBound\n\nopen PhaseSixThirteenTwelveSixteenSources\n","end OpeningSixteenThreeNextBound\n\n")===old);
 ck("all-prior-headers-retained",JSON.stringify(headers(i))===JSON.stringify(headers(H.inspectLeanSource(old))));
 const parent=p["support/RootEightPhaseSixThirteenTwelveSixteenPeel.lean"],pi=H.inspectLeanSource(parent);
 const ph=pi.declarations["UniformCapLeftTailDynamics."+input.physical_parent_name].header,ch=i.declarations["UniformCapLeftTailDynamics."+input.physical_current_name].header;
 ck("literal-full-parent-header-prefix",ch.startsWith(ph.replace("theorem "+input.physical_parent_name,"theorem "+input.physical_current_name).replace(/ :=$/,"")+" ∧\n"));
 const final=x=>{const t=x.slice(x.lastIndexOf("\n  exact ⟨"));return t.slice("\n  exact ⟨".length,t.indexOf("⟩\n\n#print")).split(",").map(y=>y.trim()).filter(Boolean);};
 const pc=final(parent),nc=final(s);
 ck("parent-exact156",pc.length===156&&JSON.stringify(pc)===JSON.stringify(input.parent_constructor));
 ck("current157-prefix156",nc.length===157&&JSON.stringify(nc.slice(0,156))===JSON.stringify(pc)&&nc[156]==="hthree_next");
 const body=s.slice(s.indexOf(":= by",s.indexOf("theorem "+input.physical_current_name)));
 ck("one-same-parent-producer",(body.match(new RegExp(input.physical_parent_name+" Q h F7 hrow7","g"))||[]).length===1);
 for(const [name,token]of Object.entries({
 same_original_LjN:":= hsixteen_two h16",same_C1_tail:"C1 N w hC1 hw h4",same_original_J:"using hJword",
 original_phase4:"using h4rest",actual_aligned_tail:"using hLimage",actual_forward_carry:"using hNf",
 phase6_terminal4:"phase6Residual L 9=F7.tail++[4]",phase2_terminal16:"phase2Residual E1 s=D1++[16]",
 complete_terminal10:"phase4Residual T z=N++[10]",both_reverse_inlets:"exitCarry N.reverse 1=1",
 source_nil:"rcases hw with rfl|rfl <;> simp [phase4Residual,digits,exitCarry] at hfull",
 source_singleton:"rcases hk with rfl|rfl <;> simp [phase4Residual,digits,exitCarry] at htwo",
 terminal_nonempty:"have hTne : T≠[]",target_nil:"cases N with\n        | nil => simp",
 forward_transport:"exitCarry (k::z::T) (w/10)=exitCarry T (z/10)",
 reverse_transport:"(k+(z+exitCarry T.reverse 1)/10)/10",
 sharper_z11:"z=11 → N.headD 0≤11"
 }))ck(name,s.includes(token));
 ck("accepted-preimage-reused",(s.match(/exact ffba_opening_phase4_preimage/g)||[]).length===2);
 const deps=JSON.parse(p["dependency_bindings.json"]),peel=H.inspectLeanSource(p["support/RootEightOpeningThirteenTwelvePhaseFourPeel.lean"]);
 ck("private-factor-complete-header",peel.declarations[deps.pending_private_api.declaration].header===deps.pending_private_api.header);
 ck("private-factor-name",s.includes(String.fromCharCode(96)+deps.pending_private_api.declaration));
 for(const r of deps.support_files)ck("support-pin:"+r.path,H.sha256(p[r.path])===r.source_sha256&&H.utf8(p[r.path]).length===r.utf8_bytes);
 const last=JSON.parse(p["accepted_getLastD_api_binding.json"]);
 for(const [ix,r]of last.tuples.entries())ck("accepted-getLastD-support-"+ix,H.sha256(p[last.usage[ix].source])===r.source_sha256&&p[last.usage[ix].source].split("\n")[last.usage[ix].line-1]===last.usage[ix].exact);
 ck("registry-current",JSON.parse(p["axiom_registry.json"]).source_sha256===input.source_sha256);
 ck("fixed-options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxRecDepth 10000")&&s.includes("set_option maxHeartbeats 4000000"));
 ck("no-new-axiom-or-placeholder",!/\b(sorry|admit|axiom|native_decide|run_tac)\b/.test(s.replace(/#print axioms[^\n]*/g,"")));
 ck("no-unavailable-reduceEq",!s.includes("Nat.reduceEq"));
 ck("no-proof-execution",input.runtime_policy.proof_executions===0&&input.runtime_policy.accepted_replays===0&&input.runtime_policy.census_queries===0);
 return {schema:"p196-source-text-validation/v1",status:checks.every(c=>c.pass)?"PASS_TEXT_HASH_API_TRANSPORT_ONLY":"FAIL",module:input.module,source_sha256:input.source_sha256,checks,check_count:checks.length,failed:checks.filter(c=>!c.pass),proof_executions:0,native_acceptance:"PENDING",mathematical_peer_review:"SEPARATE_ROOT_REVIEW_PENDING"};
}
