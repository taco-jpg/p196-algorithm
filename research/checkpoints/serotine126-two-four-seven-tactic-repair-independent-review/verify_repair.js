function verifyTwoFourRepair(I,H,parse){
 const checks=[],ck=(group,name,pass)=>checks.push({group,name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinok=(text,p)=>{const h=H.pin(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob_sha1===(p.git_blob_sha1||p.git_blob);};
 const old=I.baseline_source.content,now=I.source.content,audit=I.audit.content,peer=JSON.parse(I.baseline_peer.content);
 for(const key of ["source","audit","baseline_source","baseline_audit","baseline_peer","diagnostic","saved_acceptance"])ck("text_identity",key,pinok(I[key].content,I[key]));
 ck("text_identity","current_source_expected",I.source.bytes===14610&&I.source.sha256==="7cbe90ddf7c401e985be005bc098f18a51fdb3557f9e37db7c43bc51d1e42c04"&&I.source.git_blob_sha1==="a20184a770a7859f81ad14c4635330a9e7d3ee43");
 ck("text_identity","current_audit_expected",I.audit.bytes===1956&&I.audit.git_blob_sha1==="abdd1db3d44378b738e1ee30362ee0929018a853");
 ck("text_identity","paired_origins",I.source.commit==="75db64f8723b4f8e657b01dd956a3b8db4a49911"&&I.audit.commit===I.source.commit);
 ck("genuine_baseline","standard_schema_status",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.native_acceptance===false&&peer.checks_failed===0&&eq(peer.blockers,[]));
 ck("genuine_baseline","exact_original_report_pin",pinok(I.baseline_peer.content,I.baseline_provenance.baseline_genuine_review)&&I.baseline_provenance.baseline_genuine_review.commit==="dc84bf0dea12ac129c53913bdb8aff293dc851b5");
 ck("genuine_baseline","exact_old_pair",peer.reviewed_commit==="d682f0ec4dc6b93aa1f4e954311b7363194cf15e"&&pinok(old,peer.source)&&pinok(I.baseline_audit.content,peer.audit));
 const od=parse(old),nd=parse(now),changed=[];
 ck("whole_source_delta","eighteen_declarations",od.length===18&&nd.length===18);
 for(let i=0;i<nd.length;i++){
   const o=od[i],n=nd[i];
   ck("declaration_headers",n.name,n.name===o.name&&n.kind===o.kind&&n.private===o.private&&n.header===o.header);
   if(n.body!==o.body)changed.push(n.name);
   if(n.name!=="growing_four_seven_third")ck("other_complete_declarations",n.name,n.raw===o.raw);
 }
 ck("whole_source_delta","one_private_body_only",eq(changed,["growing_four_seven_third"])&&nd.find(x=>x.name===changed[0]).private);
 const o=od.find(x=>x.name==="growing_four_seven_third"),n=nd.find(x=>x.name==="growing_four_seven_third");
 ck("whole_source_delta","whole_forward",old.split(o.raw).length===2&&old.replace(o.raw,n.raw)===now);
 ck("whole_source_delta","whole_inverse",now.split(n.raw).length===2&&now.replace(n.raw,o.raw)===old);
 ck("whole_source_delta","minus115_bytes",H.pin(now).bytes-H.pin(old).bytes===-115);
 ck("whole_source_delta","actual_audit_exact",audit===I.baseline_audit.content);
 const expectedOld='    rcases hvCases with rfl | rfl <;>\n    simp only [Nat.zero_add,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd,\n      Nat.reduceSub,Nat.reduceMod] at _hback _hout ⊢\n  all_goals\n    first\n    | omega\n    | exact ⟨by omega,by omega,by omega,by omega,by omega⟩';
 const expectedNew='    rcases hvCases with rfl | rfl\n  all_goals\n    first\n    | omega\n    | exact ⟨by first | rfl | omega,by omega,by omega,by omega,by omega⟩';
 ck("tactic_delta","exact_suffix",o.body.includes(expectedOld)&&n.body.includes(expectedNew)&&o.body.replace(expectedOld,expectedNew)===n.body);
 ck("tactic_delta","five_bit_splits_retained",["hzCases","hhCases","hrCases","hbCases","hvCases"].every(x=>n.body.includes("rcases "+x+" with rfl | rfl")));
 ck("tactic_delta","five_conjunct_statement_preserved",n.header.includes("b = 1 ∧ x = v+9*h ∧ (x+z)/10 = h ∧ h ≤ v+z ∧ h ≤ v+r"));
 ck("tactic_delta","no_goal_wide_simp_in_changed_proof",!n.body.includes("simp only")&&n.body.includes("by first | rfl | omega"));
 const publicOld=od.filter(x=>!x.private),publicNew=nd.filter(x=>!x.private);
 ck("public_api","one_exact_public_block",publicNew.length===1&&publicOld.length===1&&publicNew[0].raw===publicOld[0].raw);
 const name=publicNew[0].name,endpoint=I.module+"."+name;
 const rawType=publicNew[0].header.slice(("theorem "+name).length),examples=Array.from(audit.matchAll(/^example\b/gm));
 const rawAudit=audit.slice(examples[0].index+examples[0][0].length,audit.indexOf(":=",examples[0].index));
 ck("public_api","one_full_example",examples.length===1);
 ck("public_api","exact_endpoint",endpoint===I.endpoint&&eq(peer.endpoints,[endpoint]));
 ck("public_api","literal_raw_type",rawType===rawAudit);
 ck("public_api","complete_trimmed_type",rawType.trim()===rawAudit.trim()&&rawType.trim()===peer.full_public_types[endpoint]&&rawAudit.trim()===peer.full_expanded_types[endpoint]);
 ck("public_api","thirteen_arguments",audit.includes(endpoint+" k W b v d hk hc hW hb hv h0 h1 h2"));
 ck("public_api","premises_preserved",rawType.includes("(hk : 0 < k)")&&rawType.includes("(hc : Canonical (orbit 196 k) d W)")&&rawType.includes("(hW : 4 ≤ W)")&&rawType.includes("(hb : b ≤ 1) (hv : v ≤ 1)"));
 ck("public_api","full_actual_predecessor_join",rawType.includes("Canonical (orbit 196 (k-1)) a L")&&rawType.includes("nextWidth (columnSum a L) L = W")&&rawType.includes("nextColumns (columnSum a L) L i = columnSum d W i"));
 ck("public_api","both_cut_correlations",rawType.includes("h ≤ v+z ∧ h ≤ v+r")&&rawType.includes("[0,1,z,h]")&&rawType.includes("[1,z,h,r]"));
 const importLines=t=>Array.from(t.matchAll(/^import (.+)$/gm),m=>m[1]),options=t=>Array.from(t.matchAll(/^set_option (.+)$/gm),m=>m[1]);
 ck("unchanged_controls","imports",eq(importLines(now),importLines(old))&&eq(importLines(audit),[I.module]));
 ck("unchanged_controls","source_options",eq(options(now),options(old)));
 ck("unchanged_controls","source_print",eq(Array.from(now.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[endpoint]));
 ck("unchanged_controls","audit_print",eq(Array.from(audit.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[endpoint]));
 ck("unchanged_controls","namespace_print_placement",now.indexOf("#print axioms "+endpoint)>now.indexOf("namespace "+I.module)&&now.indexOf("#print axioms "+endpoint)<now.lastIndexOf("end "+I.module));
 ck("unchanged_controls","no_escape_or_placeholder",!/\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b|#eval|#run|run_tac|implemented_by/m.test(now+audit));
 const diag=I.diagnostic.content,receipt=JSON.parse(I.saved_acceptance.content);
 ck("saved_original","exact_evidence_commit",I.diagnostic.commit==="bafb6ba363d3aaa0abd673959f5332fdd06f3903"&&I.saved_acceptance.commit===I.diagnostic.commit);
 ck("saved_original","thirteen_same_site_errors",(diag.match(/\.lean:190:16: error: omega could not prove the goal:/g)||[]).length===13&&(diag.match(/No usable constraints found/g)||[]).length===13);
 ck("saved_original","failed_sorry_diagnostic_separate",diag.includes("sorryAx")&&!now.includes("sorryAx"));
 ck("saved_original","original_baseline_first_leaf",old.split("\n")[189].trim()==="| exact ⟨by omega,by omega,by omega,by omega,by omega⟩");
 ck("saved_original","accepted_source35_only",receipt.accepted_module_count===1&&receipt.accepted_endpoint_count===2&&eq(receipt.partition.accepted,["P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint"]));
 ck("saved_original","two_four_failed_partition",eq(receipt.partition.failed,[I.module])&&eq(receipt.partition.unattempted,["P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile","P196.Actual196NongrowthAdjacency.FourElevenThirteenAffineIncomingProfile"]));
 const failed=receipt.stages.find(x=>x.name==="02-compile");
 ck("saved_original","exact_failed_source",receipt.identity.run_id===51958377667&&receipt.identity.job_id===160645782189&&failed.module===I.module&&failed.status==="FAILED"&&failed.returncode===1&&failed.source_hashes_before[I.module]===I.baseline_source.sha256);
 ck("saved_original","no_failed_target_object",failed.object_hashes_after[I.module]===null);
 if(I.author_docs){
   for(const [name,d] of Object.entries(I.author_docs))ck("author_docs",name,pinok(d.content,d));
 }
 const groups={};for(const c of checks){groups[c.group]??={passed:0,failed:0};groups[c.group][c.pass?"passed":"failed"]++;}
 return{schema:"p196-r126-two-four-tactic-repair-executed-review-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,groups,checks,full_public_types:{[endpoint]:rawType.trim()},full_expanded_types:{[endpoint]:rawAudit.trim()},raw_public_types:{[endpoint]:rawType},raw_expanded_types:{[endpoint]:rawAudit},argument_order:["k","W","b","v","d","hk","hc","hW","hb","hv","h0","h1","h2"],changed_declarations:changed,native_acceptance:false};
}

