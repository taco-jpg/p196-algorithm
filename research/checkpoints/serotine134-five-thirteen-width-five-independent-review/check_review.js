function runReview(I,H,P){
const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),g=p=>p.git_blob??p.git_blob_sha1,pe=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&g(a)===g(b),co=t=>t.replace(/\s+/g,"");
const balance=t=>{const a=[],m={")":"(","]":"[","}":"{"};for(const c of t){if("([{".includes(c))a.push(c);else if(")]}".includes(c)&&a.pop()!==m[c])return false;}return !a.length;};
const pre="research/checkpoints/serotine126-five-thirteen-width-five-closure",pair="f8fed63b77105e20d7395ec25b2d3136e3d6b1a8",doc="4eb2dcfe5541e923e036af1ead616a8ddcc624e7",fin="313bbda2ce567b799fdffe0bfb4b0165ef73855e",mod="P196.Actual196NongrowthAdjacency.FiveThirteenWidthFiveClosure";
const S=I.source.content,A=I.audit.content,api=JSON.parse(I.api.content),ar=JSON.parse(I.author_receipt.content),D=I.author_documents;
const ai=JSON.parse(D["AUTHOR_INPUTS.json"].content),reuse=JSON.parse(D["REUSE_AND_DEPENDENCY_BINDINGS.json"].content),asm=JSON.parse(D["SOURCE_ASSEMBLY.json"].content),ac=JSON.parse(D["AUTHOR_CHECKS.json"].content),prior=JSON.parse(D["PRE_PUBLICATION_NOTES.json"].content);
const ds=P.declarations(S),pub=ds.filter(d=>!d.private),priv=ds.filter(d=>d.private),au=P.auditExamples(A),names=["actual196_two_eighteen_eighteen_width_five_impossible","actual196_five_thirteen_three_affine_width_six"],ep=names.map(n=>mod+"."+n);
const args=[["k","W","d","hk","hcanon","hW","h0","h1","h2"],["k","W","b","c","d","hk2","hcanon","hW","hbb","hcb","h0","h1","h2"]];
const files=[I.source,I.audit,I.api,I.author_receipt,...Object.values(D),...Object.values(I.main_receipt_join)];
ck("22 complete source/document versions",files.length===22&&new Set(files.map(f=>f.path)).size===22);
for(const f of files){ck("complete pin "+f.path,pe(H(f.content),f.pin));ck("returned/requested blob "+f.path,H(f.content).git_blob===f.reported_git);}
for(const [k,f]of Object.entries(I.dependencies))ck("actual dependency "+k,pe(H(f.content),f.pin)&&H(f.content).git_blob===f.reported_git);
ck("actual main genuine report",pe(H(I.current_main_review.content),I.current_main_review.pin)&&H(I.current_main_review.content).git_blob===I.current_main_review.reported_git);
ck("paired source and audit origins",I.source.commit===pair&&I.audit.commit===pair&&I.source.path===pre+"/sources/FiveThirteenWidthFiveClosure.lean.txt"&&I.audit.path===pre+"/sources/ImportedAudit.lean.txt");
ck("source fixed identity",H(S).bytes===8662&&H(S).git_blob==="454d9f3ce041ed538187bf8ed51224cd059d076c"&&H(S).sha256==="d280c965fc23fb6becde0312685276c74e52acafa7bf6bc6d7e4c8746dafd945");
ck("audit fixed identity",H(A).bytes===1289&&H(A).git_blob==="7965795b1eb9fdee7ab8b770b9e9336958d4cf68"&&H(A).sha256==="a36261e0c71c84fe226daafdbf7a7543bae92be5a2aa37718f9327af2dbb6e62");
ck("two public, ten private, two audit statements",pub.length===2&&priv.length===10&&ds.length===12&&au.length===2&&eq(pub.map(x=>x.name),names));
ck("exact namespace",S.includes("namespace "+mod+"\n")&&S.endsWith("end "+mod+"\n"));
const imports=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.FiveThirteenThreeAffineIncomingProfile"];
ck("only Foundation and public main imports",eq(S.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),imports));
ck("audit only current module",eq(A.split("\n").filter(x=>x.startsWith("import ")),["import "+mod]));
for(const [r,t]of[["source",S],["audit",A]])ck("strict options "+r,t.includes("set_option autoImplicit false")&&t.includes("set_option Elab.async false")&&t.includes("set_option maxRecDepth 100000")&&t.includes("set_option maxHeartbeats 4000000")&&!/set_option\s+linter\./.test(t));
ck("no holes or bypasses",!/\b(sorry|admit|native_decide|unsafe|run_tac)\b/.test(S+A)&&!/^\s*(axiom|constant)\s+/m.test(S+A));
ck("all current headers balanced",ds.every(d=>balance(d.raw_type)));
for(let i=0;i<2;i++){
const p=pub[i],a=au[i],e=ep[i],x=I.public_api[i];
ck("literal raw type "+e,p.raw_type===a.raw_type&&balance(p.raw_type));
ck("full raw and trimmed sizes "+e,H(p.raw_type).bytes===[207,266][i]&&H(p.raw_type.trim()).bytes===[201,260][i]);
ck("all explicit callers "+e,eq(P.explicitArguments(p.raw_type),args[i])&&eq(x.args,args[i]));
ck("literal full audit application "+e,a.body.trim().replace(/\s+/g," ")===e+" "+args[i].join(" "));
ck("both axiom print requests "+e,S.includes("#print axioms "+p.name+"\n")&&A.includes("#print axioms "+e+"\n"));
ck("API complete raw maps "+e,api.full_type_raw_map[e]===p.raw_type&&api.audit_full_type_raw_map[e]===a.raw_type);
ck("API complete trimmed maps "+e,api.full_type_map[e]===p.raw_type.trim()&&api.audit_full_type_map[e]===a.raw_type.trim());
ck("API complete caller maps "+e,api.caller_counts[i]===args[i].length&&eq(api.caller_names[e],args[i]));
ck("independent full type extraction "+e,x.raw_type===p.raw_type&&x.trim_type===p.raw_type.trim()&&pe(x.raw_pin,H(p.raw_type))&&pe(x.trim_pin,H(p.raw_type.trim())));
}
ck("API immutable role pins",api.source_origin.commit===pair&&api.audit_origin.commit===pair&&api.source_origin.path===I.source.path&&api.audit_origin.path===I.audit.path&&pe(api.source_origin,H(S))&&pe(api.audit_origin,H(A)));
ck("API imports/full2/native pending",api.module===mod&&api.full_statement_count===2&&eq(api.public_endpoints,ep)&&eq(api.direct_imports,imports)&&api.native_accepted===false);
ck("author exact whole input source/audit",ai.source===S&&ai.audit===A&&pe(ai.source_pin,H(S))&&pe(ai.audit_pin,H(A)));
ck("complete source assembly",asm.header+asm.donors.map(d=>d.text).join("")+asm.publics.join("")+asm.footer===S&&asm.audit===A);
ck("complete public proof assembly",asm.publics.length===2&&asm.publics.every((x,i)=>x.trimEnd()===pub[i].whole.trimEnd())&&pe(asm.source_pin,H(S))&&pe(asm.audit_pin,H(A)));
const dn=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","growing_head_small","growing_small_second_bound","ng_zero_zero"];
ck("exact ten accepted helpers and zero new scalar",eq(priv.map(d=>d.name),dn)&&eq(reuse.literal_declarations.map(d=>d.name),dn)&&reuse.literal_private_declaration_count===10&&reuse.new_scalar_count===0&&reuse.new_scalar_diagnostics===0);
for(const n of dn){
const i=n==="ng_zero_zero"?1:0,f=I.dependencies["donor_"+i],o=P.declarations(f.content).find(d=>d.name===n),d=ds.find(d=>d.name===n),b=I.literal_bindings.find(d=>d.name===n),r=reuse.literal_declarations.find(d=>d.name===n);
ck("literal complete donor "+n,o.whole===d.whole&&o.private&&d.private);
ck("documented complete donor "+n,r.text===d.whole&&pe(r,H(d.whole)));
ck("independently bound donor "+n,b.donor_index===i&&b.donor_origin.commit===f.commit&&b.donor_origin.path===f.path&&b.whole_current===d.whole&&b.whole_donor===o.whole&&b.whole_identical&&b.documented_identical&&pe(b.pin,H(d.whole)));
}
for(let i=0;i<2;i++){
const f=I.dependencies["donor_"+i],v=I.dependencies["acceptance_"+i],o=reuse.source_origins[i],n=JSON.parse(v.content),a=n.accepted.find(a=>a.module===o.module),b=ai.donor_sources[i];
ck("donor original locator "+i,f.commit===o.commit&&f.path===o.path&&pe(f.pin,o));
ck("donor embedded texts actual "+i,b.text===f.content&&b.acceptance_text===v.content);
ck("saved acceptance locator "+i,v.commit===o.saved_acceptance.commit&&v.path===o.saved_acceptance.path&&pe(v.pin,o.saved_acceptance));
ck("saved full receipt authority "+i,n.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&n.full_cohort_native_acceptance===true&&n.checks_passed===[429,531][i]&&n.checks_failed===0);
ck("accepted exact source bytes "+i,a.source_bytes===H(f.content).bytes&&a.source_sha256===H(f.content).sha256);
ck("accepted three PASS stages "+i,a.stage_receipts.length===3&&a.stage_receipts.every(x=>x.status==="PASS")&&eq(a.stage_receipts.map(x=>x.name.split("-").slice(1).join("-")),["compile","replay","audit"]));
ck("complete accepted record "+i,eq(o.saved_acceptance.record,a));
ck("accepted standard observed axioms "+i,Object.values(a.observed_axioms).every(x=>eq(x.slice().sort(),["Classical.choice","Quot.sound","propext"])));
}

ck("actual Foundation central parity definition",I.dependencies.foundation.content.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
ck("actual Foundation nextWidth definition",I.dependencies.foundation.content.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"));
const first=pub[0],second=pub[1],f=co(first.body),c=co(second.body);
ck("exact positive-time width-five obstruction",first.raw_type.includes("(hk : 0 < k)")&&first.raw_type.includes("(hW : W = 5)")&&first.raw_type.trim().endsWith(": False")&&!first.raw_type.includes("First228"));
ck("one SAME actual predecessor selection",(first.body.match(/actual_predecessor k W d hk hcanon \(by omega\)/g)||[]).length===1&&first.body.includes("obtain ⟨r,L,_hcanonR,ha,hL,hwidth,hcols⟩"));
for(const [i,y]of[[0,2],[1,18],[2,18]])ck("SAME emitted column "+i,first.body.includes("have ht"+i+" : nextColumns (columnSum r L) L "+i+" = "+y+" :=")&&first.body.includes("(hcols "+i+" (by omega)).trans h"+i));
ck("terminal carry exhaustive split",first.body.includes("by_cases hng : carry (columnSum r L) L = 0")&&first.body.includes("have hbit := carry_bounded (columnSum r L) L ha.2.2.1 L (Nat.le_refl L)")&&first.body.includes("have hg : carry (columnSum r L) L = 1 := by omega"));
ck("NG unchanged actual width",first.body.includes("have hLW : L = W := by\n      simpa only [nextWidth,if_pos hng] using hwidth")&&!/\bsubst\b/.test(first.body));
ck("initial actual low/reflected zeros",first.body.includes("have hl0 : carry (columnSum r L) 0 = 0 := rfl")&&first.body.includes("have hh0 : carry (columnSum r L) (L-0) = 0"));
ck("three accepted generic cell applications",(first.body.match(/:= ng_zero_zero /g)||[]).length===3&&f.includes("ng_cell(columnSumrL)L0002ha(byomega)hnghl0hh0ht0")&&f.includes("ng_cell(columnSumrL)L10018ha(byomega)hnghl1hh1ht1")&&f.includes("ng_cell(columnSumrL)L20018ha(byomega)hnghl2hh2ht2"));
for(const t of["change carry (columnSum r L) 1 = 0 at hl1","change carry (columnSum r L) (L-1) = 0 at hh1","change carry (columnSum r L) 2 = 0 at hl2","change carry (columnSum r L) (L-2) = 0 at hh2"])ck("normalized correlated cut "+t,first.body.includes(t));
ck("typed central third9",first.body.includes("change columnSum r L 2 = 9 at hp2"));
ck("same central parity contradiction",first.body.includes("have heven := ha.2.2.2.2 2 (by omega) (by omega)\n    rw [hp2] at heven\n    omega"));
ck("accepted growing bound at head2",first.body.includes("have hsecond := growing_small_second_bound (columnSum r L) L 2\n      ha (by omega) (by decide) (by decide) hg ht0\n    rw [ht1] at hsecond\n    omega"));
const provider=P.declarations(I.dependencies.provider_source.content).find(d=>!d.private),pa=P.auditExamples(I.dependencies.provider_audit.content)[0],full=reuse.public_dependency.module+"."+provider.name,mr=JSON.parse(I.current_main_review.content);
ck("main actual source/audit equals embedded texts",ai.public_provider.text===I.dependencies.provider_source.content&&ai.public_provider.audit===I.dependencies.provider_audit.content);
ck("main actual pair and complete pins",I.dependencies.provider_source.commit==="0f53c4aebb67813a0242a8ce08326e6b6a4b5697"&&I.dependencies.provider_audit.commit===I.dependencies.provider_source.commit&&pe(I.dependencies.provider_source.pin,reuse.public_dependency)&&pe(I.dependencies.provider_audit.pin,ai.public_provider.audit_pin));
ck("main full2371 raw source/audit type",provider.raw_type===pa.raw_type&&provider.raw_type===reuse.public_dependency.full_raw_type&&provider.raw_type===ai.public_provider.raw_type&&H(provider.raw_type).bytes===2371&&balance(provider.raw_type));
ck("main thirteen ordered callers",eq(P.explicitArguments(provider.raw_type),["k","W","b","c","d","hk","hcanon","hW","hbb","hcb","h0","h1","h2"]));
ck("main current genuine source-only PASS",mr.schema==="p196-independent-source-api-review-v1"&&mr.status==="SOURCE_API_PASS_NATIVE_PENDING"&&mr.checks_passed===137&&mr.checks_failed===0&&mr.contract_checks_passed===20&&mr.contract_checks_failed===0&&mr.native_acceptance===false&&mr.separate_width_five_closure_reviewed===false);
ck("genuine main source/audit exact",mr.source.commit===I.dependencies.provider_source.commit&&mr.audit.commit===I.dependencies.provider_audit.commit&&pe(mr.source,H(I.dependencies.provider_source.content))&&pe(mr.audit,H(I.dependencies.provider_audit.content)));
ck("genuine main raw/full type exact",mr.raw_public_types[full]===provider.raw_type&&mr.raw_expanded_types[full]===pa.raw_type&&mr.full_public_types[full]===provider.raw_type.trim());
ck("consumer explicit stronger-clock caller",second.raw_type.includes("(hk2 : 2 ≤ k)")&&second.raw_type.includes("(hW : 4 ≤ W)")&&second.raw_type.includes("(hbb : b ≤ 1) (hcb : c ≤ 1)")&&second.raw_type.trim().endsWith(": 6 ≤ W"));
ck("one direct full main application",(second.body.match(/FiveThirteenThreeAffineIncomingProfile\.actual196_five_thirteen_three_affine_incoming_profile/g)||[]).length===1&&second.body.includes("k W b c d (by omega) hcanon hW hbb hcb h0 h1 h2"));
ck("complete SAME provider extraction",second.body.includes("obtain ⟨hW5,r,L,hcanonR,_ha,hL,_hwidth,_hcols,hbranches⟩"));
ck("both incoming alternatives retained",second.body.includes("by_cases hfive : W = 5")&&second.body.includes("rcases hbranches with hngBranch | hgBranch"));
ck("NG width-five selector from SAME record",second.body.includes("rcases hngBranch with ⟨_hng,hLW,hprefix,_hlow,_hhigh,hfiveR,_hsixR⟩")&&second.body.includes("have hLfive : L = 5 := hLW.trans hfive")&&second.body.includes("obtain ⟨hb1,hc1⟩ := hfiveR hLfive"));
ck("three exact list projections",(second.body.match(/:= List.cons.inj /g)||[]).length===3&&second.body.includes("obtain ⟨hp0,htail⟩ := List.cons.inj hprefix")&&second.body.includes("obtain ⟨hp1,htail2⟩ := List.cons.inj htail")&&second.body.includes("obtain ⟨hp2,_hnil⟩ := List.cons.inj htail2"));
ck("obstruction at exact k-1 on provider r",c.includes("actual196_two_eighteen_eighteen_width_five_impossible(k-1)Lr(byomega)hcanonRhLfivehp0hp1nhp2n"));
ck("growth excluded through actual width",second.body.includes("rcases hgBranch with ⟨_hg,hLW,_hb0,_hc1,_hcases⟩\n      omega")&&co(provider.raw_type).includes("AdmissibleL(columnSumrL)∧5≤L∧")&&co(provider.raw_type).includes("carry(columnSumrL)L=1∧L+1=W"));
ck("consumer no replacement predecessor",!/\bactual_predecessor\b/.test(second.body)&&!second.body.includes("canonical_exists"));
ck("public provider native/object boundary retained",reuse.public_dependency.portable_object_ready===false&&reuse.public_dependency.dependency_is_not_reproved===true&&JSON.parse(D["PROVENANCE.json"].content).native_acceptance===false);
let inverse=S,ok=prior.complete_frames.length===2;
for(const t of prior.complete_frames.slice().reverse()){ok=ok&&inverse.split(t.after).length===2;inverse=inverse.replace(t.after,t.before);}
let forward=inverse;for(const t of prior.complete_frames){ok=ok&&forward.split(t.before).length===2;forward=forward.replace(t.before,t.after);}
ck("two unpublished normalization frames exact inverse",ok&&forward===S&&pe(prior.before_pin,H(inverse))&&pe(prior.after_pin,H(S))&&prior.exact_inverse===true&&prior.lean_executed===false);
ck("author99 static checks attributed only",ac.checks_passed===99&&ac.checks_failed===0&&ac.lean_executed===false&&ac.scalar_diagnostics_executed===0&&ac.accepted_proofs_executed===false);
ck("author zero scalar and native execution",ai.status.scalar_diagnostics_executed===0&&ai.status.accepted_proofs_executed===false&&ai.status.native_acceptance===false);
const pm=I.publication.pair_metadata,dm=I.publication.docs_metadata,fm=I.publication.final_metadata,pt=I.publication.pair_tree_reads,dt=I.publication.docs_tree_reads;
ck("actual pair parent and tree",pm.sha===pair&&pm.tree.sha==="02fa486c0ec4a6a28978b5196f2d746e0fbe8d84"&&eq(pm.parents.map(x=>x.sha),["322abb8ef142809e4b9f3aad90afd328ef301642"]));
ck("actual documentary sole pair parent",dm.sha===doc&&dm.tree.sha==="5802c1da410c98de43ba89a1c553e2f9f6c86f14"&&eq(dm.parents.map(x=>x.sha),[pair]));
ck("actual final sole documentary parent",fm.sha===fin&&fm.tree.sha==="07b1d463b0f834b9119f0b05624fccf2066626d6"&&eq(fm.parents.map(x=>x.sha),[doc]));
for(const[label,trees,root]of[["pair",pt,pm.tree.sha],["docs",dt,dm.tree.sha]]){
ck(label+" actual root tree",trees[""].sha===root&&!trees[""].truncated);
for(const path of Object.keys(trees).filter(x=>x!=="")){const i=path.lastIndexOf("/"),par=i<0?"":path.slice(0,i),base=path.slice(i+1),e=trees[par].tree.find(x=>x.path===base);ck(label+" actual tree chain "+path,e?.type==="tree"&&e.sha===trees[path].sha&&!trees[path].truncated);}
}
for(const f of[I.source,I.audit]){const e=pt[pre+"/sources"].tree.find(x=>x.path===f.path.split("/").at(-1));ck("source paired blob path "+f.path,e?.type==="blob"&&e.sha===H(f.content).git_blob&&e.size===H(f.content).bytes);}
ck("docs source subtree unchanged",dt[pre].tree.find(x=>x.path==="sources").sha===pt[pre+"/sources"].sha);
for(const f of[I.api,...Object.values(D),...Object.values(I.main_receipt_join)]){const par=f.path.slice(0,f.path.lastIndexOf("/")),e=dt[par].tree.find(x=>x.path===f.path.split("/").at(-1));ck("document actual path "+f.path,e?.type==="blob"&&e.sha===H(f.content).git_blob&&e.size===H(f.content).bytes);}
ck("actual pair exactly two additions",I.publication.pair_delta.files.length===2&&I.publication.pair_delta.files.every(x=>x.status==="added")&&eq(I.publication.pair_delta.files.map(x=>x.filename).sort(),[I.source.path,I.audit.path].sort()));
ck("actual docs exactly24 additions",I.publication.docs_delta.files.length===24&&I.publication.docs_delta.files.every(x=>x.status==="added")&&eq(I.publication.docs_delta.files.map(x=>x.filename).sort(),ar.actual_documentary_delta.added.slice().sort()));
ck("actual final receipt only",I.publication.final_delta.files.length===1&&I.publication.final_delta.files[0].status==="added"&&I.publication.final_delta.files[0].filename===pre+"/PUBLICATION_READBACK.json");
ck("author receipt exact source/audit roles",ar.paired_source_commit===pair&&ar.documentary_commit===doc&&pe(ar.source,H(S))&&pe(ar.audit,H(A)));
for(const f of files.filter(f=>f.path!==I.author_receipt.path)){const r=ar.readbacks.find(x=>x.path===f.path);ck("author receipt versus actual text "+f.path,!!r&&r.complete_read===true&&r.exact===true&&pe(r,H(f.content)));}
const q=JSON.parse(I.main_receipt_join["main_RECEIPT_PUBLICATION_QUALIFICATION.json"].content),r=I.main_receipt_join["main_PUBLICATION_READBACK.json"];
ck("main failed sole-parent receipt plan preserved",q.old_receipt_only_commit===null&&q.old_receipt_only_plan_fulfilled===false&&q.preserved_own_failure.isError===true&&ar.main_receipt_current_custody.original_receipt_only_plan_fulfilled===false);
ck("main actual documentary receipt join",pe(q.receipt_exact_pin,H(r.content))&&ar.main_receipt_current_custody.commit===doc&&q.proposed_substantive_join.parent===pair&&q.source_and_audit_unchanged===true);
ck("historical occupancy bodies not re-fetched",I.access_observations.historical_occupancy_chunk_bodies_read===0&&Object.keys(D).every(x=>!x.startsWith("occupancy/")));
ck("Contents404 recovered by bound exact blob",I.access_observations.initial_audit_contents_error.isError===true&&I.access_observations.audit_recovered_by_known_utf8_blob_and_actual_path_tree===true);
ck("twenty separate mathematical findings",I.findings.length===20&&I.findings.every(x=>x.status==="PASS")&&new Set(I.findings.map(x=>x.id)).size===20);
ck("reviewer helper-pointer contribution disclosed",I.participation.authored_current_source===false&&I.participation.prior_helper_locator_assistance===true&&I.participation.independent_discovery_claim===false&&I.participation.root_preliminary_outline_disclosed===true);
ck("no scalar/proof/native/original/binary/ref action",Object.values(I.operations).every(x=>x===0));
return{schema:"p196-r134-five-thirteen-width-five-independent-checks-v1",status:C.every(x=>x.pass)?"PASS":"BLOCKED",checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C,blockers:C.filter(x=>!x.pass).map(x=>x.name),mathematical_findings_count:20,scalar_diagnostics:0,accepted_proof_execution:0,native:0,original_requests:0};
}
