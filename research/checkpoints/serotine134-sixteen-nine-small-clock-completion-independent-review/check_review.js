function reviewSixteenClock(I,F,M,H){
 const checks=[],c=(name,ok)=>checks.push({name,passed:!!ok});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}",eq=(a,b)=>stable(a)===stable(b);
 const pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const source=F["sources/SixteenNineSmallClockCompleteProfile.lean.txt"],audit=F["sources/ImportedAudit.lean.txt"],module="P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile";
 const names=["actual196_outer_sixteen_width_five_clock","actual196_sixteen_nine_small_clock_complete_profile"],full=names.map(n=>module+"."+n);
 const raw=(s,n)=>{const m="theorem "+n,i=s.indexOf(m);if(i<0)throw Error(n);return s.slice(i+m.length,s.indexOf(":=",i+m.length));};
 const examples=[...audit.matchAll(/^example\b/gm)].map(m=>audit.slice(m.index+7,audit.indexOf(":=",m.index+7)));
 const sourceTypes=Object.fromEntries(full.map((n,i)=>[n,raw(source,names[i])]));
 const api=JSON.parse(F["API_BINDINGS.json"]),dep=JSON.parse(F["DEPENDENCY_BINDINGS.json"]),type=JSON.parse(F["TYPE_EXTENSION.json"]);
 c("actual source publication",M.source.sha==="cd5e947bf4592a4da8ba70b796ef8ac37818e740"&&eq(M.source.parents.map(x=>x.sha),["d70a2cfc200b2e2709a822e57867cd8d09540c0b"]));
 c("actual author publication chain",eq(M.docs.parents.map(x=>x.sha),[M.source.sha])&&eq(M.final.parents.map(x=>x.sha),[M.docs.sha])&&M.final.sha==="034ed37a18a250aebf87432e9696d43f56ac4724");
 c("exact source pair additions",M.pair_delta.length===2&&M.pair_delta.every(x=>x.status==="added"));
 c("exact38 documentary additions",M.docs_delta.length===38&&M.docs_delta.every(x=>x.status==="added"));
 c("exact final receipt addition",M.final_delta.length===1&&M.final_delta[0].status==="added"&&M.final_delta[0].path.endsWith("/PUBLICATION_READBACK.json"));
 const leaves=new Map([...M.pair_delta,...M.docs_delta,...M.final_delta].map(x=>[x.path,x.after]));
 for(const[n,t]of Object.entries(F)){const p=H(t),l=leaves.get(M.prefix+"/"+n);c("complete current author file "+n,l?.sha===p.git_blob&&l?.size===p.bytes&&l?.mode==="100644");}
 c("complete41 author files",Object.keys(F).length===41);
 for(const[k,r]of Object.entries(I.files)){
   c("complete serialized input "+k,eq(H(r.content),pin(r.pin)));
   const parts=r.origin.path.split("/"),chain=r.origin.parents;let ok=chain.length===parts.length;
   for(let j=0;j<chain.length;j++){const q=chain[j];ok=ok&&q.entry.path===parts[j]&&q.entry.mode===(j===chain.length-1?"100644":"040000")&&q.entry.type===(j===chain.length-1?"blob":"tree")&&(j===0||chain[j-1].entry.sha===q.tree);}
   c("complete immutable path binding "+k,ok&&chain.at(-1).entry.sha===r.pin.git_blob&&chain.at(-1).entry.size===r.pin.bytes&&r.origin.entry.sha===r.pin.git_blob);
 }
 for(const r of M.external_reads)c("direct immutable source or metadata read "+r.key,eq(pin(r),I.files[r.key].pin)&&r.commit===I.files[r.key].origin.commit&&r.path===I.files[r.key].origin.path);
 c("actual source and audit authority",source===I.files.candidate_source.content&&audit===I.files.candidate_audit.content&&api.source_commit===M.source.sha&&api.audit_origin_commit===M.source.sha);
 c("source immutable pin",eq(H(source),{bytes:8865,git_blob:"d337b7c65c2f78d7afd85dc13164125aa3a8cf9e",sha256:"1a9e679e36d09dd818328fa2aab6506de84d3701fcf859397bf422f8fcfeb357"}));
 c("audit immutable pin",eq(H(audit),{bytes:4309,git_blob:"f66d29cbcc5067457d95778b120b15d771844608",sha256:"9054560611447a7005adc27444ebdd05c1bc4a35e6d4b9faaf365c1819934947"}));
 c("only accepted direct imports",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile"]));
 c("audit exact one import",eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
 c("exact module namespace",source.includes("namespace "+module+"\n")&&source.endsWith("end "+module+"\n"));
 c("two public declarations and two full examples",[...source.matchAll(/^theorem /gm)].length===2&&examples.length===2);
 for(const[n,t]of [["source",source],["audit",audit]]){
   c(n+" strict source options",t.includes("set_option autoImplicit false\n")&&t.includes("set_option Elab.async false\n")&&!/set_option\s+(?:autoImplicit|Elab.async)\s+true/.test(t));
   c(n+" no admission new axiom or evaluation",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\b|^#eval\b/m.test(t));
   c(n+" exact two fully qualified prints",eq([...t.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),full));
 }
 c("unused-variable lint remains enabled",source.includes("set_option linter.unusedVariables true\n")&&!source.includes("set_option linter.unusedVariables false"));
 for(let i=0;i<2;i++){
   const a=api.endpoints[i],r=sourceTypes[full[i]],callers=I.contract.endpoints[i].callers;
   c("literal public and audit type "+names[i],r===examples[i]&&r===I.contract.endpoints[i].raw_type&&a.raw_public_type===r&&a.raw_expanded_audit_type===r);
   c("raw full UTF8 type pin "+names[i],eq(H(r),a.raw_type_pin)&&H(r).bytes===[135,3406][i]&&H(r.trim()).bytes===[129,3400][i]);
   c("exact explicit callers "+names[i],eq(a.callers,callers)&&callers.length===[6,10][i]&&audit.includes("exact "+full[i]+" "+callers.join(" ")+"\n"));
 }
 c("guard has no clock or other prefix premise",sourceTypes[full[0]]==="\n    (k W : Nat) (d : Nat → Nat)\n    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)\n    (h0 : columnSum d W 0 = 16) : 5 ≤ k ");
 const supplierModule="P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile",supplier=supplierModule+".actual196_sixteen_nine_small_five_predecessor_profile";
 const old=raw(I.files.accepted_sixteen_source.content,supplier.split(".").pop()),cur=sourceTypes[full[1]],oldAudit=I.files.accepted_sixteen_audit.content;
 const oldEx=[...oldAudit.matchAll(/^example\b/gm)].map(m=>oldAudit.slice(m.index+7,oldAudit.indexOf(":=",m.index+7)));
 const nativeApi=JSON.parse(I.files.accepted_native_api.content).targets.find(t=>t.module===supplierModule);
 c("accepted supplier exact source authority",nativeApi.source_origin.commit==="b2a263211b7d0a933f9f6413f717ea5d516fd5b1"&&eq(pin(nativeApi.source_origin),I.files.accepted_sixteen_source.pin));
 c("accepted supplier audit authority",nativeApi.audit_origin.commit===nativeApi.source_origin.commit&&eq(pin(nativeApi.audit_origin),I.files.accepted_sixteen_audit.pin));
 c("accepted supplier full source audit and native type agree",old===oldEx[0]&&old===nativeApi.raw_public_types[supplier]&&old===nativeApi.raw_expanded_types[supplier]&&old===I.type_extension.baseline_raw_type);
 c("accepted supplier exact guards retained in application",old.includes("(hk : 5 ≤ k)")&&old.includes("(hW : 4 ≤ W)")&&old.includes("(hu : u ≤ 7)")&&I.assembly.full_proof.includes("k W u d hk5 hcanon (by omega) hu h0 h1 h2"));
 let f=old;for(const fr of type.frames){c("unique literal type forward "+fr.before.slice(0,30),f.split(fr.before).length===2);f=f.replace(fr.before,fr.after);}
 c("whole new type derived by exactly two frames",type.frames.length===2&&f===cur);
 let back=cur;for(const fr of [...type.frames].reverse()){c("unique literal type inverse "+fr.after.slice(0,30),back.split(fr.after).length===2);back=back.replace(fr.after,fr.before);}
 c("whole accepted type recovered",back===old);
 const oldConclusion=old.slice(old.indexOf("    7 ≤ W")),newConclusion=cur.slice(cur.indexOf("    10 ≤ k"));
 c("entire five-row conclusion remains literal",newConclusion==="    10 ≤ k ∧ "+oldConclusion.slice(4));
 c("all five exact earlier clocks retained",eq([...newConclusion.matchAll(/Canonical \(orbit 196 \(k-(\d)\)\)/g)].map(m=>m[1]),["1","2","3","4","5"]));
 c("all five canonical witnesses plus carry witness retained",newConclusion.includes("∃ r s t v z : Nat → Nat, ∃ h : Nat, h ≤ 1"));
 const rowNames=["r","s","t","v","z"],starts=rowNames.map((n,i)=>oldConclusion.indexOf("Canonical (orbit 196 (k-"+(i+1)+")) "+n+" "));
 for(let i=0;i<5;i++){
   const row=oldConclusion.slice(starts[i],i<4?starts[i+1]:oldConclusion.length);
   c("complete retained row record "+rowNames[i],(row.match(/∧/g)||[]).length===(i<4?8:7)&&row.includes("Admissible")&&row.includes("nextWidth")&&row.includes("nextColumns")&&row.includes("[carry"));
 }
 const proof=I.assembly.full_proof;
 c("accepted theorem invoked exactly once",proof.split("SixteenNineSmallFivePredecessorProfile.actual196_sixteen_nine_small_five_predecessor_profile").length===2);
 c("new clock guard invoked on same input",proof.includes("actual196_outer_sixteen_width_five_clock k W d hcanon hW h0"));
 c("literal whole profile returned",proof.trimEnd().endsWith("exact ⟨hk10,hprofile⟩"));
 const selected=proof.slice(proof.indexOf("rcases hrows"),proof.indexOf("hcanZ,_⟩"));
 c("last canonical selected after32 fields",(selected.match(/\b_\b/g)||[]).length===32&&proof.includes("hcanZ,_⟩"));
 c("last clock and width use exact SAME z",proof.includes("canonical_clock_width_upper (k-5) (W-1) z hcanZ")&&proof.includes("have hk10 : 10 ≤ k := by")&&proof.includes("obtain ⟨hW7,_r,_s,_t,_v,z,_h,_hh,hrows⟩ := hprofile"));
 const foundation=I.files.foundation.content;
 const expectedInterfaces={
 first_steps:"theorem first_steps :\n    orbit 196 1 = 887 ∧ orbit 196 2 = 1675 ∧ orbit 196 3 = 7436 := by",
 numeric196_width_bounds:"theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7 := by",
 decimalLength_of_canonical:"theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L := by",
 value_injective:"theorem value_injective (a b : Nat → Nat) (L : Nat)\n    (ha : ∀ i, i < L → a i ≤ 9) (hb : ∀ i, i < L → b i ≤ 9)\n    (heq : value a L = value b L) : ∀ i, i < L → a i = b i := by",
 Canonical:"def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n",
 step:"def step (n : Nat) : Nat := n + reverse10 n",
 orbit:"def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)"
 };
 for(const[k,t]of Object.entries(expectedInterfaces))c("exact Foundation interface "+k,foundation.includes(t));
 c("canonical clock width derived by actual width uniqueness",I.assembly.new_helpers.includes("obtain ⟨e,L,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds k")&&I.assembly.new_helpers.includes("have hwidth : W = L :=")&&I.assembly.new_helpers.includes("(hcanon : Canonical (orbit 196 k) d W) :\n    2*W ≤ k+7"));
 const guard=I.assembly.guard_proof;
 c("only missing clocks three and four",guard.includes("have hk3 : 3 ≤ k := by omega")&&guard.includes("have hcases : k = 3 ∨ k = 4 := by omega")&&guard.includes("by_cases hk5 : 5 ≤ k")&&!guard.includes("native_decide"));
 c("clock three from accepted tuple",guard.includes("orbit 196 3 = 7436 := Lychrel196.first_steps.2.2")&&guard.includes("Canonical 7436 d W")&&guard.includes("have hwidth : W = 4"));
 c("clock four one closed successor goal",guard.includes("have h4 : orbit 196 4 = 13783 := by\n        change step (orbit 196 3) = 13783\n        rw [h3]\n        decide"));
 c("clock four canonical SAME outer transport",guard.includes("13783 d (decimal_digit 13783) W 5 hc canonical_13783")&&guard.includes("columnSum (decimal_digit 13783) 5 0 = 4 := by decide")&&guard.includes("rw [he] at houter"));
 c("closed canonical witnesses have bounded-digit proof",I.assembly.new_helpers.includes("Canonical 7436 (decimal_digit 7436) 4")&&I.assembly.new_helpers.includes("Canonical 13783 (decimal_digit 13783) 5")&&I.assembly.new_helpers.split("intro i _hi").length===3);
 c("constructive contradiction and no linter suppression",!/\bby_contra\b/.test(source)&&!source.includes("linter.unusedVariables false"));
 for(const helper of dep.literal_helper_reuse.helpers){
   c("literal reused helper "+helper.name,I.files.finite_template_source.content.includes(helper.complete_declaration)&&source.includes(helper.complete_declaration)&&eq(H(helper.complete_declaration),helper.pin));
 }
 const previous=JSON.parse(I.files.finite_template_genuine.content);
 c("prior finite review remains exact and native pending",(previous.source.git_blob_sha1||previous.source.git_blob)===I.files.finite_template_source.pin.git_blob&&previous.native_acceptance===false);
 c("pending finite template is not imported",!source.includes("import P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations"));
 const native=JSON.parse(I.files.accepted_native_receipt.content),accepted=native.accepted.find(x=>x.module===supplierModule),carrier=JSON.parse(I.files.accepted_carrier_record.content);
 c("saved native identity exact",native.identity.run_id===51988287411&&native.identity.job_id===160740357438&&native.identity.run_attempt===1&&native.identity.head==="69d3144b6272c143248d405166be63b25fd41235");
 c("saved accepted native result",native.transcript_valid===true&&native.checks_failed===0&&native.checks_passed===633&&native.full_cohort_native_acceptance===true);
 c("accepted source bytes bind repaired supplier",accepted.source_bytes===26620&&accepted.source_sha256===I.files.accepted_sixteen_source.pin.sha256&&accepted.status==="STANDALONE_ACCEPTED_MODULE");
 c("accepted three PASS stages and one endpoint",eq(accepted.stage_receipts.map(x=>[x.name,x.status]),[["01-compile","PASS"],["01-replay","PASS"],["01-audit","PASS"]])&&eq(accepted.endpoints,[supplier])&&accepted.explicit_imported_types===1);
 c("accepted saved carrier record matches complete native row",eq(accepted,carrier)&&accepted.trace===null&&accepted.canonical_replay_key===null);
 c("object identity metadata retained without body",accepted.object.bytes===4081912&&accepted.object.sha256==="4d6b5868704686a91f2a512eac029cfe1610e4bb6fc0a6bac543c97ccf147b99"&&I.object_custody.body_read===false&&I.object_custody.original_archive_requests===0);
 const found=JSON.parse(I.files.foundation_acceptance.content).providers.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
 c("Foundation accepted identity remains full literal source",eq(pin(found.source),I.files.foundation.pin)&&found.acceptance_kind==="EXISTING_ACCEPTED_KERNEL_KEY"&&found.accepted_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
 c("input and output clock guards separate",!sourceTypes[full[1]].split(" :\n")[0].includes("(hk")&&sourceTypes[full[1]].includes("(hW : 5 ≤ W)")&&sourceTypes[full[1]].includes("(hu : u ≤ 7)")&&sourceTypes[full[1]].includes("10 ≤ k ∧ 7 ≤ W"));
 c("no claimed closure or actual occurrence",I.contract.closure_claim===false&&I.contract.occurrence_claim===false&&JSON.parse(F["SOURCE_STATUS.json"]).closed_property_claim===false);
 c("author source-only custody remains zero",I.metadata.compiler_calls===0&&I.metadata.old_proof_replays===0&&I.metadata.old_scalar_censuses===0&&I.metadata.original_payload_requests===0&&I.metadata.ref_mutations===0&&I.metadata.native_pending===true);
 return {schema:"p196-r134-sixteen-small-clock-independent-checks-v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks,full_raw_types:sourceTypes,full_trimmed_types:Object.fromEntries(Object.entries(sourceTypes).map(([k,v])=>[k,v.trim()])),qualification:"Static source, exact accepted-interface transport and ordinary immutable custody checks. The two early-clock proof terms were inspected, not evaluated. No numerical census, Lean/compiler/kernel, original log or opaque payload action."};
}
