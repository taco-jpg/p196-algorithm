function reviewMeasured10813(I,H){
 const checks=[],c=(name,passed)=>checks.push({name,passed:!!passed}),R=I.records,M=I.metadata;
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}",eq=(a,b)=>stable(a)===stable(b),pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const s=R.current_source.content,old=R.executed_source.content,a=R.original_audit.content,short="actual196_ten_eight_thirteen_two_growing_predecessors",module="P196.Actual196NongrowthAdjacency.TenEightThirteenIncomingProfile",endpoint=module+"."+short;
 const raw=(t,n)=>{const marker="theorem "+n,p=t.indexOf(marker);if(p<0)throw Error(n);return t.slice(p+marker.length,t.indexOf(":=",p+marker.length));};
 const decls=t=>{const m=[...t.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)],end=t.indexOf("\n#print ");return Object.fromEntries(m.map((x,i)=>[x[1],t.slice(x.index,m[i+1]?.index??end+1)]));};
 const D=decls(s),B=decls(old),type=raw(s,short),oldReview=JSON.parse(R.previous_delta_review.content),math=JSON.parse(R.previous_math_review.content),scope=JSON.parse(R.executed_scope.content),target=scope.targets.find(x=>x.module===module),author=JSON.parse(R["author/AUTHOR_CHECKS.json"].content),input=JSON.parse(R["author/REPAIR_INPUT.json"].content);
 for(const[k,r]of Object.entries(R))c("complete pinned input "+k,eq(H(r.content),r.pin)&&/^[0-9a-f]{40}$/.test(r.origin.commit)&&!r.origin.path.includes(".."));
 c("actual pair",M.pair.sha==="4f1ee91de3bb22a46a749b4150014070105bb94b"&&M.pair.tree.sha==="b9cd4fd11b4eb085d3008ef5be39c3294aa5d6ca");
 c("linear author chain",eq(M.pair.parents.map(x=>x.sha),[M.failure.sha])&&eq(M.docs.parents.map(x=>x.sha),[M.pair.sha])&&eq(M.author_final.parents.map(x=>x.sha),[M.docs.sha]));
 c("actual final",M.author_final.sha==="9136605cad1102f1dae5d78812259c794e16fe6b");
 for(const[n,count]of [["pair",2],["docs",5],["final",1]])c("exact "+n+" additions",M[n+"_delta"].length===count&&M[n+"_delta"].every(x=>x.status==="added"&&x.path.startsWith("research/checkpoints/ten-eight-thirteen-measured-repair-52137135594/")));
 const leaves=new Map([...M.pair_delta,...M.docs_delta,...M.final_delta].map(x=>[x.path,x.after]));
 for(const k of ["current_source","current_audit_copy",...Object.keys(R).filter(x=>x.startsWith("author/"))]){const r=R[k],l=leaves.get(r.origin.path);c("actual author leaf "+k,l?.sha===r.pin.git_blob&&l?.size===r.pin.bytes&&l?.mode==="100644");}
 c("executed source pin",target.source_bytes===R.executed_source.pin.bytes&&target.source_sha256===R.executed_source.pin.sha256&&target.source_git_blob===R.executed_source.pin.git_blob&&R.executed_source.origin.commit===M.executed_core.sha);
 c("prior delta exact source",eq(pin(oldReview.source),R.executed_source.pin)&&target.source_origin_commit===oldReview.source.commit&&target.source_origin_path===oldReview.source.path);
 c("current20411 exact source",R.current_source.pin.bytes===20411&&R.current_source.pin.git_blob==="e8df1c39241dd78c446562fae866c72d4686d0f4"&&R.current_source.pin.sha256==="8d27ef729579daa49746cb7f52416082a557bb2ec419e16f3038f5450a054530");
 c("original audit authority",I.original_audit_authority.commit==="731cb0a0dd1300fc43bbc033bc4c8fc47aa51ada"&&I.original_audit_authority.path===target.audit_origin_path&&eq(pin(I.original_audit_authority),R.original_audit.pin)&&eq(pin(oldReview.audit),R.original_audit.pin));
 c("audit copy unchanged",R.current_audit_copy.content===a&&R.current_audit_copy.pin.bytes===2081);
 let fixed=old;for(const[i,f]of I.frames.entries()){c("unique forward "+i,fixed.split(f.before).length===2);fixed=fixed.replace(f.before,f.after);}c("only two forward frames",I.frames.length===2&&fixed===s);
 let inverse=s;for(const[i,f]of [...I.frames].reverse().entries()){c("unique inverse "+i,inverse.split(f.after).length===2);inverse=inverse.replace(f.after,f.before);}c("whole inverse",inverse===old);c("exact17-byte delta",H(s).bytes-H(old).bytes===17);
 c("same23 declarations",Object.keys(D).length===23&&eq(Object.keys(D),Object.keys(B)));
 const changed=Object.keys(D).filter(n=>D[n]!==B[n]);c("only two changed declarations",eq(changed,["second_incoming_profile",short]));
 for(const n of Object.keys(D).filter(x=>!changed.includes(x)))c("unchanged declaration "+n,D[n]===B[n]);
 const pb=d=>d.slice(d.indexOf(":= by")+5),proof=pb(D[short]);
 c("private proof body unchanged",pb(D.second_incoming_profile)===pb(B.second_incoming_profile));
 c("private binder proposition unchanged",D.second_incoming_profile.replace("(_hb : b ≤ 1)","(hb : b ≤ 1)")===B.second_incoming_profile);

 c("exact directed rewrite",proof.split("  rw [hb1] at hr2 rl3 rh2\n").length===2&&!/\bsubst b\b/.test(proof));
 c("same second edge supplies hb1 before rewrite",proof.indexOf("obtain ⟨hb1,hgQ")>=0&&proof.indexOf("obtain ⟨hb1,hgQ")<proof.indexOf("rw [hb1] at hr2 rl3 rh2")&&proof.includes("((hcolsQ 2 (by omega)).trans hr2)"));
 c("normalized third uses retained hr2",proof.includes("simpa only [Nat.reduceMul,Nat.reduceAdd] using hr2"));
 c("width6 retains rl3",proof.includes("simpa only [hi] using rl3")&&proof.includes("exact rh3.symm.trans hsame"));
 c("both final vectors retain named facts",proof.includes("simp only [rl0,rl1,rl2,rl3]")&&proof.includes("simp only [hgR,rh1,rh2,rh3]"));
 c("second selector still proves b1",D.second_incoming_profile.includes("have hb1 : b = 1 := by")&&D.second_incoming_profile.includes("exact ⟨hb1,hg,carry p (L-2)"));
 c("first edge retains both bits",D.first_growing_profile.includes("p 2 = 4+9*b")&&D.first_growing_profile.includes("carry p 3 = b")&&D.first_growing_profile.includes("carry p (L-2) = b"));
 const ai=a.indexOf("example")+7,auditType=a.slice(ai,a.indexOf(":=",ai));
 c("public raw type unchanged",type===raw(old,short));c("whole raw audit identical",type===auditType);
 c("prior full genuine types unchanged",type===oldReview.raw_public_types[endpoint]&&type===math.raw_public_types[endpoint]);
 c("raw1617 exact pin",H(type).bytes===1617&&H(type).sha256==="1b2af3bc18e6fdd3cb39678bd56b26186450014173813f81efe7196a2244714a");
 c("full7 caller vector",a.includes(endpoint+" k W d hcanon h0 h1 h2")&&eq(oldReview.argument_order[endpoint],["k","W","d","hcanon","h0","h1","h2"]));
 c("SAME actual predecessor clocks",type.includes("Canonical (orbit 196 (k-1)) r L")&&type.includes("Canonical (orbit 196 (k-2)) q M")&&proof.includes("rw [htime] at hq"));
 c("both full growing joins",type.includes("carry (columnSum r L) L = 1 ∧ L+1 = W")&&type.includes("carry (columnSum q M) M = 1 ∧ M+1 = L")&&type.includes("i < W → nextColumns (columnSum r L) L i = columnSum d W i")&&type.includes("i < L → nextColumns (columnSum q M) M i = columnSum r L i"));
 c("all overlap corners unchanged",type.includes("(L = 6 → h = 1)")&&type.includes("(M = 5 → v = 0 ∧ w = 1) ∧ (M = 6 → w = v)"));
 c("no new public clock or width premise",!/\((?:hk|hW)\s*:/.test(type));
 const imports=t=>t.split("\n").filter(x=>x.startsWith("import ")),options=t=>t.split("\n").filter(x=>x.startsWith("set_option "));
 c("literal imports",eq(imports(s),imports(old))&&eq(imports(s).map(x=>x.slice(7)),target.imports));
 c("literal options",eq(options(s),options(old))&&!/linter.*false/.test(s));
 c("exact source and audit axiom prints",s.split("#print axioms "+endpoint).length===2&&a.split("#print axioms "+endpoint).length===2);
 c("no prohibited proof command",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b|#eval/.test(s));
 const sourceKey={five_small_incoming_cover:"supplier_five_small",two_ten_twelve_incoming_cover:"supplier_two_ten",previous_columns:"supplier_previous_columns",actual196_outer_one_tail:"supplier_global"};
 for(const b of math.direct_public_provider_bindings){const n=b.endpoint.split(".").at(-1);c("literal public supplier "+n,raw(R[sourceKey[n]].content,n)===b.raw_public_type);}
 c("FiveSmall call guard",D.five_four_six_predecessor.includes("ha (by omega) h0 (Or.inr (Or.inr (Or.inl h1)))"));
 c("TwoTen call guard",D.two_twelve_two_predecessor.includes("ha (by omega) h0 (Or.inr h1)"));
 c("previous_columns positive clock",D.previous_wide.includes("previous_columns k W d hk hc")&&D.previous_wide.includes("(hk : 0 < k)"));
 c("Global no positive terminal clock",math.direct_public_provider_bindings.find(x=>x.endpoint.endsWith("actual196_outer_one_tail")).explicit_arguments.length===5&&D.actual_five_four_six_impossible.includes("(k-2) q W hq hq0"));
 c("current clock and width proof retained",proof.includes("numeric196_width_bounds k")&&proof.includes("have hW5 : 5 ≤ W")&&proof.includes("have hk3 : 3 ≤ k")&&proof.includes("previous_wide (k-1) L r"));
 c("author source data exact",input.before===old&&input.after===s&&input.audit===a&&input.rawType===type);
 c("author input has no log body",eq(Object.keys(input).sort(),["after","audit","before","frames","rawType","short"]));
 c("author10 separate",author.checks.length===10&&author.checks.every(x=>x.pass)&&author.native_executed===false&&author.accepted_theorem_credit===false);

 const access=JSON.parse(R["failure/ORIGINAL_ACCESS.json"].content),partition=JSON.parse(R["failure/PARTITION.json"].content),invocation=JSON.parse(R["failure/PARSER_INVOCATION.json"].content);
 c("exact failure identity",access.identity.run_id===52137135594&&access.identity.job_id===161217276519&&access.identity.run_attempt===1&&access.identity.head==="2cacf814ba5c5fdae4a1326eb3d4b724cafd99f5");
 c("failed10813 accepted174 partition",eq(partition.failed,[module])&&eq(partition.accepted,["P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile"])&&partition.unattempted.length===4);
 c("Root original/parser custody closed",access.owner==="Root95"&&access.terminal.state==="CLOSED_SPENT"&&access.terminal.requests===1&&access.parser.state==="CLOSED_SPENT"&&access.parser.invocations===1&&access.archives.requests===0);
 c("saved parser exact executed core",invocation.source_core_binding===M.executed_core.sha&&invocation.already_consumed===true&&invocation.invocations===1);
 c("historical authorship disclosed",I.boundary.source_author_historical==="R134"&&I.boundary.source_author_current==="Root95"&&I.boundary.inherited_math_reviewer==="Incoming /root/incoming_repair_gate");
 c("no current native/proof/original activity",I.boundary.native_acceptance===false&&I.boundary.original_log_body_reads===0&&I.boundary.original_endpoint_requests===0&&I.boundary.opaque_payload_reads===0&&I.boundary.ref_changes===0&&I.boundary.accepted_proof_replays===0&&I.boundary.scalar_census_runs===0&&I.boundary.lean_invocations===0);
 return {schema:"p196-r134-measured10813-independent-checks-v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks,endpoint,raw_type:type,trimmed_type:type.trim(),changed_declarations:changed,unchanged_whole_declarations:23-changed.length,qualification:"Current complete source/API and exact measured repair inspected. Accepted supplier proofs and prior genuine counts are inherited rather than replayed. No Lean, original terminal, scalar census or opaque payload operation."};
}

