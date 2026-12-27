function verifyIndependentMiddleSixSource(I,H){
  const C=[], add=(id,ok,detail=null)=>C.push({id,pass:!!ok,detail});
  const F=I.files,J=p=>JSON.parse(F[p]),eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
  const forward=I.kind==="forward";
  const E=forward?{commit:"13c49ed3998208ed021f123d675fb52213ec568b",tree:"981a433376daa6f91352aa22f5855d43f9df2535",parent:"d7aa212336adb316166491f961b8942a19f7141d",packet:"e9ae7d56e9bc87e90df72444bd543ea139b2aa03",root:"research/checkpoints/f86-fourteen-three-nine-seven-middle-six-forward-source-20261225",leaves:498,nodes:66,project:103,accepted:60,author:424,copies:33}:{commit:"b98f3c17d79357a487a2661711dcb69287c65bc5",tree:"285239180024b82ab0f180d839158266ac6094a5",parent:"55cb9d69e1ca7a27f61920c8339e99412f512b20",packet:"7eb98ca4ea19142639071f2c443cd06c33b8fe3b",root:"research/checkpoints/f86-fourteen-three-nine-seven-middle-six-continuation-source-20261225",leaves:457,nodes:65,project:102,accepted:59,author:901,copies:7};
  const SCOPE=J("SOURCE_SCOPE.json"),K=J(forward?"PUBLIC_TYPES.json":"EXACT_ENDPOINT_CONTRACT.json"),S=F[SCOPE.source.file],A=F[SCOPE.audit.file],CO=J("SOURCE_COMPOSITION.json");
  const raw=I.raw,T=I.tree,rows=T.tree.filter(x=>x.type==="blob"),M=new Map(rows.map(r=>[r.path,r]));
  add("actual-raw-commit",raw.sha===E.commit&&raw.tree.sha===E.tree&&raw.parents.length===1&&raw.parents[0].sha===E.parent);
  add("actual-complete-packet",T.sha===E.packet&&T.truncated===false&&rows.length===E.leaves&&M.size===E.leaves);
  add("packet-tree-reconstruction",H.buildGitTree(rows.map(r=>({path:r.path,bytes:r.size,mode:r.mode,git_blob_sha1:r.sha})),H).sha===E.packet);
  let expected=E.tree;
  for(let i=0;i<3;i++){const s=I.spines[i],name=["research","checkpoints",E.root.split("/").pop()][i],r=s.tree.find(z=>z.path===name);add("raw-path-spine/"+i,s.sha===expected&&!!r&&r.type==="tree");expected=r&&r.sha;}
  add("raw-path-spine-packet",expected===E.packet);
  for(const [path,text] of Object.entries(F)){const r=M.get(path),p=fp(text);add("whole-current-text/"+path,!!r&&r.mode===p.mode&&r.size===p.bytes&&r.sha===p.git_blob_sha1);}
  const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json"),inputRows=forward?recipe.inputs:recipe.rows;
  add("ordered-current-recipe-size",inputRows.length===(forward?35:50));
  for(const r of inputRows){const path=r.file||r.path,p=typeof F[path]==="string"?fp(F[path]):null;add("recipe-pin/"+path,!!p&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===undefined||r[k]===p[k]));}
  const observed=J("AUTHOR_DATA_CHECKS.json");
  add("current-author-report-exact",I.author_reproduced_text===F["AUTHOR_DATA_CHECKS.json"]);
  add("current-author-report-pass",observed.check_count===E.author&&observed.failed===0);
  add("source-whole-pin",eq(fp(S),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,K.source[k]]))));
  add("audit-whole-pin",eq(fp(A),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,K.audit[k]]))));
  const short=K.endpoint.split(".").pop(),start=S.indexOf("theorem "+short),se=S.indexOf(" := by",start),astart=A.indexOf("\nexample")+8,ae=A.indexOf(" := by",astart);
  add("full-source-type",start>=0&&S.slice(start+("theorem "+short).length,se)===K.complete_source_type);
  add("full-literal-audit-type",astart>=8&&A.slice(astart,ae)===K.complete_literal_audit_type);
  const telescope=K.complete_source_type.slice(0,K.complete_source_type.indexOf(" :\n"));
  const groups=[];let d=0,b=-1;
  for(let i=0;i<telescope.length;i++){if(telescope[i]==="("){if(d===0)b=i;d++;}else if(telescope[i]===")"){d--;if(d===0)groups.push(telescope.slice(b,i+1));}}
  add("original-17-binders",d===0&&groups.length===17);
  add("original-three-data-fourteen-premises",groups.filter(t=>/^\((?:t|d|L) :/.test(t)).length===3&&groups.filter(t=>!/^\((?:t|d|L) :/.test(t)).length===14);
  const boundary="columnSum d L 9 = 17 →",stop=K.complete_source_type.indexOf(boundary)+boundary.length,initial=K.complete_source_type.slice(telescope.length,stop);
  add("five-original-conclusion-implications",(initial.match(/→/g)||[]).length===5);
  add("public-counts-and-no-new-premises",K.original_binders===17&&K.original_premises===14&&K.original_conclusion_implications===5&&K.additional_public_premises===0&&K.new_public_premises.length===0);
  add("literal-telescope-same",K.complete_literal_audit_type.startsWith(telescope));
  add("literal-full-application",A.includes("exact "+K.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  add("one-exact-audit-import",A.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import "+K.module);
  add("audit-axiom-command",A.includes("#print axioms "+K.endpoint));
  add("no-proof-placeholder-or-effectful-command",!/\b(?:sorry|admit|axiom|unsafe|native_decide|decide_cbv|run_cmd)\b|#eval/.test(S.replace(/#print axioms[^\n]*/g,"")));
  add("exact-options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
  const graph=J("EXACT_SOURCE_CLOSURE.json"),G=new Map(graph.graph),seen=new Set(),visiting=new Set();let cycle=false,missing=[];
  function visit(n){if(n==="Std")return;if(visiting.has(n)){cycle=true;return;}if(seen.has(n))return;if(!G.has(n)){missing.push(n);return;}visiting.add(n);for(const v of G.get(n))visit(v);visiting.delete(n);seen.add(n);}visit(K.module);
  add("complete-acyclic-source-closure",G.size===E.nodes&&seen.size===E.nodes&&!cycle&&missing.length===0);
  add("exact-project-standard-edges",graph.graph.reduce((n,r)=>n+r[1].filter(x=>x!=="Std").length,0)===E.project&&graph.graph.reduce((n,r)=>n+r[1].filter(x=>x==="Std").length,0)===5);
  add("frozen-pending-boundary",graph.accepted_inputs===E.accepted&&graph.pending.length===5&&graph.pending.every(p=>p.native_acceptance===null&&p.object===null)&&!graph.accepted_modules.includes(K.module));
  add("source-only-state",SCOPE.compiled===false&&SCOPE.native_acceptance===null&&SCOPE.object===null&&SCOPE.independent_source_review===null);
  const cps=J("EXACT_PRIVATE_COPIES.json").copies;
  add("exact-private-copy-count",cps.length===E.copies);
  function take(text,at,n){let i=at,bytes=0;while(i<text.length&&bytes<n){const cp=text.codePointAt(i);bytes+=cp<=127?1:cp<=2047?2:cp<=65535?3:4;i+=cp>65535?2:1;}return bytes===n?text.slice(at,i):null;}
  for(const c of cps){const pin=forward?c.fingerprint:c,provider=forward?F[c.provider.file]:F["parent/candidate/"+c.source_file],at=provider.indexOf("private theorem "+c.name),body=forward?take(provider,at,pin.bytes):c.body;
    add("whole-private-copy/"+c.name,at>=0&&typeof body==="string"&&provider.includes(body)&&S.split(body).length===2&&["bytes","sha256","git_blob_sha1"].every(k=>fp(body)[k]===pin[k]));}
  const L=J("NEW_LEMMA_BINDINGS.json"),lemmas=forward?L.new_private_lemmas:L.lemmas;
  add("seven-new-private-proofs",lemmas.length===7);
  for(const l of lemmas){const at=S.indexOf("private theorem "+l.name),body=forward?take(S,at,l.bytes):S.slice(l.current.char_start,l.current.char_end);
    add("reviewed-new-proof/"+l.name,at>=0&&typeof body==="string"&&body.startsWith("private theorem "+l.name)&&["bytes","sha256","git_blob_sha1"].every(k=>fp(body)[k]===l[k]));}
  if(!forward){
    const prior=J("parent/candidate/EXACT_ENDPOINT_CONTRACT.json"),pr=J("parent/INDEPENDENT_SOURCE_REVIEW.json");
    add("genuine-parent-source-authority",pr.status==="PASS_UNCOMPILED"&&pr.candidate.commit==="db6e4467fc313230eab2f78f0a9ac14e44dce26e"&&pr.source.sha256===prior.source.sha256&&pr.audit.sha256===prior.audit.sha256);
    add("unchanged-public-telescope",K.public_telescope===prior.public_telescope&&CO.public_telescope===prior.public_telescope);
    add("whole-parent-source-inverse",K.complete_source_type===CO.type_prefix+"(\n    "+CO.whole_parent_conclusion+") ∧\n    "+CO.new_appendix&&prior.complete_source_type===CO.type_prefix+CO.whole_parent_conclusion);
    add("whole-parent-literal-inverse",K.complete_literal_audit_type===CO.type_prefix+"(\n    "+CO.whole_parent_literal_conclusion+") ∧\n    "+CO.new_literal_appendix&&prior.complete_literal_audit_type===CO.type_prefix+CO.whole_parent_literal_conclusion);
    add("exact-parent-call-and-public-proof",S.split(CO.parent_application.replace("P196.Actual196NongrowthAdjacency.","")).length===2&&S.slice(se+7,S.indexOf("\n\n#print axioms",se))===CO.public_proof);
    add("public-proof-no-omega",!/\bomega\b/.test(CO.public_proof));
    add("four-row22-definition",eq(K.rows,[[7,15,10,1,1,0,0],[8,16,12,6,0,0,1],[8,17,14,10,1,0,1],[9,18,17,15,0,1,0]]));
    for(const [name,term]of Object.entries(CO.projections))add("exact-public-projection/"+name,CO.public_proof.includes(term));
    add("correct-physical-widths",CO.same_history.future_width==="L + 1"&&CO.same_history.incoming_UTR_reflected_cut==="L - 22"&&CO.same_history.next_BC_reflected_cut==="(L + 1) - 23");
    for(const a of J("CURRENT_API_BINDINGS.json").headers)add("complete-primary-API/"+a.name,F[a.provider_file].includes(a.header)&&eq(fp(a.header),a.header_identity)&&eq(fp(F[a.provider_file]),a.provider_identity));
    const man=J("SOURCE_MANIFEST.json"),full=[...man.rows,{path:"SOURCE_MANIFEST.json",...fp(F["SOURCE_MANIFEST.json"])}];
    add("complete-current-manifest",man.rows.length===456&&full.length===E.leaves&&new Set(full.map(r=>r.path)).size===E.leaves);
    for(const r of full){const z=M.get(r.path);add("actual-leaf/"+r.path,!!z&&z.sha===r.git_blob_sha1&&z.size===r.bytes&&z.mode===r.mode);}
    const graft=J("PARENT_GRAFT_BINDINGS.json");
    add("genuine-parent-graft-tree",graft.rows.length===410&&H.buildGitTree(graft.rows.map(r=>({...r,path:r.path.slice(7)})),H).sha===graft.graft.tree&&T.tree.some(r=>r.path==="parent"&&r.sha===graft.graft.tree));
    add("historical-Case-current-source-selection",graph.pending[0].source_commit==="a223cfcb0f566c413e8e4d089dd08f42aa564d7f"&&J("current_case/INDEPENDENT_SOURCE_REVIEW.json").source.sha256===fp(F["current_case/Source.lean.txt"]).sha256);
    add("source-literal-definition-expansion",CO.new_literal_appendix===K.new_literal_appendix&&A.includes(CO.expanded_current_rows));
  }else{
    const priorS=F["reference/MiddleSixSource.lean.txt"],priorA=F["reference/MiddleSixAudit.lean.txt"];
    add("same-complete-parent-source-and-audit",priorS.includes(K.parent_complete_source_type)&&priorA.includes(K.parent_complete_literal_audit_type));
    const cut="columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →";
    for(const [name,prior,current,appendix]of[["source",K.parent_complete_source_type,K.complete_source_type,K.new_appendix],["literal",K.parent_complete_literal_audit_type,K.complete_literal_audit_type,K.new_appendix.replace(/\bThirteenSixForwardRows\b/g,K.module+".ThirteenSixForwardRows")]]){const i=prior.indexOf(cut)+cut.length;add("whole-parent-inverse/"+name,i>=cut.length&&current===prior.slice(0,i)+"\n    ("+prior.slice(i)+"\n    ) ∧"+appendix);}
    add("exact-new-public-proof",S.includes(CO.new_public_proof)&&S.split(CO.new_public_proof).length===2);
    add("same-history-prefix",F[CO.reused_public_history_prefix.file].includes(CO.reused_public_history_prefix.text)&&S.includes(CO.reused_public_history_prefix.text)&&["bytes","sha256","git_blob_sha1"].every(k=>fp(CO.reused_public_history_prefix.text)[k]===CO.reused_public_history_prefix[k]));
    add("two-row22-definition",S.includes("(u = 7 ∧ t = 15 ∧ r = 10 ∧ q = 1 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨\n  (u = 8 ∧ t = 17 ∧ r = 14 ∧ q = 10 ∧ a = 1 ∧ b = 0 ∧ c = 1)"));
    for(const s of["25 ≤ L","columnSum d L 22 ≤ columnSum d L 23 + 1","Canonical (orbit 196 (t - 2)) a V","Canonical (orbit 196 (t - 1)) p W","W = V + 1 ∧ L = W + 1","columnSum p W 21 = 0","9 ≤ columnSum p W 22"])add("explicit-SAME-output/"+s,K.new_appendix.includes(s));
    add("new-definition-qualified-in-audit",A.includes(K.module+".ThirteenSixForwardRows"));
    const api=J("CURRENT_API_BINDINGS.json"),core=api.new_core_primary_header;
    add("Nat.zero_add-primary-source",F[core.provider_file].includes(core.header)&&eq(fp(F[core.provider_file]),core.provider_identity)&&eq(fp(core.header),core.header_identity));
    const priorAPI=J("reference/Middle_API_BINDINGS.json"),graft=J("PARENT_GIT_ROWS.json");
    for(const a of api.inherited_primary_headers){const z=priorAPI.headers.find(p=>p.name===a.name);add("inherited-API/"+a.name,!!z&&z.header===a.header&&eq(z.header_identity,a.header_identity));}
    add("exact457-parent-graft",graft.rows.length===457&&H.buildGitTree(graft.rows,H).sha==="7eb98ca4ea19142639071f2c443cd06c33b8fe3b"&&T.tree.some(r=>r.path==="parent"&&r.sha==="7eb98ca4ea19142639071f2c443cd06c33b8fe3b"));
    for(const r of I.author_readback.actual_rows){const z=M.get(r.path||r.file);add("actual-leaf/"+(r.path||r.file),!!z&&z.sha===(r.git_blob_sha1||r.sha)&&z.size===(r.bytes===undefined?r.size:r.bytes)&&z.mode===r.mode);}
    const sr=J("current_context/TWENTIETH_SOURCE_REVIEW.json"),ra=J("current_context/TWENTIETH_ROOT_SOURCE_AUTHENTICATION.json");
    add("current-corrected-frame-authority",sr.candidate.commit==="e54a0b4a7d4ab2b846338f778a0f498834d14552"&&fp(F["reference/CurrentTwentiethSource.lean.txt"]).sha256===sr.source.sha256&&eq(fp(F["reference/CurrentTwentiethSource.lean.txt"]),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,ra.source_binding[k]]))));
    const ca=J("current_context/CASE_ROOT_NATIVE_ACCEPTANCE.json");
    add("accepted-Case-distinct-from-pending-target",ca.native_acceptance===true&&ca.admission_owner==="Root64 / bowen"&&J("current_context/ACCEPTED60_IMPORTS.json").imports.length===60);
    const gen=J("GENERIC_INTERFACE_REUSE.json");add("no-nine-corridor-transfer-claim",gen.not_applicable_to_selected_state.U21===3&&gen.not_applicable_to_selected_state.required_nine_step_U21===9&&gen.not_applicable_to_selected_state.interval_Q_cover_proved===false&&!CO.new_public_proof.includes("nine_step"));
    add("historical-readback-locator-explicit",J("CURRENT_DEPENDENCY_RESOLUTION.json").current_Twentieth_source.readback_commit==="6f307f67926894798f0139a448f8826a0d079cc4"&&I.locator_qualification.scope.startsWith("Retained historical"));
    add("authentic-f9-source-issuance",SCOPE.source_task.fence===9&&JSON.stringify(J("reference/FROZEN_ROOT_RECOVERY70.json")).includes(JSON.stringify(SCOPE.source_task)));
  }
  add("review-execution-boundary",I.executions.Lean===0&&I.executions.native===0&&I.executions.controller===0&&I.executions.original_provider===0&&I.executions.decoder===0&&I.executions.success_verifier===0&&I.executions.historical_suites===0);
  const failed=C.filter(r=>!r.pass);
  return {schema:1,status:failed.length?"FAIL_INDEPENDENT_SOURCE_DATA":"PASS_INDEPENDENT_SOURCE_DATA_UNCOMPILED",candidate:E.commit,check_count:C.length,failed:failed.length,checks:C,scope:{original_binders:17,original_premises:14,conclusion_implications:5,new_modules:1,endpoints:1,additional_public_premises:0,frozen_accepted:E.accepted,frozen_pending:5,nodes:E.nodes,project_edges:E.project,standard_edges:5},execution:I.executions};
}