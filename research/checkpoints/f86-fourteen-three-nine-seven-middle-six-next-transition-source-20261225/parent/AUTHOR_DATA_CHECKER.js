function verifyMiddleSixForwardPacket(files,H) {
  const checks=[]; const add=(id,ok,actual=null)=>checks.push({id,ok:!!ok,actual});
  const J=p=>JSON.parse(files[p]); const fp=H.fingerprint;
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const take=(s,at,n)=>{let i=at,b=0;while(i<s.length&&b<n){const c=s.codePointAt(i);b+=c<=0x7f?1:c<=0x7ff?2:c<=0xffff?3:4;i+=c>0xffff?2:1;}return b===n?s.slice(at,i):null;};
  const scope=J("SOURCE_SCOPE.json"),types=J("PUBLIC_TYPES.json"),comp=J("SOURCE_COMPOSITION.json");
  const source=files[scope.source.file],audit=files[scope.audit.file],parent=files["reference/MiddleSixSource.lean.txt"];
  const status=J("FINAL_STATUS.json"),closure=J("EXACT_SOURCE_CLOSURE.json"),manifest=J("current_context/ACCEPTED60_IMPORTS.json");
  const pin=(id,t,p)=>add(id,["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(t)[k]===p[k]),fp(t));
  pin("current-source",source,scope.source);pin("literal-audit",audit,scope.audit);
  add("source-only",scope.compiled===false&&scope.native_acceptance===null&&status.native_acceptance===false&&status.independent_review===null&&status.object===null);
  add("original-public-boundary",scope.original_binders===17&&scope.original_premises===14&&scope.original_conclusion_implications===5&&scope.additional_public_premises===0&&scope.new_public_premises.length===0);
  add("full-current-source-type",source.includes("theorem "+scope.endpoint.split(".").pop()+types.complete_source_type+" := by\n"));
  add("full-current-audit-type",audit.includes("example"+types.complete_literal_audit_type+" := by\n"));
  const cut="columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →";
  for(const [label,prior,current,appendix] of [
    ["source",types.parent_complete_source_type,types.complete_source_type,types.new_appendix],
    ["literal",types.parent_complete_literal_audit_type,types.complete_literal_audit_type,types.new_appendix.replace(/\bThirteenSixForwardRows\b/g,scope.module+".ThirteenSixForwardRows")]
  ]) {
    const at=prior.indexOf(cut)+cut.length;
    add(label+"-full-parent-inverse",at>=cut.length&&current===prior.slice(0,at)+"\n    ("+prior.slice(at)+"\n    ) ∧"+appendix);
    const telescope=prior.slice(0,prior.indexOf("    columnSum d L 4 = 9 →"));
    add(label+"-binder-count",[...telescope.matchAll(/\((\w+)\s*:/g)].length===17);
  }
  add("parent-source-type-present",parent.includes(types.parent_complete_source_type));
  add("parent-audit-type-present",files["reference/MiddleSixAudit.lean.txt"].includes(types.parent_complete_literal_audit_type));
  add("single-unchanged-parent-call",source.split(comp.imports[0]+"."+J("CURRENT_API_BINDINGS.json").direct_parent_endpoint.endpoint.split(".").pop()).length===2);
  add("one-project-import",source.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import "+comp.imports[0]);
  add("no-proof-placeholder",!(/\b(?:sorry|admit|axiom)\b/.test(source.replace(/#print axioms[^\n]*/g,""))));
  add("entire-new-proof",source.includes(comp.new_public_proof));
  add("exact-reused-history-prefix",files[comp.reused_public_history_prefix.file].includes(comp.reused_public_history_prefix.text)&&source.includes(comp.reused_public_history_prefix.text));
  pin("reused-history-prefix-pin",comp.reused_public_history_prefix.text,comp.reused_public_history_prefix);
  const cps=J("EXACT_PRIVATE_COPIES.json");
  add("33-exact-private-copies",cps.count===33&&cps.copies.length===33);
  for(const c of cps.copies) {
    const p=files[c.provider.file],mark="private theorem "+c.name,at=p.indexOf(mark),end=p.indexOf("\nprivate theorem ",at+mark.length),endPublic=p.indexOf("\ntheorem ",at+mark.length);
    const n=Number(c.fingerprint.bytes);let found=null;
    if(at>=0)found=take(p,at,n);
    add("copy/"+c.name+"/provider",found!==null&&eq(fp(found),c.fingerprint));
    add("copy/"+c.name+"/whole-current",found!==null&&source.split(found).length===2);
  }
  const lemmas=J("NEW_LEMMA_BINDINGS.json"),starts=[...source.matchAll(/^private theorem (\w+)/gm)];
  add("40-total-private-declarations",starts.length===40);
  add("seven-new-private-declarations",lemmas.new_private_lemmas.length===7);
  for(const l of lemmas.new_private_lemmas){
    const at=source.indexOf("private theorem "+l.name);let t=null;
    if(at>=0)t=take(source,at,l.bytes);
    add("new/"+l.name,t!==null&&["bytes","sha256","git_blob_sha1"].every(k=>fp(t)[k]===l[k]));
  }
  add("two-forward-rows",source.includes("(u = 7 ∧ t = 15 ∧ r = 10 ∧ q = 1 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨\n  (u = 8 ∧ t = 17 ∧ r = 14 ∧ q = 10 ∧ a = 1 ∧ b = 0 ∧ c = 1)"));
  add("same-canonical-witness",types.new_appendix.includes("Canonical (orbit 196 (t - 2)) a V")&&types.new_appendix.includes("Canonical (orbit 196 (t - 1)) p W")&&types.new_appendix.includes("nextColumns (columnSum a V) V i = columnSum p W i")&&types.new_appendix.includes("nextColumns (columnSum p W) W i = columnSum d L i"));
  add("bound-and-zero-state",types.new_appendix.includes("columnSum d L 22 ≤ columnSum d L 23 + 1")&&types.new_appendix.includes("columnSum p W 21 = 0")&&types.new_appendix.includes("25 ≤ L"));
  const graph=new Map(closure.graph),seen=new Set();const visit=n=>{if(n==="Std"||seen.has(n))return;seen.add(n);for(const d of graph.get(n)||[])visit(d);};visit(scope.module);
  add("complete66-node-closure",graph.size===66&&seen.size===66&&[...graph.keys()].every(n=>seen.has(n)));
  add("103-project-edges",closure.graph.reduce((n,r)=>n+r[1].filter(x=>x!=="Std").length,0)===103&&closure.project_edges===103);
  add("five-Std-edges",closure.standard_edges===5&&closure.standard_import_edges.length===5);
  add("accepted60-only",manifest.imports.length===60&&manifest.records.length===0&&closure.accepted_inputs===60&&closure.pending.length===5&&closure.pending_dependencies===5);
  add("accepted-module-identities",eq(closure.accepted_modules,manifest.imports.map(r=>r.module))&&closure.accepted_modules.every(n=>graph.has(n)));
  add("all-five-pending-not-accepted",closure.pending.every(p=>!closure.accepted_modules.includes(p.module)&&p.native_acceptance===null&&p.object===null));
  const rows=J("PARENT_GIT_ROWS.json");add("457-parent-Git-identities",rows.rows.length===457);
  add("exact-parent-Git-tree",H.buildGitTree(rows.rows,H).sha===rows.candidate.packet_tree);
  const api=J("CURRENT_API_BINDINGS.json"),priorAPI=J("reference/Middle_API_BINDINGS.json");
  for(const a of api.inherited_primary_headers){
    const p=priorAPI.headers.find(z=>z.name===a.name),r=rows.rows.find(z=>"parent/"+z.path===a.current_provider_file);
    add("API/"+a.name+"/whole-header",!!p&&a.header===p.header&&eq(a.header_identity,p.header_identity));
    add("API/"+a.name+"/provider-identity",!!r&&r.git_blob_sha1===a.current_provider_identity.git_blob_sha1&&r.bytes===a.current_provider_identity.bytes);
  }
  const nc=api.new_core_primary_header;pin("Nat.zero_add-full-primary-source",files[nc.provider_file],nc.provider_identity);
  add("Nat.zero_add-full-header",files[nc.provider_file].includes(nc.header)&&eq(fp(nc.header),nc.header_identity));
  const recovery=J("reference/FROZEN_ROOT_RECOVERY70.json"),claim=scope.source_task;
  add("actual-source-fence9",claim.fence===9&&claim.owner==="bowen"&&claim.agentNumber===64&&JSON.stringify(recovery).includes(JSON.stringify(claim)));
  add("historical-fence8-preserved",J("history/early/SOURCE_SCOPE.json").source_task.fence===8);
  add("source-audit-unchanged-since-early",status.source.sha256===J("history/early/SOURCE_SCOPE.json").source.sha256&&status.audit.sha256===J("history/early/SOURCE_SCOPE.json").audit.sha256);

  const sr=J("current_context/TWENTIETH_SOURCE_REVIEW.json"),ra=J("current_context/TWENTIETH_ROOT_SOURCE_AUTHENTICATION.json");
  pin("reviewed-Twentieth-source",files["reference/CurrentTwentiethSource.lean.txt"],sr.source);
  pin("Root-Twentieth-source",files["reference/CurrentTwentiethSource.lean.txt"],ra.source_binding);
  pin("genuine-Twentieth-review-main",files["current_context/TWENTIETH_SOURCE_REVIEW.json"],ra.genuine_source_review);
  add("current-Twentieth-public-interface",sr.original_binders===17&&sr.original_premises===14&&sr.original_conclusion_implications===5&&sr.public_statement_unchanged===true&&sr.public_proof_changed===false&&sr.entire_public_suffix_unchanged===true);
  add("current-Twentieth-pending-admission",sr.native_acceptance===false&&sr.control_approval===false&&sr.new_object===null);
  add("current-Twentieth-whole-source-type",files["reference/CurrentTwentiethSource.lean.txt"].includes(sr.complete_source_type)&&ra.complete_source_type===sr.complete_source_type&&ra.complete_literal_audit_type===sr.complete_literal_audit_type);
  const carryDelta=J("reference/LOW_CARRY_PROOF_DELTA.json");let forward=files["reference/FailedTwentiethSource.lean.txt"],inverse=files["reference/CurrentTwentiethSource.lean.txt"];
  add("five-existing-carry-operations",carryDelta.operations.length===5);
  for(const o of carryDelta.operations){add("carry-forward/"+o.id,forward.split(o.before).length===2);forward=forward.replace(o.before,o.after);}
  for(const o of [...carryDelta.operations].reverse()){add("carry-inverse/"+o.id,inverse.split(o.after).length===2);inverse=inverse.replace(o.after,o.before);}
  add("whole-existing-carry-forward",forward===files["reference/CurrentTwentiethSource.lean.txt"]);
  add("whole-existing-carry-inverse",inverse===files["reference/FailedTwentiethSource.lean.txt"]);
  const ca=J("current_context/CASE_ROOT_NATIVE_ACCEPTANCE.json"),cr=J("current_context/CASE_SOURCE_REVIEW.json"),last=manifest.imports[manifest.imports.length-1];
  add("genuine-Case-already-accepted",ca.native_acceptance===true&&ca.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CASE_DECLARATION38_LOW_CARRY_NATIVE_ORIGINAL"&&ca.admission_owner==="Root64 / bowen");
  add("accepted-Case-exact-source",last.module===ca.source.module&&["bytes","sha256","git_blob_sha1"].every(k=>last.source[k]===ca.source[k]&&cr.source[k]===ca.source[k]));
  add("accepted-Case-full-public-type",ca.complete_source_type===cr.complete_source_type&&ca.complete_literal_audit_type===cr.complete_literal_audit_type);
  add("accepted-Case-existing-manifest-receipt",last.original_acceptance.commit==="a739c3bc775f8c56609afad0bc7386a444a0d348"&&last.original_acceptance.root_schema===ca.status);

  const generic=J("GENERIC_INTERFACE_REUSE.json");
  pin("accepted-corridor-complete-source",files["reference/MatchedTransferProvider.lean.txt"],generic.provider);
  add("no-uniform-corridor-premise",generic.not_applicable_to_selected_state.U21===3&&generic.not_applicable_to_selected_state.required_nine_step_U21===9&&generic.not_applicable_to_selected_state.interval_Q_cover_proved===false&&!comp.new_public_proof.includes("nine_step"));
  let grand=0;
  for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let n=0;n<=18;n++){
    const A20=1+9*a,l21=a,l22=Math.floor((n+l21)/10),out=(n+l21)%10;
    if(10*a===out+A20+b&&b===Math.floor((n+c)/10)){
      grand++;add("grand-zero/"+[a,b,c,n].join("/"),A20===10&&n===9&&l21===1&&l22===1&&b===0&&c===0);
    }
  }
  add("grand-zero-premise-nonempty",grand===1,{count:grand});
  let predecessor=0;
  for(let p=9;p<=18;p++)for(let b=0;b<=1;b++)for(let q=0;q<=18;q++)for(let c=0;c<=1;c++){
    const a=Math.floor((p+b)/10),u=p%10+a,v=(q+c)%10+(p+b)%10;
    if(u>=7&&u<=9){predecessor++;add("next-lower/"+[p,b,q,c].join("/"),u<=v+1);}
  }
  add("next-lower-premise-count",predecessor===266,{count:predecessor});
  const table=[[7,15,10,1,1,0,0],[8,16,12,6,0,0,1],[8,17,14,10,1,0,1],[9,18,17,15,0,1,0]];
  const counts=[];
  for(let k=0;k<table.length;k++){const z=table[k];let count=0;
    for(let u=0;u<=18;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
      const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10;
      if(z[0]<=u+1&&Math.floor((u+a)/10)===z[4]&&Math.floor((t+b)/10)===z[5]&&Math.floor((r+c)/10)===z[6])count++;
    }counts.push(count);
  }
  add("next-column-two-exclusions",counts[1]===0&&counts[3]===0,{counts});
  add("execution-remains-source-only",Object.values(status.execution).every(v=>v===0)&&status.source_suite_repetitions===0);
  const failed=checks.filter(c=>!c.ok);
  return {schema:1,status:failed.length?"FAIL":"PASS_SOURCE_ONLY_AUTHOR_DATA",check_count:checks.length,failed:failed.length,checks,coverage:{historical_suite_executions:0,Lean_executions:0,native_executions:0,finite_data_only:true,independent_review:null}};
}
