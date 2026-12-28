function reviewFiveRows49(files,H,evidence) {
  const checks=[];
  function ck(name,pass,detail=null){checks.push({name,pass:!!pass,detail});}
  function obj(file){return JSON.parse(files[file]);}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function pin(text,p){const h=H.fingerprint(text);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>h[k]===p[k]);}
  function count(text,part){return text.split(part).length-1;}
  function parseHeader(header){
    const m=/^theorem\s+([A-Za-z0-9_]+)/.exec(header);if(!m)throw Error("theorem header");
    let pos=m[0].length;const groups=[],args=[];
    while(pos<header.length){
      while(/\s/.test(header[pos]||""))pos++;
      if(header[pos]===":")return {name:m[1],groups,args,result:header.slice(pos+1).trim(),telescope:header.slice(m[0].length,pos)};
      if(header[pos]!=="("&&header[pos]!=="{")throw Error("binder opener "+pos);
      const start=pos,stack=[];do{const c=header[pos++];if(c==="("||c==="{"||c==="[")stack.push(c);else if(c===")"||c==="}"||c==="]")stack.pop();}while(stack.length&&pos<header.length);
      const group=header.slice(start,pos),inside=group.slice(1,-1),colon=inside.indexOf(":");if(colon<0)throw Error("binder colon");
      const names=inside.slice(0,colon).trim().split(/\s+/);groups.push(group);args.push(...names);
    }throw Error("result colon");
  }
  function guards(result){let depth=0,last=0,n=0;for(let i=0;i<result.length;i++){const c=result[i];if(c==="("||c==="{"||c==="[")depth++;else if(c===")"||c==="}"||c==="]")depth--;else if(c==="→"&&depth===0){n++;last=i+1;}}return {count:n,prefix:result.slice(0,last).trim(),body:result.slice(last).trim()};}
  const src=files["SeventeenOneU26OneReturn40FiveRows49.lean"],audit=files["SeventeenOneU26OneReturn40FiveRows49Audit.lean"];
  const types=obj("PUBLIC_TYPES.json"),prior=obj("reference/PARENT_PUBLIC_TYPES.json"),keep=obj("PARENT_CONCLUSION_PRESERVATION.json"),copies=obj("EXACT_PRIVATE_COPIES.json"),scope=obj("SOURCE_SCOPE.json"),author=obj("AUTHOR_BOUNDED_DATA.json");
  const parentPub=obj("reference/PARENT_CHECKED_PUBLICATION.json"),parentNative=obj("reference/PARENT_LEAN_VERIFICATION.json");
  const publication=JSON.parse(evidence.author_publication),readback=JSON.parse(evidence.author_readback);
  ck("candidate_commit",publication.candidate.commit==="d00b80709804ddf1d7ca45959fca5299459dce95");
  ck("candidate_whole_tree",publication.candidate.tree===evidence.raw.tree.sha);
  ck("candidate_sole_parent",evidence.raw.parents.length===1&&evidence.raw.parents[0].sha===publication.candidate.parent);
  ck("candidate_file_count",evidence.rows.length===17&&Object.keys(files).length===17);
  for(const row of evidence.rows)ck("whole_file:"+row.file,pin(files[row.file],row)&&same(evidence.whole_reads[row.file],{...H.fingerprint(files[row.file]),whole:true,exact:true}),H.fingerprint(files[row.file]));
  ck("computed_packet_tree",H.buildGitTree(evidence.rows.map(r=>({path:r.file,...r})),H).sha===publication.candidate.packet_tree);
  const paths=evidence.rows.map(r=>publication.candidate.root+"/"+r.file).sort();
  ck("exact_17_additions",evidence.delta.files.length===17&&evidence.delta.files.every(r=>r.status==="added")&&same(evidence.delta.files.map(r=>r.filename).sort(),paths));
  ck("author_readback_commit",publication.readback.commit==="dbaa37860765e5fecc6c3267c94464fa3086bff5");
  ck("author_readback_whole",pin(evidence.author_readback,publication.readback_file));
  ck("author_readback_raw",evidence.side_raw.tree.sha===publication.readback.tree&&evidence.side_raw.parents.length===1&&evidence.side_raw.parents[0].sha===publication.candidate.commit);
  ck("author_readback_two_additions",evidence.side_delta.files.length===2&&evidence.side_delta.files.every(r=>r.status==="added")&&same(evidence.side_delta.files.map(r=>r.filename).sort(),[publication.readback.root+"/FINAL_HANDOFF.json",publication.readback.root+"/SOURCE_READBACK.json"]));
  ck("author_sidecar_candidate",readback.candidate.commit===publication.candidate.commit);
  ck("source_pin",pin(src,types.source)&&pin(src,publication.source));
  ck("literal_audit_pin",pin(audit,types.literal_audit)&&pin(audit,publication.audit));
  ck("one_direct_import",same([...src.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]),["SeventeenOneU26OneReturn40SixHigh100Exclusion"]));
  ck("eight_source_declarations",[...src.matchAll(/^(?:private )?theorem\s+/gm)].length===8);
  ck("six_private_declarations",[...src.matchAll(/^private theorem\s+/gm)].length===6);
  ck("two_public_declarations",[...src.matchAll(/^theorem\s+/gm)].length===2);
  ck("no_placeholder_or_trust_override",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|debug\.skipKernelTC|implemented_by/.test(src+" "+audit));
  const g=types.public_endpoints[0],a=types.public_endpoints[1],pg=parseHeader(g.complete_source_header),pa=parseHeader(a.complete_source_header),plg=parseHeader(g.complete_literal_audit_header),pla=parseHeader(a.complete_literal_audit_header),pp=parseHeader(prior.complete_source_header),ppl=parseHeader(prior.complete_literal_audit_header);
  for(const [label,t,parsed,literal]of [["generic",g,pg,plg],["actual",a,pa,pla]]){
    ck(label+"_whole_source_header",count(src,t.complete_source_header)===1&&src.includes(t.complete_source_header+" := by"));
    ck(label+"_whole_literal_header",count(audit,t.complete_literal_audit_header)===1);
    ck(label+"_argument_names",same(parsed.args,t.arguments));
    ck(label+"_literal_argument_names",same(parsed.args,literal.args));
    ck(label+"_literal_telescope",parsed.telescope===literal.telescope);
    ck(label+"_literal_result",parsed.result===literal.result);
    const applicationTail=audit.slice(audit.indexOf(t.complete_literal_audit_header)+t.complete_literal_audit_header.length);
    const applicationStop=applicationTail.search(/\n(?:theorem |#print |end )/);
    const application=applicationTail.slice(0,applicationStop<0?applicationTail.length:applicationStop).trim().replace(/\s+/g," ");
    ck(label+"_literal_direct_application",application===":= P196.Research."+types.module+"."+t.name+" "+t.arguments.join(" "));
  }
  ck("generic_exact_21",pg.args.length===21&&g.argument_count===21);
  ck("generic_has_no_q_or_future_premise",!/\b(?:Q|hQ|hB|hcQ|hcB|hcC|hsmall)\b/.test(g.complete_source_header));
  ck("generic_low_U_T_01",g.complete_source_header.includes("(hUl : carry U (i+1)=0)")&&g.complete_source_header.includes("(hTl : carry (nextColumns U L) (i+1)=1)"));
  ck("generic_reflected_111",["(hUh : carry U (L-(i+1))=1)","(hTh : carry (nextColumns U L) (L-(i+1))=1)","(hRh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=1)"].every(t=>g.complete_source_header.includes(t)));
  ck("generic_P_one_or_ten",g.complete_source_header.includes("(hPi : P i=1 ∨ P i=10)"));
  ck("generic_strict_room",g.complete_source_header.includes("(hi : i+1<W)"));
  ck("generic_false_conclusion",pg.result==="False");
  ck("actual_exact_50",pa.args.length===50&&a.argument_count===50&&same(pa.args,prior.actual_parameters));
  ck("actual_parent_telescope_byte_exact",pa.telescope===pp.telescope&&pla.telescope===ppl.telescope);
  const ag=guards(pa.result),lg=guards(pla.result),ppg=guards(pp.result),plpg=guards(ppl.result);
  ck("actual_all_twelve_guards",ag.count===12&&lg.count===12&&ppg.count===12&&plpg.count===12&&ag.prefix===ppg.prefix&&lg.prefix===plpg.prefix);
  ck("parent_source_complete_header",files["reference/ParentActual50.lean"].includes(prior.complete_source_header+" := by"));
  ck("parent_literal_complete_header",files["reference/ParentActual50Audit.lean"].includes(prior.complete_literal_audit_header));
  ck("parent_source_type_pin",pin(files["reference/ParentActual50.lean"],prior.source));
  ck("parent_literal_type_pin",pin(files["reference/ParentActual50Audit.lean"],prior.literal_audit));
  ck("whole_parent_source_conclusion",count(src,keep.complete_parent_guarded_conclusion)===1&&ppg.body===keep.complete_parent_guarded_conclusion.trim());
  ck("whole_parent_literal_conclusion",count(audit,keep.complete_parent_guarded_conclusion)===1&&plpg.body===keep.complete_parent_guarded_conclusion.trim());
  ck("parent_conclusion_full_fingerprint",pin(keep.complete_parent_guarded_conclusion,keep.conclusion_binding));
  ck("retention_same_witness_arguments",same(keep.same_50_arguments,pa.args)&&keep.same_A_P_U_V_W_L===true);
  ck("actual_parent_call_50_plus_12_exact",src.includes(prior.endpoint+"\n    "+pa.args.concat(keep.same_12_conclusion_guards).join(" ")));
  ck("all_twelve_intro_guards",src.includes("  intro "+keep.same_12_conclusion_guards.join(" ")+"\n"));
  ck("new_scope_no_caller_premises",types.new_actual_caller_premises===0&&keep.new_caller_premises===0&&prior.new_caller_premises===0);
  ck("actual_width_from_parent",src.includes("have v50 : 50 ≤ V := prior48.1")&&src.includes("have hi : 49+1<W := by\n    rw [hWV]\n    exact Nat.lt_succ_of_le v50"));
  ck("actual_prior_no_seven_retained",src.includes("have no7 : U 49≠7 := (previous.2 q4215 q4415 u4).1"));
  ck("actual_same_row49_projection",src.includes("have current49 := previous.1.2 q4215 q4415 u4"));
  ck("actual_generic_call_at_49",src.includes("P U W L 49 hP hU hT hR hLW hGrowP hPU hcU hcT hi ps ul50 tl50 uh50 th50 rh50"));
  ck("new_scalar_lower_17",src.includes("private theorem low01_high111_lower")&&src.includes("    17 ≤ u := by"));
  ck("new_scalar_upper_11",src.includes("private theorem one_ten_predecessor_upper")&&src.includes("(e : u=(z+low)%10+(p+back)%10) : u ≤ 11 := by"));
  ck("generic_final_contradiction",src.includes("exact (by decide : ¬ ((17 : Nat) ≤ 11)) (lower.trans upper)"));
  ck("generic_index_normalization",["[Nat.add_assoc,Nat.reduceAdd,hUh] at eu","[Nat.add_assoc,Nat.reduceAdd,hTh] at etHigh","[Nat.add_assoc,Nat.reduceAdd,hRh] at erHigh","[Nat.add_assoc,Nat.reduceAdd,hUl,Nat.add_zero] at et","[Nat.add_assoc,Nat.reduceAdd,hTl] at er"].every(t=>src.includes(t)));
  ck("four_exact_copy_descriptors",copies.copies.length===4&&pin(files["reference/CheckedSource42.lean"],copies.provider_source));
  for(const c of copies.copies){ck("copy_provider_span:"+c.name,files[c.source].slice(c.start,c.end)===c.complete_span);ck("copy_complete_fingerprint:"+c.name,pin(c.complete_span,c.binding));ck("copy_current_exact:"+c.name,count(src,c.complete_span)===1);}
  const append=keep.appended_conclusion;
  ck("append_source_and_literal_exact",count(src,append)===1&&count(audit,append)===1);
  ck("append_three_existing_guards",append.startsWith("    (Q U L 42=15 → Q U L 44=15 → U 46=4 →"));
  ck("append_excludes_six_only",append.includes("U 49≠6")&&!append.includes("Q U L 49≠10"));
  const rowre=/\(U 49=(\d+) ∧ T U L 49=(\d+) ∧ R U L 49=(\d+) ∧ Q U L 49=(\d+) ∧ ([\s\S]*?)carry U \(L-50\)=(\d+) ∧ carry \(T U L\) \(L-50\)=(\d+) ∧ carry \(R U L\) \(L-50\)=(\d+)\)/g;
  const rows=[...append.matchAll(rowre)].map(m=>({u:+m[1],t:+m[2],r:+m[3],q:+m[4],p:m[5].trim().replace(/\s+∧$/,""),high:[+m[6],+m[7],+m[8]],text:m[0]}));
  ck("five_correlated_rows",rows.length===5);
  ck("five_exact_numeric_rows",same(rows.map(r=>[r.u,r.t,r.r,r.q,...r.high]),[[8,17,15,10,0,0,0],[8,18,17,15,1,0,1],[10,1,3,6,0,0,0],[10,2,5,10,1,0,0],[11,3,7,15,0,0,1]]));
  for(let i=0;i<rows.length;i++)ck("retained_parent_row:"+i,keep.complete_parent_guarded_conclusion.includes(rows[i].text));
  ck("Q49_ten_retained_twice",rows.filter(r=>r.q===10).length===2);
  ck("future_free_P_ports_retained",same(rows.map(r=>r.p),["(P 49=3 ∨ P 49=12)","(P 49=3 ∨ P 49=12)","(P 49=4 ∨ P 49=13)","(P 49=4 ∨ P 49=13)","P 49=5"]));
  ck("current_source_only",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.execution_authority_for_this_candidate===null&&scope.native_processes===0&&scope.canonical_admission===false);
  ck("current_no_closure_claim",scope.invariant_or_branch_closure_claimed===false&&scope.q_value_cycle_claimed===false);
  ck("no_current_objects_or_controls",!Object.keys(files).some(n=>/\.olean$|ACTIVATION_CONSUMED|PRELAUNCH_AUTHORITY/.test(n)));
  ck("author_18_authenticated_not_replayed",author.total===18&&author.passed===18&&author.failed===0&&author.native_or_enumeration_executed===false);
  ck("parent_checked_authority",parentPub.candidate.commit===keep.parent_checked_commit&&parentPub.readback.commit===keep.parent_checked_readback&&parentPub.candidate.commit==="2217fd6cefb44d4a8bfdce9a6ab2eb4482fcf409");
  ck("parent_native_source_and_audit_bindings",pin(files["reference/ParentActual50.lean"],parentNative.sources.source.binding)&&pin(files["reference/ParentActual50Audit.lean"],parentNative.sources.audit.binding));
  ck("parent_saved_three_pass",parentNative.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&parentNative.stages.length===3&&parentNative.stages.every(s=>s.returncode===0&&!s.timed_out&&same(s.object,parentPub.object)));
  ck("parent_cost_current_total_retained",parentNative.all_column50_seconds==="612.2148865589926"&&scope.all_prior_column50_seconds===parentNative.all_column50_seconds&&parentPub.all_column50_seconds===parentNative.all_column50_seconds&&scope.cost_reset===false);
  ck("historical_prior_snapshot_qualified",obj("history/PRIOR_ATTEMPT_HISTORY.json").prior_consumed_seconds==="584.7804392909926"&&parentNative.prior_consumed_seconds==="584.7804392909926");
  ck("source_axiom_queries",same([...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),types.public_endpoints.map(e=>e.name)));
  ck("audit_axiom_queries",same([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),types.public_endpoints.map(e=>"literal_"+e.name)));
  for(const alias of JSON.parse(evidence.author_readback).exact_prior_reuses){const actual=evidence.parent_alias_whole[alias.path];ck("current_parent_alias:"+alias.path,actual.commit===alias.prior_commit&&actual.path===alias.prior_root+"/"+alias.prior_path&&actual.whole===true&&actual.exact===true&&pin(files[alias.path],actual.binding),actual);}
  return {schema:1,status:checks.every(r=>r.pass)?"PASS_CURRENT_INDEPENDENT_SOURCE_BINDINGS":"FAIL_CURRENT_INDEPENDENT_SOURCE_BINDINGS",total:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,checks,rows:rows.map(({text,...r})=>r),native_processes:0,author_checker_executions:0,historical_suite_executions:0};
}
