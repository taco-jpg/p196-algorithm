return function review(x,H){
 const rows=[];const add=(id,pass,evidence)=>rows.push({id,pass:!!pass,evidence});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=t=>H.fingerprint(t);
 const pinEq=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
 const occurrences=(s,p)=>s.split(p).length-1;
 const declarations=s=>{const re=/^(private )?(theorem|def)\s+([A-Za-z0-9_]+)/gm;const ms=[...s.matchAll(re)];return ms.map((m,i)=>{const stop=i+1<ms.length?ms[i+1].index:s.indexOf("\n#check",m.index);const block=s.slice(m.index,stop);return {name:m[3],private:!!m[1],kind:m[2],header:block.slice(0,block.indexOf(":=")),block};});};
 const cmds=s=>s.split("\n").filter(l=>/^#(?:check|print axioms)\b/.test(l));
 const abiLines=s=>s.split("\n").filter(l=>/^(import|namespace|open|set_option|noncomputable)\b/.test(l));
 for(const [label,text,p] of [["old_source",x.old,x.delta.baseline],["current_source",x.cur,x.delta.current],["full_audit",x.audit,x.delta.full_audit]])add("fingerprint."+label,pinEq(pin(text),p),pin(text));
 let forward=x.old;
 for(const [i,g] of x.delta.groups.entries()){add("span."+i+".unique_before",occurrences(forward,g.before)===1,{id:g.id,declaration:g.declaration});forward=forward.replace(g.before,g.after);}
 add("forward_whole",forward===x.cur,{groups:x.delta.groups.length});
 let inverse=x.cur;
 for(let i=x.delta.groups.length-1;i>=0;i--){const g=x.delta.groups[i];add("span."+i+".unique_after",occurrences(inverse,g.after)===1,{id:g.id});inverse=inverse.replace(g.after,g.before);}
 add("inverse_whole",inverse===x.old,{old:pin(inverse)});
 add("ten_groups",x.delta.groups.length===10,{count:x.delta.groups.length});
 add("byte_delta_467",pin(x.cur).bytes-pin(x.old).bytes===467,{bytes:pin(x.cur).bytes-pin(x.old).bytes});
 const od=declarations(x.old),nd=declarations(x.cur);
 add("declaration_sequence",same(od.map(d=>[d.name,d.kind,d.private]),nd.map(d=>[d.name,d.kind,d.private]))&&od.length===24,{count:od.length});
 const changed=new Set(["reflected_rows_from_ports","upper_four_raw_step","same_upper_four_low110_has_finite_matched_exit","same_four_lower_base_four_next_support"]);
 for(let i=0;i<od.length;i++){const a=od[i],b=nd[i];add("header."+a.name,a.header===b?.header,{old:pin(a.header),current:pin(b?.header||"")});if(!changed.has(a.name))add("unchanged_body."+a.name,a.block===b?.block,{bytes:pin(a.block).bytes});}
 add("exact_changed_declarations",same(od.filter((a,i)=>a.block!==nd[i].block).map(d=>d.name),[...changed]),{names:od.filter((a,i)=>a.block!==nd[i].block).map(d=>d.name)});
 add("seven_definitions_unchanged",od.filter(d=>d.kind==="def").length===7&&od.filter(d=>d.kind==="def").every(d=>nd.find(e=>e.name===d.name)?.block===d.block),{definitions:od.filter(d=>d.kind==="def").map(d=>d.name)});
 add("audit_byte_identity",x.audit===x.authorBodies["source/OneEightLow111FourLowerBaseFourReturnAudit.lean"],pin(x.audit));
 add("module_options_imports_unchanged",same(abiLines(x.old),abiLines(x.cur)),{lines:abiLines(x.cur)});
 const sourceNames=["same_upper_four_low110_has_finite_matched_exit","same_four_lower_base_four_next_support","same_small_low110_four_six_eleven_complete_lower_return"];
 add("source_query_stream_exact",same(cmds(x.old),cmds(x.cur))&&cmds(x.cur).length===6,{commands:cmds(x.cur)});
 add("source_query_order",same(cmds(x.cur).map(l=>l.trim().split(/\s+/).slice(-1)[0].split(".").pop()),sourceNames.flatMap(n=>[n,n])),{names:sourceNames});
 add("audit_query_order",same(cmds(x.audit).map(l=>l.trim().split(/\s+/).slice(-1)[0].split(".").pop()),sourceNames.flatMap(n=>["literal_"+n,"literal_"+n])),{commands:cmds(x.audit)});
 add("three_literal_declarations",(x.audit.match(/^theorem literal_/gm)||[]).length===3,{literal_declarations:(x.audit.match(/^theorem literal_/gm)||[]).length});
 add("no_new_axiom_escape",x.delta.groups.every(g=>!/\b(sorry|admit|axiom|unsafe)\b/.test(g.after)),{scope:"Exact replacement text only"});
 add("sixteen_alias_changes",(x.cur.match(/^ *(?:· *)?change /gm)||[]).length-(x.old.match(/^ *(?:· *)?change /gm)||[]).length===16,{added:16});
 add("qualified_nat_reflexivity",x.cur.includes("⟨start,Nat.le_refl start,exit.1,?_,?_,exit⟩")&&!x.cur.includes("⟨start,le_rfl,exit.1"),{replacement:"Nat.le_refl start"});
 const requiredChanges=[
 ["reflected_rows_from_ports","change carry T j=1 at tl\n  change carry R j=0 at rl"],
 ["upper_four_raw_step","change T i=9 at tNine\n  change R i=9 at rNine\n  change carry T i=1 at tl\n  change carry R i=0 at rl"],
 ["upper_four_raw_step","change (R j+c)/10=0 at highR"],
 ["upper_four_raw_step","change U j+1=base at emission"],
 ["upper_four_raw_step","change U j=9 at uNine"],
 ["same_four_lower_base_four_next_support","change T i=9 at tNine\n  change R i=9 at rNine\n  change carry T i=1 at tl\n  change carry R i=0 at rl"],
 ["same_four_lower_base_four_next_support","change U j=4+base at emission"],
 ["same_four_lower_base_four_next_support","change U j+1=4 at lowerEmission"],
 ["same_four_lower_base_four_next_support","change U j=4+10 at upperEmission"]];
 for(const [i,[name,t]]of requiredChanges.entries())add("normalization_location."+i,nd.find(d=>d.name===name)?.block.includes(t),{declaration:name,text:t});
 for(const name of ["upper_four_raw_step","same_four_lower_base_four_next_support"])add("local_aliases."+name,["let T := nextColumns U L","let R := nextColumns T L","let j := i+1","let c := carry R (L-(j+1))"].every(t=>nd.find(d=>d.name===name).block.includes(t)),{declaration:name});
 add("phase_source_pin",pinEq(pin(x.phase),x.authorIndex.members.find(r=>r.path==="reference/ActualAncestorPhaseClosure.lean")),pin(x.phase));
 for(const [id,pattern]of [["upper_matched","P (i+1) + 1 = nextBase"],["upper_repeat","P (i+1) = 9"],["matched_next","P (i+1) = base + nextBase"],["lower_next","P (i+1) + 1 = base"],["upper_next","P (i+1) = base + 10"]])add("accepted_phase."+id,x.phase.replace(/\s+/g,"").includes(pattern.replace(/\s+/g,"")),{exact_normalized_text:pattern});
 const observed=[...x.failure.log_excerpt.matchAll(/\.lean:(\d+):(\d+): error:/g)].map(m=>m[1]+":"+m[2]);
 const expected=["213:4","214:4","245:4","247:4","257:31","266:54","277:33","283:36","289:8","301:35","308:8","362:22","394:4","396:4","408:36","420:8","422:8","426:6","428:6","430:6","434:8","436:8"];
 add("all_22_rendered_error_headers",same(observed,expected),{observed});
 add("raw_rendered_distinction",x.failure.source_log_bytes_read===13551&&x.failure.source_log_bytes_total===13551&&pin(x.failure.log_excerpt).bytes===13550&&x.failure.log_excerpt.length===12747,{raw_reported:13551,rendered:pin(x.failure.log_excerpt),rendered_characters:x.failure.log_excerpt.length,raw_held:false});
 add("untruncated_failed_leaf",x.failure.excerpt_truncated===false&&x.failure.returncode===1&&String(x.failure.stage_elapsed_seconds)==="15.886787065",{returncode:x.failure.returncode,leaf_seconds:x.failure.stage_elapsed_seconds});
 add("failed_axiom_reports_retained",(x.failure.log_excerpt.match(/depends on axioms:/g)||[]).length===3&&(x.failure.log_excerpt.match(/\bsorryAx\b/g)||[]).length===3,{failed_reports:3,admission:false});
 add("prior_genuine_author_independence",x.prior.author==="/root"&&x.prior.reviewer==="/root/cap_continuation",{original_author:x.prior.author,original_reviewer:x.prior.reviewer,current_author:"/root/uniform_gluing",current_reviewer:"/root/audit_existing"});
 add("author_main_source_audit_delta",pinEq(x.authorMain.current_source,pin(x.cur))&&pinEq(x.authorMain.full_unchanged_literal_audit,pin(x.audit))&&pinEq(x.authorMain.exact_delta,pin(x.deltaText)),{source:pin(x.cur).git_blob_sha1,audit:pin(x.audit).git_blob_sha1});
 for(const r of x.authorIndex.members)add("author_origin."+r.path,typeof x.authorBodies[r.path]==="string"&&pinEq(pin(x.authorBodies[r.path]),r),{git:r.git_blob_sha1,origin:r.origin.kind});
 add("own_carrier_members",x.authorCarrier.member_count===10&&x.authorCarrier.files.length===10&&x.authorCarrier.files.every(r=>pinEq(pin(r.text),r)&&x.authorBodies[r.path]===r.text),{current_files:x.authorCarrier.files.length});
 add("bounded_origin_index",x.authorIndex.member_count===14&&x.authorIndex.members.length===14,{members:14});
 for(const [name,text,p]of x.sidecars)add("sidecar."+name,pinEq(pin(text),p),{pin:p});
 const failed=rows.filter(r=>!r.pass);
 return {schema:"p196-source243-repair01-independent-focused-comparisons-v1",reviewer:"/root/audit_existing",current_source:pin(x.cur),unchanged_audit:pin(x.audit),rows,summary:{total:rows.length,pass:rows.length-failed.length,fail:failed.length},qualification:"Pure DATA comparison of the current repair only. No prior author or original source suite, Lean, controller, provider or native execution. Rendered failure is not the raw artifact."};
};