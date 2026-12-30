function reviewPhase53Pair(api,docs,classification,raw,finiteApi,finiteBindings,H){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256,own=new Map(api.own.map(x=>[x.name,x])),called=new Map(api.called.map(x=>[x.qualified_name,x]));
 function check(id,pass,evidence={}){checks.push({id,pass:!!pass,evidence});}
 const norm=s=>s.replace(/\s+/g," ").trim();
 for(const m of api.source_map){const d=docs[m.path];check("source:"+m.path,!!d&&pinEq(H.pin(d.text),m),{pin:m});}
 for(const [kind,rs] of [["own",api.own],["called",api.called]])for(const r of rs){
  const d=docs[r.source_file],span=r.span??{start_byte:r.start_byte,end_byte:r.end_byte},bytes=H.utf8(d.text),fb=H.utf8(r.full),actual=bytes.slice(span.start_byte,span.end_byte);
  check(kind+":split:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  check(kind+":span:"+r.qualified_name,actual.length===fb.length&&actual.every((v,i)=>v===fb[i]),{span,source:r.source});
  check(kind+":source:"+r.qualified_name,pinEq(H.pin(d.text),r.source));
  for(const k of ["full","type","body"])check(kind+":"+k+"_pin:"+r.qualified_name,pinEq(H.pin(r[k]),r[k+"_pin"]));
 }
 const term=JSON.parse(own.get("terminal53").body),matched=JSON.parse(own.get("matched53").body),remaining=JSON.parse(own.get("remaining53").body),key=q=>JSON.stringify(q);
 check("counts",same([term.length,matched.length,remaining.length],[214,96,118]));
 check("saved_matched_exact",same(matched,classification.matched53));
 check("saved_remaining_exact",same(remaining,classification.remaining53));
 const rows=finiteBindings.find(x=>x.phase===53).rows.map(x=>x.prefix);check("full_finite_terminal_identity",same(term,rows),{whole:H.pin(JSON.stringify(rows)),count:rows.length});
 const terminalSet=new Set(term.map(key)),matchedSet=new Set(matched.map(key)),remainingSet=new Set(remaining.map(key));
 check("partition_exact_unique",terminalSet.size===214&&matchedSet.size===96&&remainingSet.size===118&&matched.every(q=>terminalSet.has(key(q))&&!remainingSet.has(key(q)))&&remaining.every(q=>terminalSet.has(key(q)))&&term.every(q=>matchedSet.has(key(q))||remainingSet.has(key(q))));
 check("classification_whole",classification.rows.length===214&&new Set(classification.rows.map(x=>x.node_id)).size===214);
 for(const r of classification.rows){
  const n=raw.nodes[r.node_id];check("saved_terminal:"+r.node_id,n&&n.id===r.node_id&&n.phase===53&&same(n.prefix,r.prefix)&&same(n.context_ids,r.context_ids)&&terminalSet.has(key(n.prefix)),{node_id:r.node_id,prefix:r.prefix,context_ids:r.context_ids});
  check("saved_label_partition:"+r.node_id,r.matched?matchedSet.has(key(r.prefix)):remainingSet.has(key(r.prefix)));
 }
 const legacy=classification.rows.filter(x=>x.legacy_ordinal!==null&&x.legacy_ordinal!==undefined).length,compact=classification.rows.filter(x=>x.compact).length,overlap=classification.rows.filter(x=>x.compact&&x.legacy_ordinal!==null&&x.legacy_ordinal!==undefined).length;
 check("retained_label_counts",legacy===50&&compact===66&&overlap===20&&classification.rows.filter(x=>x.matched).length===96,{legacy,compact,overlap,qualification:"Counts of saved labels only; provider predicate not invoked."});
 const ns="W20ScalarT240.Terminal22Selected16Forced24HeadsRemainingThrough53.";
 const pairs=[["caps_entry45_remaining53","caps_certificate_endpoint"],["caps_entry36_remaining53","caps_entry36_certificate_endpoint"],["caps_twelve_heads_remaining53","caps_twelve_heads_certificate_endpoint"],["caps_forced24_code0_remaining53","caps_forced24_code0_certificate_endpoint"],["caps_code3_remaining53","caps_code3_certificate_endpoint"]];
 for(const [name,prior]of pairs){
  const r=own.get(name),p=called.get(ns+prior);let expected=p.type.replace("theorem "+prior,"theorem "+name).replace("    (cert : Certificate)\n","").replace("forestMembers (cert.forest 53)","remaining53");
  check("actual:type_preserved:"+name,norm(expected)===norm(r.type),{old_type:p.type,new_type:r.type});
  const argumentsText=name==="caps_forced24_code0_remaining53"?"code hcode hremaining hsrc":name==="caps_code3_remaining53"?"code hcode hthree hsrc":"hentry";
  const call=prior+" certificate width rows hc b hb hw15 h27 h36 "+argumentsText;
  check("actual:concrete_call:"+name,r.body.includes(call)&&r.body.includes("apply caps_cover_remaining53 width rows hc b hb (by omega)")&&r.body.includes("simpa only [at53_eq_terminal53] using endpoint")&&r.body.includes("(rows.getD (b+53) []).take 5∈at53"),{exact_call:call});
 }
 check("actual:matched_supplier",own.get("caps_matched53_excluded").body.trim()==="by\n  exact caps_provider53_excluded width rows hc b hb hw6 (matched_provider _ hentry)");
 check("actual:width6_explicit",own.get("caps_matched53_excluded").type.includes("(hw6 : 6≤width)")&&own.get("caps_cover_remaining53").type.includes("(hw6 : 6≤width)"));
 check("actual:exhaustive_partition",own.get("caps_cover_remaining53").body.includes("rcases (mem_partition _).mp hentry with hm | hr")&&own.get("caps_cover_remaining53").body.includes("False.elim (caps_matched53_excluded width rows hc b hb hw6 hm)")&&own.get("caps_cover_remaining53").body.includes("exact hr"));
 check("actual:concrete_tree_equality",own.get("at53_eq_terminal53").full==="theorem at53_eq_terminal53 : at53=terminal53 := by decide +kernel");
 const finiteAt=finiteApi.own.find(x=>x.name==="at53"),finiteForest=finiteApi.own.find(x=>x.name==="forest53"),cert=finiteApi.own.find(x=>x.name==="certificate");
 check("finite:exact_definitional_bridge",finiteAt.body.trim()==="forestMembers forest53"&&finiteForest.body.trim()===".leaf tree53"&&cert.body.includes("forest := finiteForest"));
 check("finite:partition_facts",own.get("partition_counts").type.includes("terminal53.length=214 ∧ matched53.length=96 ∧ remaining53.length=118")&&own.get("matched_checked").type.includes("matched53.all provider53B=true")&&own.get("remaining_checked").type.includes("provider53B q=false"));
 check("finite:membership_elimination",own.get("matched_provider").body.includes("List.all_eq_true.mp matched_checked q hq")&&own.get("remaining_not_provider").body.includes("of_decide_eq_true (List.all_eq_true.mp remaining_checked q hq)")&&own.get("mem_partition").body.includes("List.mem_append.mpr hq"));
 const subjects=["Phase53Partition.lean.txt","Phase53Reduced.lean.txt"],prints=[];
 for(const path of subjects){
  const t=docs[path].text,ps=[...t.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);prints.push(...ps);
  check("subject:source_only:"+path,!/\b(?:sorry|admit|native_decide)\b/.test(t)&&!/^axiom\b/m.test(t)&&ps.every(x=>own.has(x)));
  check("subject:namespace:"+path,t.includes("namespace W20ScalarT240.Terminal22Selected16Forced24HeadsPhase53\n")&&t.trimEnd().endsWith("end W20ScalarT240.Terminal22Selected16Forced24HeadsPhase53"));
 }
 check("prints",prints.length===17&&new Set(prints).size===17,{prints});
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-phase53-root-pair-independent-comparison-v1",status:failures.length?"FAILED":"CLOSED_SOURCE_MATH_API_NATIVE_PENDING",counts:{checks:checks.length,failures:failures.length,own:api.own.length,called:api.called.length,prints:prints.length},checks,failures,qualification:"Only source/API and saved literal/label correspondence checked; no original query, provider predicate, physical transition, finite Lean proof or native invocation."};
}
