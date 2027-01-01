return function check(I,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const s=I.build.source,old=I.old_source,p=JSON.parse(I.plan),basis=JSON.parse(I.build.qualified_basis),delta=JSON.parse(I.build.correction),module="P196.Direct196Overflow.COneAOneG47PairedHistory",prior=basis.pending_providers[module],target=p.targets[0];
 const enter=JSON.parse(I.consumption),done=JSON.parse(I.completion),outcome=JSON.parse(I.outcome);
 ck("old failed source",H.pin(old).git_blob==="41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0");
 ck("new source",H.pin(s).git_blob==="7678700ee02916cae886774f9051f22d4460f854"&&eq(H.pin(s),I.expected.source));
 for(const k of ["full","imported","correction"])ck("selected "+k,eq(H.pin(I.build[k]),I.expected[k]));
 ck("plan pin",eq(H.pin(I.plan),I.expected.plan));ck("builder pin",eq(H.pin(I.builder),I.expected.builder));
 ck("full audit unchanged",H.pin(I.build.full).git_blob==="1331e4ae87ed614ebe799c308d573420ec1540af"&&eq(target.audit,prior.audit));
 ck("imported audit unchanged",H.pin(I.build.imported).git_blob==="4cdee8f27416abe62ed0891153cd179f46451558"&&eq(target.imported_audit,prior.imported_audit));
 ck("measured failure exact",H.pin(I.compile_log).git_blob==="2d81e4ced888ad06bc56663863672ebd3c1a033d"&&["68:29: error: unknown identifier 'emitted'","161:6: error: omega","367:20: error: omega","370:24: error: omega"].every(x=>I.compile_log.includes(x)));
 ck("measured original run",outcome.run===53039924746&&outcome.job===164236622218&&H.pin(I.outcome).git_blob==="f66278dffd990e214c937486aa370c378b9b4c49");
 ck("consumption exact",H.pin(I.consumption).git_blob==="a527d3a27119d00fde5b94ff9dc563a7d7575253"&&enter.source===H.pin(old).git_blob&&enter.automatic_reentry_allowed===false);
 ck("failed completion exact",H.pin(I.completion).git_blob==="fa5b74eeef444844f5d152eda0a204a118125139"&&done.source===enter.source&&done.accepted===false&&done.actual_stages===1&&done.not_run_stages.length===3&&done.provider_executions===0);
 ck("failed print is not accepted",I.compile_log.includes("sorryAx")&&delta.original_source_status==="CONSUMED_COMPILE_FAILED_NO_ACCEPTED_OBJECT");
 let forward=old;for(const e of delta.exact_edits){ck("unique before "+e.finding,forward.split(e.old).length===2);forward=forward.replace(e.old,e.new);}
 ck("whole forward exact",forward===s);
 let inverse=s;for(const e of [...delta.exact_edits].reverse()){ck("unique after "+e.finding,inverse.split(e.new).length===2);inverse=inverse.replace(e.new,e.old);}
 ck("whole inverse exact",inverse===old&&delta.exact_edits.length===4);
 function definition(text){return text.slice(text.indexOf("def G47PairedHistoryAt"),text.indexOf("\ntheorem actual_g47_paired_history"));}
 ck("whole39-field predicate unchanged",definition(s)===definition(old));
 function header(text,name){const at=text.indexOf("theorem "+name+"\n");if(at<0)throw Error(name);return text.slice(at,text.indexOf(" := by",at));}
 for(const name of ["flat_sixteen_state","flat_two_eleven_state","growing_seven_state","growing_after_seven_state","next_output_at_least_three","actual_g47_paired_history","actual_g47_paired_successor"])ck("unchanged header "+name,header(s,name)===header(old,name));
 ck("all public contracts unchanged",["contracts","query_names","theorem_endpoints","definition_endpoints"].every(k=>eq(target[k],prior[k])));
 ck("two intended rewrites",s.includes("· rw [two] at emitted\n    rcases bitCases")&&s.includes("· rw [eleven] at emitted\n    rcases bitCases"));
 const flat=s.slice(s.indexOf("private theorem flat_two_eleven_state"),s.indexOf("private theorem growing_seven_state"));
 ck("ambiguous subst removed",!flat.includes("subst out")&&(flat.match(/at reflected emitted/g)||[]).length===4);
 ck("two explicit remainder normalizations",s.includes("have lowMod : z%10=z := Nat.mod_eq_of_lt (by omega)")&&s.includes("have nextMod : (2+k)%10=2+k := Nat.mod_eq_of_lt (by omega)")&&s.includes("rw [lowMod,nextMod] at emittedR"));
 ck("carry7 definition normalized",s.includes("change (columnSum j J 6+carry (columnSum j J) 6)/10=0\n      rw [six]")&&s.includes("change (columnSum j J 6+carry (columnSum j J) 6)/10=1\n      rw [fifteen]"));
 ck("no source proof escapes",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s)&&!/#eval|decide \+kernel/.test(s));
 ck("source queries unchanged",eq(s.match(/^#print axioms .+$/gm),old.match(/^#print axioms .+$/gm)));
 ck("exact3/0/6/3 events",eq(p.ordered_native_events,[3,0,6,3])&&(s.match(/^#print axioms /gm)||[]).length===3&&(I.build.imported.match(/^#check |^#print axioms /gm)||[]).length===6&&(I.build.full.match(/^#print axioms /gm)||[]).length===3);
 ck("whole plan reproduced",eq(new Function(I.builder)()(I.build,H),p));
 for(const [m,r]of Object.entries(basis.providers))ck("literal qualified "+m,eq(p.providers[m],r));
 ck("target source-only delta",eq(Object.keys(target).filter(k=>!eq(target[k],prior[k])),["source"]));
 ck("consumed old source unselected",Object.values(p.providers).every(r=>r.source.git_blob!==H.pin(old).git_blob)&&target.source.git_blob===H.pin(s).git_blob);
 const rows={...p.providers,[module]:target},order=new Map(p.topological_order.map((m,i)=>[m,i]));
 ck("literal graph and topology",Object.entries(rows).every(([m,r])=>eq(p.graph[m],r.imports)&&r.imports.every(d=>!rows[d]||order.get(d)<order.get(m))));
 ck("87qualified0pending88nodes",p.provider_count===87&&p.pending_provider_count===0&&Object.keys(p.pending_providers).length===0&&p.node_count===88&&p.reachable_node_count===88&&Object.keys(rows).length===88);
 ck("152 project edges",p.project_import_edges===152&&Object.values(p.graph).reduce((n,ds)=>n+ds.filter(d=>rows[d]).length,0)===152);
 ck("consumed failure preserved",eq(p.measured_failure,delta)&&p.measured_failure.original_consumption.git_blob===H.pin(I.consumption).git_blob);
 ck("new source unentered",delta.new_source_status==="UNENTERED_SOURCE_ONLY_UNCOMPILED"&&target.object===null&&p.status==="SOURCE_ONLY_UNCOMPILED");
 return{schema:"P196_G47_HISTORY_MEASURED_REPAIR_RESULT_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_DELTA_ONLY":"FINDING",checks:checks.length,failed:checks.filter(x=>!x.pass),comparisons:checks,native_calls:0,provider_replays:0,inverse_calls:0,original_log_requests:0};
};
