function checkActualRepair(I,H) {
const base=(function checkSourceApi(A,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("own-count",A.own.length===A.counts.own);ck("called-count",A.called.length===A.counts.called);ck("whole-count",A.whole_sources.length===A.counts.whole_sources);ck("print-count",A.prints.length===A.counts.prints);
 ck("own-names-unique",new Set(A.own.map(r=>r.qualified_name)).size===A.own.length);
 for(const s of A.whole_sources){ck("source:"+s.module,eq(H.pin(s.source_text),s.pin));}
 for(const r of [...A.own,...A.called]){
  const s=A.whole_sources.find(s=>s.pin.git_blob===r.source.git_blob),a=r.span.byte_start??r.span.start_byte,b=r.span.byte_end??r.span.end_byte;
  ck("source-found:"+r.qualified_name,!!s);if(!s)continue;
  ck("full-span:"+r.qualified_name,H.sha256Bytes(H.utf8(s.source_text).slice(a,b))===r.full_pin.sha256);
  ck("full-identity:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
  ck("type-identity:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
  ck("body-identity:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
  ck("whole-decomposition:"+r.qualified_name,r.type+r.separator+r.body===r.full);
 }
 for(const p of A.prints){ck("print-own:"+p.name,A.own.some(r=>r.qualified_name===p.name&&r.module===p.module));ck("print-exact:"+p.name,A.whole_sources.find(s=>s.module===p.module).source_text.includes(p.command+"\n"));}
 for(const mod of new Set(A.own.map(r=>r.module))){
  const s=A.whole_sources.find(s=>s.module===mod);
  ck("no-holes:"+mod,!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s.source_text));
  ck("autoImplicit:"+mod,s.source_text.includes("set_option autoImplicit false"));
  ck("async:"+mod,s.source_text.includes("set_option Elab.async false"));
 }
 return{schema:"p196-terminal73-incoming-trap-source-api-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
})(I.api,H),checks=[...base.checks],ck=(id,p)=>checks.push({id,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const V=I.inverse,old=V.before.source_text,now=V.after.source_text,prints=I.api.prints;
ck("before-pin",eq(H.pin(old),V.before.pin));ck("after-pin",eq(H.pin(now),V.after.pin));
ck("exact-eight-declarations",I.api.own.length===8&&[...now.matchAll(/^(?:private )?(?:theorem|def)\s+/gm)].length===8);
ck("five-body-changes",V.body_changes.length===5);ck("three-whole-declarations-unchanged",V.unchanged_declarations.length===3);
for(const r of I.api.own){const o=I.old_records.find(x=>x.name===r.name);
 ck("preserved-type:"+r.name,!!o&&o.type===r.type);
 ck("preserved-visibility:"+r.name,!!o&&o.visibility===r.visibility);
 ck("preserved-name-kind:"+r.name,!!o&&o.qualified_name===r.qualified_name&&o.kind===r.kind);
 if(V.unchanged_declarations.includes(r.name))ck("preserved-whole:"+r.name,o.full===r.full);
}
const imports=s=>s.split("\n").filter(l=>l.startsWith("import "));
const options=s=>s.split("\n").filter(l=>l.startsWith("set_option "));
ck("imports-exact",eq(imports(old),imports(now)));ck("options-exact",eq(options(old),options(now)));
ck("print-order-exact",eq(old.match(/^#print axioms .+$/gm),now.match(/^#print axioms .+$/gm)));
ck("six-prints",prints.length===6);ck("no-extra-audits",(now.match(/^#print axioms /gm)||[]).length===6);
for(const p of prints){const r=I.api.own.find(x=>x.qualified_name===p.name);
 ck("inline-audit:"+p.name,now.slice(r.span.char_end).startsWith("\n\n"+p.command+"\n"));
 const m=V.audit_moves.find(x=>x.name===p.name);
 ck("old-audit-span:"+p.name,old.slice(m.before.char_start,m.before.char_end)===p.command);
 ck("new-audit-span:"+p.name,now.slice(m.after.char_start,m.after.char_end)===p.command);
}
let restored=now;
for(const p of prints)restored=restored.replace("\n\n"+p.command,"");
for(const c of V.body_changes){ck("inverse-current-occurrence:"+c.name,restored.split(c.after.full).length===2);restored=restored.replace(c.after.full,c.before.full);}
const ending="end "+V.before.namespace;
restored=restored.replace(ending,prints.map(p=>p.command).join("\n")+"\n"+ending);
ck("whole-inverse-exact",restored===old);ck("whole-inverse-pin",eq(H.pin(restored),V.before.pin));
let forward=old;
for(const c of V.body_changes){ck("forward-old-occurrence:"+c.name,forward.split(c.before.full).length===2);forward=forward.replace(c.before.full,c.after.full);}
for(const p of prints)forward=forward.replace(p.command+"\n","");
for(const p of prints){const r=I.api.own.find(x=>x.qualified_name===p.name);forward=forward.replace(r.full,r.full+"\n\n"+p.command);}
ck("whole-forward-exact",forward===now);
for(const c of V.body_changes){
 ck("body-type-bound:"+c.name,c.before.type===c.after.type);
 ck("old-body-pin:"+c.name,eq(H.pin(c.before.body),c.before.body_pin));
 ck("new-body-pin:"+c.name,eq(H.pin(c.after.body),c.after.body_pin));
}
ck("failure-source-bound",eq(I.failure.source,V.before.pin));
ck("failure-wall-limit",I.failure.termination==="WALL_LIMIT"&&I.failure.returncode===-9&&I.failure.elapsed_seconds>=1200);
ck("failure-sole-invocation",I.failure.compiler_invocations===1);
ck("failure-empty-output",I.failure.stdout.bytes===0&&I.failure.stderr.bytes===0);
ck("failure-no-audits-object",I.failure.printed_axioms.length===0&&I.failure.object===null&&I.failure.adoptable_object===false);
ck("failure-no-location-claim",V.diagnostic_qualification.includes("does not identify a declaration"));
ck("source-remains-not-invoked",V.after.native_status==="NOT_INVOKED");
const P=I.projection,B=I.prior_projection;
ck("one-subject",P.subjects.length===1&&P.subjects[0].module===V.after.module&&eq(P.subjects[0].source,V.after.pin));
ck("scope-1-31-32-6",eq(P.counts,{new:1,accepted_imports:31,total:32,prints:6}));
ck("thirty-prior-rows-exact",eq(P.accepted_rows.slice(0,30),B.accepted_rows));
ck("one-algebra-row-exact",eq(P.accepted_rows[30],I.accepted_algebra));
ck("algebra-source-pin",I.accepted_algebra.source.git_blob==="59bf5f2e007ea3785021365aca98f9ef288e16c7");
ck("algebra-restore-only",I.accepted_algebra.read_only===true&&I.accepted_algebra.qualification.includes("RESTORE_ONLY"));
ck("distinct-accepted-rows",new Set(P.accepted_rows.map(r=>r.module)).size===31);
ck("import-map-exact",eq(P.complete_import_map,B.complete_import_map));
ck("dependency-order-exact",eq(P.dependency_order,B.dependency_order));
const all=new Set([...P.accepted_rows.map(r=>r.module),...P.subjects.map(r=>r.module)]),done=new Set();
for(const mod of P.dependency_order){
 ck("dependency-module:"+mod,all.has(mod));
 for(const dep of P.complete_import_map[mod]||[])ck("dependency-before:"+mod+"->"+dep,dep==="Std"||done.has(dep));
 done.add(mod);
}
ck("all32-selected",done.size===32&&done.size===all.size);
ck("wall-limit-unchanged",P.limits.wall_seconds_per_source===1200);
ck("memory-limit-unchanged",P.limits.address_space_bytes===6442450944);
ck("heartbeats-unchanged",P.limits.maxHeartbeats===8000000&&now.includes("set_option maxHeartbeats 8000000"));
ck("no-held-source-selected",!P.dependency_order.some(m=>m.includes("Terminal73TwoCell")||m.includes("Terminal73ThreeCell")));
ck("stronger-followup-excluded",!P.dependency_order.some(m=>m.includes("SixElevenFourteen")));
ck("zero-invocations",P.qualifications.current_source_invocations===0&&P.qualifications.accepted_source_compiles===0);
ck("no-unaccepted-algebra-subject",P.subjects.every(s=>s.module!==I.accepted_algebra.module));
ck("pure-helper-clear-present",now.includes("clear hc hb hw hentry")&&now.includes("clear hc hb hw hx hentry"));
ck("eight-native-audit-type-context",I.api.own.every(r=>r.type===I.old_records.find(o=>o.name===r.name).type));
return {schema:"p196-terminal0-six-eleven-fifth-actual-repair-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,operations:{compiler_invocations:0,physical_predicate_calls:0,original_endpoint_requests:0,accepted_source_replays:0}};
}
