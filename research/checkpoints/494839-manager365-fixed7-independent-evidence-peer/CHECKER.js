// Static text and original-record comparisons only. Supply inputs from INPUTS.json and the exact canonical registry by its pin.
function managerAuditContracts(ctx){
 function uncomment(s){let out="",depth=0,line=false,quoted=false;for(let i=0;i<s.length;i++){const two=s.slice(i,i+2),c=s[i];if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}if(depth){if(two==="/-"){depth++;out+="  ";i++;}else if(two==="-/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}if(quoted){out+=c;if(c==="\\"){out+=s[++i]||"";}else if(c==='"')quoted=false;continue;}if(two==="/-"){depth=1;out+="  ";i++;}else if(two==="--"){line=true;out+="  ";i++;}else{out+=c;if(c==='"')quoted=true;}}return out;}
 function outer(s,start,needle){const stack=[];for(let i=start;i<s.length;i++){const c=s[i];if(!stack.length&&s.startsWith(needle,i))return i;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){if(!stack.length)throw Error("unbalanced interface");stack.pop();}}return -1;}
 function canon(s,ns){return (ns?uncomment(s).replaceAll(ns+".",""):uncomment(s)).replace(/\s+/g," ").trim();}
 function stripOuter(s){s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function binders(h){const colon=outer(h,0,":");if(colon<0)throw Error("missing result colon");const pre=h.slice(0,colon),names=[];let depth=0,start=-1;for(let i=0;i<pre.length;i++){if("({[".includes(pre[i])){if(depth===0)start=i;depth++;}else if(")}]".includes(pre[i])){depth--;if(depth===0){const group=pre.slice(start+1,i);const k=outer(group,0,":");if(k<0)throw Error("untyped group");names.push(...group.slice(0,k).trim().split(/\s+/));}}}return{names,pre:pre.trim(),result:h.slice(colon+1).trim()};}
 const checks=[],rows=[];function ck(id,ok,detail){checks.push({id,ok:!!ok,...(ok?{}:{detail})});}
 for(const t of ctx.targets){
  const s=uncomment(t.source_text),a=uncomment(t.audit_text),ns=t.module.replace(/^P196\./,"");
  const decls=[...s.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(theorem|def|abbrev)\s+([^\s(]+)/gm)].map(m=>({kind:m[1],name:m[2],start:m.index,after:m.index+m[0].length}));
  const dirs=[...s.matchAll(/^(?:#print|end\b|set_option\b|namespace\b|open\b)/gm)].map(m=>m.index);
  const examples=[...a.matchAll(/^example\b/gm)],queries=[...a.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
  ck(t.module+"/count",examples.length===t.audit.queries&&queries.length===t.audit.queries,{examples:examples.length,queries:queries.length});
  ck(t.module+"/only-import",canon([...a.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]).join("\n"),"")===t.module);
  let sum=0;
  for(let j=0;j<queries.length;j++){
   const q=queries[j],name=q.split(".").at(-1),d=decls.find(x=>x.name===name);ck(q+"/defined",!!d);if(!d)continue;
   const ds=outer(s,d.after,":="),as=outer(a,examples[j].index+7,":=");
   if(ds<0||as<0)throw Error("delimiter "+q);
   const sh=s.slice(d.after,ds).trim(),ah=a.slice(examples[j].index+7,as).trim(),sb=binders(sh),ab=binders(ah);
   sum+=ab.names.length;
   ck(q+"/binder-names",JSON.stringify(sb.names)===JSON.stringify(ab.names),{source:sb.names,audit:ab.names});
   ck(q+"/binder-types",canon(sb.pre,ns)===canon(ab.pre,ns),{source:sb.pre,audit:ab.pre});
   let exact;
   if(d.kind==="theorem"){exact=canon(sb.result,ns)===canon(ab.result,ns);ck(q+"/full-proposition",exact,{source:sb.result,audit:ab.result});}
   else{const end=Math.min(...decls.filter(x=>x.start>d.start).map(x=>x.start),...dirs.filter(x=>x>d.start),s.length);const body=s.slice(ds+2,end).trim();const eq=outer(ab.result,0,"↔");exact=eq>=0&&canon(stripOuter(ab.result.slice(eq+1)),ns)===canon(stripOuter(body),ns);ck(q+"/full-definition-body",exact,{source:body,audit:ab.result});ck(q+"/definition-lhs",eq>=0&&canon(ab.result.slice(0,eq),ns)===name+" "+sb.names.join(" "));}
   const after=a.slice(as+2,examples[j+1]?.index??a.length);if(d.kind==="theorem"){const call=after.replace(/^\s*by\b\s*/,"").match(/^[ \t]*(?:exact[ \t]+)?([A-Za-z0-9_.]+)[ \t]*([^\n]*)/m);const expected=q+" "+sb.names.join(" ");ck(q+"/explicit-full-call",!!call&&canon(call[1]+" "+call[2],ns)===canon(expected,ns),{call:call?.[0],expected});}
   rows.push({module:t.module,query:q,kind:d.kind,source_type:sh,audit_type:ah,arguments:ab.names,argument_count:ab.names.length});
  }
  ck(t.module+"/argument-total",sum===t.audit.explicit_arguments,{sum,expected:t.audit.explicit_arguments});
 }
 return{rows,checks,totals:{declarations:rows.length,explicit_arguments:rows.reduce((n,x)=>n+x.argument_count,0),checks:checks.length},findings:checks.filter(x=>!x.ok)};
}

function reviewManager365(c,H){
 const checks=[]; const authorities=[]; const auditRows=[];
 function ck(id,ok,detail){checks.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});}
 function eq(a,b){return H.equal(a,b);}
 function pin(a){return a&&{git_blob:a.git_blob,bytes:a.bytes,sha256:a.sha256};}
 function idEq(a,b){return !!a&&!!b&&eq(pin(a),pin(b));}
 function same(id,a,b){ck(id,idEq(a,b),{actual:pin(a),expected:pin(b)});}
 function textIdentity(id,raw,expected){same(id,H.textPin(raw),expected);}
 function parseAxioms(raw){const re=/'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])/g;let m,rows=[],rest=raw;while((m=re.exec(raw))!==null){rows.push({name:m[1],axioms:m[2]?m[2].split(",").map(x=>x.trim()).filter(Boolean):[]});}return {rows,rest:raw.replace(re,"").trim()};}
 const allowed=["propext","Quot.sound","Classical.choice"];
 const targets=c.evidence.targets,providers=c.evidence.providers,nodes=[...providers,...targets],byName=new Map(nodes.map(x=>[x.module,x]));
 const fragment=c.fragment.Direct196NongrowthCarryCores;
 ck("scope.seven",targets.length===7); ck("scope.twelve_providers",providers.length===12);
 ck("scope.nineteen_unique",byName.size===19&&nodes.length===19);
 const edges=nodes.flatMap(n=>n.imports.filter(i=>i.startsWith("P196.")).map(i=>({from:n.module,to:i})));
 ck("scope.twenty_project_edges",edges.length===20);
 const seen=new Set(),busy=new Set(),order=[],cycles=[],missing=[];
 function visit(m){if(busy.has(m)){cycles.push(m);return;}if(seen.has(m))return;const n=byName.get(m);if(!n){missing.push(m);return;}busy.add(m);n.imports.filter(i=>i.startsWith("P196.")).forEach(visit);busy.delete(m);seen.add(m);order.push(m);}
 targets.forEach(t=>visit(t.module));
 ck("closure.no_missing",missing.length===0,missing);ck("closure.no_cycles",cycles.length===0,cycles);ck("closure.all_nineteen",seen.size===19);
 ck("fragment.roots",eq(fragment.roots,targets.map(x=>x.module)));
 ck("fragment.modules",eq(fragment.modules,[...byName.keys()].sort()));
 const queries=c.target_contract_rows.map(x=>x.query);
 ck("contracts.forty_one",queries.length===41&&new Set(queries).size===41);
 ck("contracts.arguments_393",c.target_contract_rows.reduce((s,r)=>s+r.argument_count,0)===393);
 ck("fragment.endpoints",eq(fragment.endpoints,queries));
 ck("fragment.endpoint_modules",eq(fragment.endpoint_modules,Object.fromEntries(c.target_contract_rows.map(x=>[x.query,x.module]))));
 for(let i=0;i<targets.length;i++){
   const t=targets[i],d=c.target_contracts[i],log=c.target_logs[i];
   const a=i<3?c.admissions[0].object.targets[i]:i===3?c.admissions[1].object:i===4?c.admissions[2].object:c.admissions[3].object.targets[i-5];
   const ap=c.admissions[i<3?0:i===3?1:i===4?2:3].pin;
   same("target."+i+".source_bytes",H.textPin(d.source_text),t.source);
   same("target."+i+".audit_bytes",H.textPin(d.audit_text),t.audit);
   ck("target."+i+".admission_pin",t.local_admission===ap.git_blob);
   ck("target."+i+".module",a.module===t.module);
   same("target."+i+".admitted_source",a.source||a.selected_source,t.source);
   same("target."+i+".admitted_audit",a.audit||a.unchanged_full_audit,t.audit);
   same("target."+i+".admitted_object",a.object,t.object);
   const own=c.target_contract_rows.filter(x=>x.module===t.module);
   ck("target."+i+".full_contract_count",own.length===t.audit.queries);
   ck("target."+i+".full_argument_count",own.reduce((s,x)=>s+x.argument_count,0)===t.audit.explicit_arguments);
   const actual=parseAxioms(log.raw);
   textIdentity("target."+i+".log_whole",log.raw,log.pin);
   ck("target."+i+".log_complete_parse",actual.rest==="");
   ck("target."+i+".log_names_order",eq(actual.rows.map(x=>x.name),own.map(x=>x.query)));
   ck("target."+i+".log_standard_axioms",actual.rows.every(x=>x.axioms.every(y=>allowed.includes(y))));
   const annotated=a.axiom_audit?.actual_axioms||a.axioms?.observed||a.axioms?.actual_axioms||a.passed_gates?.allowed_axioms?.observed;
   ck("target."+i+".admission_axiom_map",annotated!==undefined&&eq(annotated,Object.fromEntries(actual.rows.map(x=>[x.name,x.axioms]))));
   auditRows.push(...actual.rows.map(x=>({...x,module:t.module,log:log.pin})));
   authorities.push({module:t.module,source:t.source,object:t.object,kind:"ORIGINAL_LOCAL_THREE_GATE_ADMISSION",admission:ap,full_audit:t.audit,original_audit_log:log.pin,canonical_adoption:"PENDING"});
 }
 const records=c.records;
 function stage(id,s){ck(id+".exit_zero",(s.returncode??s.exit_code)===0);ck(id+".passed",/PASS/.test(s.status||""));ck(id+".not_timeout",s.timed_out!==true);}
 function strict(id,s){stage(id,s);const a=s.command||s.argv||[];ck(id+".one_job",a.includes("-j1"));ck(id+".async_false",a.includes("-DElab.async=false"));ck(id+".warning_error",a.includes("-DwarningAsError=true"));ck(id+".auto_implicit_false",a.includes("-DautoImplicit=false"));}
 const raw=records.manager365_raw_cores_execution.object;
 ck("raw.first_two_count",raw.targets.length===2&&raw.stages.length===6);
 for(let i=0;i<2;i++){const t=targets[i];same("raw."+i+".source",raw.targets[i].source,t.source);same("raw."+i+".audit",raw.targets[i].audit,t.audit);same("raw."+i+".object",raw.targets[i].object,t.object);
 const ss=raw.stages.filter(s=>s.module===t.module);ck("raw."+i+".stages_three",ss.length===3);for(let j=0;j<ss.length;j++){stage("raw."+i+"."+j,ss[j]);if(ss[j].kind==="strict_compile")strict("raw."+i+".compile",ss[j]);if(/audit/.test(ss[j].kind))same("raw."+i+".audit_log",ss[j].log_identity,c.target_logs[i].pin);}}
 ck("raw.provider_compile_zero",raw.provider_compile===0);ck("raw.provider_replay_zero",raw.provider_replay===0);ck("raw.final_inputs_exact",raw.final_inputs_unchanged===true);
 const ic=records.manager365_index4_compile.object,ia=records.manager365_index4_audit.object,ir=records.manager365_index4_replay.object;
 same("index4.source",ic.source,targets[2].source);same("index4.audit",ic.audit,targets[2].audit);
 strict("index4.compile",ic.stages[0]);ck("index4.failed_initial_audit_preserved",ic.stages[1].returncode===1&&ic.stages[1].status==="FAILED");
 stage("index4.context_only_audit",ia);same("index4.same_emitted_object",ia.same_emitted_object,targets[2].object);same("index4.audit_log",ia.log_identity,c.target_logs[2].pin);
 ck("index4.no_repeat_compile",ia.compile_repeated===false);ck("index4.inputs_unchanged",ia.inputs_unchanged===true&&ia.preserved_unchanged===true);
 stage("index4.official_replay",ir);same("index4.replay_object_before",ir.object_before,targets[2].object);same("index4.replay_object_after",ir.object_after,targets[2].object);
 const ur=records.manager365_uniform_compile_audit.object;
 same("uniform.source",ur.source,targets[4].source);same("uniform.audit",ur.audit,targets[4].audit);same("uniform.object",ur.object.identity,targets[4].object);
 ck("uniform.two_stage",ur.stages.length===2);for(let j=0;j<ur.stages.length;j++){strict("uniform.stage."+j,ur.stages[j]);same("uniform.log."+j,ur.stages[j].log_identity,c.target_logs[4].pin);}
 for(const i of [3,5,6]){const a=i===3?c.admissions[1].object:c.admissions[3].object.targets[i-5];strict("target."+i+".compile",a.strict_compile);strict("target."+i+".audit_stage",a.full_imported_audit);same("target."+i+".audit_log_stage",a.full_imported_audit.log_identity,c.target_logs[i].pin);}
 for(const [i,n] of [[3,"manager365_downstream_replay"],[4,"manager365_uniform_replay"],[5,"manager365_coupled_replay"],[6,"manager365_family_replay"]]){
  const r=records[n].object;stage("replay."+i,r);same("replay."+i+".source",r.source,targets[i].source);same("replay."+i+".audit",r.audit,targets[i].audit);same("replay."+i+".object_before",r.object_before,targets[i].object);same("replay."+i+".object_after",r.object_after,targets[i].object);
  ck("replay."+i+".checker_unchanged",eq(r.checker,r.checker_after));ck("replay."+i+".inputs_unchanged",r.all_inputs_unchanged===true);ck("replay."+i+".no_compile_or_provider_replay",r.source_compile===0&&r.provider_compile===0&&r.provider_replay===0);
 }

 for(let j=0;j<5;j++){
  const i=j+7,p=providers[i],ad=c.provider_admissions[j],ac=c.provider_actuals[j],a=ac.object,d=ad.object;
  same("provider."+i+".authority_pin",ad.pin,p.acceptance.admission);
  same("provider."+i+".actual_pin",ac.pin,d.actual);
  same("provider."+i+".source",a.source,p.source);
  same("provider."+i+".admitted_source",d.source||d.selected?.source,p.source);
  same("provider."+i+".admitted_audit",d.audit||d.selected?.audit,a.audit);
  const obj=a.retained_products.filter(x=>x.path.endsWith(p.module.replace(/\./g,"/")+".olean"));
  ck("provider."+i+".one_retained_object",obj.length===1);same("provider."+i+".retained_object",obj[0],p.object);
  ck("provider."+i+".stage_kinds",eq(a.results.map(x=>x.kind),["compile","official_default_replay","full_imported_audit"]));
  for(let k=0;k<a.results.length;k++){
   const s=a.results[k];ck("provider."+i+"."+k+".passed",s.status==="PASS"&&s.exit_code===0);
   ck("provider."+i+"."+k+".no_limit_exception",s.limit_reason==null&&s.exception==null&&!s.kill_sent&&s.cleanup_error==null);
   same("provider."+i+"."+k+".input",s.input_identity,k===0?p.source:k===1?p.object:a.audit);
   textIdentity("provider."+i+"."+k+".stdout",s.stdout,s.stdout_identity);
   textIdentity("provider."+i+"."+k+".stderr",s.stderr,s.stderr_identity);
   ck("provider."+i+"."+k+".stderr_empty",s.stderr==="");
   if(k===0){same("provider."+i+".compile_output",s.output_products.find(x=>x.path.endsWith(".olean")),p.object);}
   if(k!==1){const ax=parseAxioms(s.stdout);ck("provider."+i+"."+k+".axiom_output_parse",ax.rest==="");ck("provider."+i+"."+k+".axiom_names",eq(ax.rows.map(x=>x.name),s.expected_endpoints));ck("provider."+i+"."+k+".axioms_standard",ax.rows.every(x=>x.axioms.every(y=>allowed.includes(y))));}
  }
  ck("provider."+i+".same_compile_audit_names",eq(a.results[0].expected_endpoints,a.results[2].expected_endpoints));
  ck("provider."+i+".same_compile_audit_reports",eq(a.results[0].axiom_reports,a.results[2].axiom_reports));
  authorities.push({module:p.module,source:p.source,object:p.object,kind:"ORIGINAL_SCOPED_PROVIDER_ADMISSION",admission:ad.pin,original_actual:ac.pin,canonical_adoption:"PENDING"});
 }
 same("foundation.custody_source",c.foundation_custody.object.source,providers[0].source);
 same("foundation.custody_object",c.foundation_custody.object.object,providers[0].object);
 ck("foundation.reuse_source_sha",c.foundation.object.source_sha256===providers[0].source.sha256);
 ck("foundation.reuse_object_sha",c.foundation.object.object_sha256===providers[0].object.sha256);
 ck("foundation.recovered_custody_scope",c.foundation_custody.object.status==="EXISTING_ACCEPTED_OBJECT_READBACK_EVIDENCE_CLOSED"&&c.foundation_custody.object.new_provider_invocations===0&&c.foundation_custody.object.canonical_registry_adoption===false);
 authorities.push({module:providers[0].module,source:providers[0].source,object:providers[0].object,kind:"PREVIOUSLY_ACCEPTED_FOUNDATION_REUSE",reuse_record:c.foundation.pin,custody_confirmation:c.foundation_custody.pin,original_accepted_report_sha256:c.foundation.object.accepted_report_sha256,scope:"Root supplied completed byte-custody review; no repeated decode."});
 for(let i=1;i<=6;i++){
  const p=providers[i],man=i<=2?c.r1_manifest:c.r33_manifest.object,row=man.modules.find(x=>x.module===p.module);
  ck("provider."+i+".manifest_row",!!row);
  ck("provider."+i+".source_sha",row?.source_sha256===p.source.sha256);
  ck("provider."+i+".source_bytes",row?.source_bytes===p.source.bytes);
  ck("provider."+i+".object_sha",row?.object_sha256===p.object.sha256);
  ck("provider."+i+".object_bytes",row?.object_bytes===p.object.bytes);
  const rr=p.acceptance.records.map(x=>Object.values(records).find(v=>v.pin.git_blob===x.identity.git_blob));
  ck("provider."+i+".three_original_records",rr.length===3&&rr.every(Boolean));
  for(let k=0;k<rr.length;k++){
   const r=rr[k];same("provider."+i+".record."+k,r?.pin,p.acceptance.records[k].identity);
   ck("provider."+i+".record."+k+".success",(r?.object.returncode??r?.object.exit_code)===0);
  }
  const comp=rr[0]?.object,rep=rr[1]?.object,aud=rr[2]?.object;
  if(comp?.source_sha256)ck("provider."+i+".compile_source",comp.source_sha256===p.source.sha256);
  if(comp?.object_sha256)ck("provider."+i+".compile_object",comp.object_sha256===p.object.sha256);
  if(comp?.object_sha256_after)ck("provider."+i+".compile_output",comp.object_sha256_after===p.object.sha256);
  ck("provider."+i+".replay_object", (rep?.object_sha256||rep?.object_sha256_before)===p.object.sha256);
  if(rep?.object_sha256_after)ck("provider."+i+".replay_output",rep.object_sha256_after===p.object.sha256);
  if(rep?.source_sha256)ck("provider."+i+".replay_source",rep.source_sha256===p.source.sha256&&rep.source_sha256_after===p.source.sha256);
  if(i>=3){
   ck("provider."+i+".selected_manifest_audits",Array.isArray(row.endpoints)&&row.endpoints.length>0);
   const auditMember=c.r33_members.find(x=>x.identity.git_blob==="3398d7e297147f0d5ffff74baaad6e370626e03b");
   const parsed=parseAxioms(auditMember.body);
   ck("provider."+i+".r33_endpoint_coverage",row.endpoints.every(n=>parsed.rows.some(x=>x.name===n)));
   ck("provider."+i+".r33_audit_standard",parsed.rows.every(x=>x.axioms.every(y=>allowed.includes(y))));
   ck("provider."+i+".r33_audit_log_hash",aud.log_sha256===auditMember.identity.sha256);
  }else{
   const ax=parseAxioms(aud.output);ck("provider."+i+".original_audit_standard",ax.rows.length>0&&ax.rows.every(x=>x.axioms.every(y=>allowed.includes(y))));
  }
  authorities.push({module:p.module,source:p.source,object:p.object,kind:"EXACT_ORIGINAL_COMPILE_OFFICIAL_REPLAY_IMPORTED_AUDIT",manifest:i<=2?{git_blob:"b74ee352b4cec95ae251c2c1c99b95441d175543"}:c.r33_manifest.pin,records:rr.map(x=>x.pin),canonical_adoption:"PENDING"});
 }
 for(const [i,m] of c.r33_members.entries())textIdentity("r33.text_member."+i,m.body,m.identity);
 const registry=c.current_registry.object;
 ck("baseline.registry_1073",Array.isArray(registry)&&registry.length===1073);
 const matches=nodes.map(n=>({module:n.module,rows:registry.filter(r=>r.module===n.module)}));
 ck("baseline.no_automatic_adoption",matches.every(x=>x.rows.length===0));
 ck("scope.no_invented_adoption",c.evidence.publication_gates.canonical_provider_intake==="PENDING_EXISTING_OWNER");
 ck("scope.original196_open",c.evidence.scope.original196==="OPEN");
 ck("authority.complete_nineteen",authorities.length===19&&new Set(authorities.map(x=>x.module)).size===19);
 return {schema:"P196_MANAGER365_ORIGINAL_RECORD_STATIC_COMPARISON_V1",scope:"Text and identity comparison only; no proof, provider, native, compiler, replay, binary decode or canonical composition execution.",checks,failures:checks.filter(x=>!x.ok),authorities,original_target_audit_rows:auditRows,graph:{nodes:nodes.map(n=>n.module),edges,topological_order:order},current_registry:{pin:c.current_registry.pin,count:registry.length,matching_rows:matches},totals:{checks:checks.length,targets:7,providers:12,authorities:authorities.length,full_audits:auditRows.length,explicit_arguments:393},canonical_disposition:"PENDING_ROOT_INTEGRATION_AND_COMPLETE_COMPOSITION_GATES"};
}
