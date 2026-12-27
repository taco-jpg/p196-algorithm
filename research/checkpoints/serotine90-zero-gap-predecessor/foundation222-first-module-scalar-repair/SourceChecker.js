function checkFoundation222ScalarRepairSource(I,U) {
 "use strict";
 const checks=[],fail=s=>{throw Error("Foundation222 scalar source: "+s);};
 const req=(p,s)=>{checks.push({name:s,pass:Boolean(p)});if(!p)fail(s);};
 const id=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
 const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const wrap=(w,n)=>{req(w&&typeof w.body==="string","complete body "+n);req(eq(id(w.body),w.record),"whole identity "+n);return w.body;};
 const parse=b=>U.parseLosslessJSON(b).value;
 const compact=s=>s.replace(/\s+/g,"");
 const decls=s=>[...s.matchAll(/^(private\s+)?(?:theorem|def)\s+([A-Za-z0-9_]+)/gm)];
 const block=(s,name)=>{const ds=decls(s),j=ds.findIndex(x=>x[2]===name);if(j<0)fail("missing declaration "+name);return s.slice(ds[j].index,j+1<ds.length?ds[j+1].index:s.length).trimEnd();};
 req(I.schema==="p196-root179-foundation222-first-module-scalar-repair-source-input-v1","input schema");
 const before=wrap(I.original_source,"original source"),after=wrap(I.selected_source,"selected source"),audit=wrap(I.audit,"unchanged full audit");
 const donor=wrap(I.accepted_scalar_donor,"accepted scalar donor"),donorActual=parse(wrap(I.accepted_donor_actual,"accepted donor actual"));
 const candidate=JSON.parse(wrap(I.authoritative_candidate,"authoritative unchanged source proposal"));
 const inv=JSON.parse(wrap(I.complete_inverse,"complete inverse"));
 wrap(I.construction,"literal construction source");wrap(I.utility,"byte utility");
 req(I.original_source.record.computed_git_blob==="9c9eb2c4689b0c3916bdcf39cc98902b18cedb32","exact failed source");
 req(I.accepted_scalar_donor.record.computed_git_blob==="2fb40a23f1812868accfac2f7af4dd9a6e1742ce","exact accepted proof technique donor");
 req(donorActual.status==="PASS"&&donorActual.source.git_blob===I.accepted_scalar_donor.record.computed_git_blob,"existing donor result source join only");
 req(I.audit.record.computed_git_blob==="e3c6045979757904645c60db3e75720879f7abd6","literal full7 audit");
 req(candidate.modules[0].source.raw===before&&candidate.modules[0].audit.raw===audit,"original proposal exact source/audit");
 const second=candidate.modules[1];
 req(second.source.git_blob===I.scope.unchanged_source&&second.audit.git_blob===I.scope.unchanged_audit,"other module remains unchanged");
 req(candidate.scope.fresh_modules===2&&candidate.scope.public_endpoints===9&&candidate.scope.explicit_arguments===222,"original two-module full222 scope");
 req(I.scope.affected_publics===7&&I.scope.affected_full_arguments===165,"affected one-module full165");
 const lines=(s,re)=>s.split("\n").filter(x=>re.test(x));
 req(JSON.stringify(lines(before,/^import /))===JSON.stringify(lines(after,/^import /)),"imports byte-exact");
 req(JSON.stringify(lines(before,/^set_option /))===JSON.stringify(lines(after,/^set_option /)),"options byte-exact, no limit increase");
 req(JSON.stringify(lines(before,/^#print axioms /))===JSON.stringify(lines(after,/^#print axioms /)),"all seven exact source queries");
 req(lines(after,/^import /).length===1&&lines(after,/^import /)[0]==="import P196.Foundations.LychrelDigitSums","Foundation-only import");
 req(!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(after)&&!/^\s*axiom\s/m.test(after),"no proof bypass declaration or tactic");
 req(decls(after).filter(x=>!x[1]).length===7,"exact public declaration count");
 const meta=JSON.parse(candidate.modules[0].metadata.raw);
 req(meta.endpoints.length===7&&meta.endpoints.reduce((n,e)=>n+e.arity,0)===165,"complete supplied endpoint metadata");
 const mappings=I.scalar_mappings;req(mappings.length===7,"seven exact scalar maps");
 for(let i=0;i<meta.endpoints.length;i++){
   const e=meta.endpoints[i],m=mappings[i];
   req(m.name===e.name&&m.arity===e.arity,"endpoint and full arity "+e.name);
   req(before.includes(e.header+":= by")&&after.includes(e.header+":= by")&&m.original_header===e.header,"full statement unchanged "+e.name);
   const proofStart=after.indexOf(e.header+":= by")+e.header.length+5;
   const proofEnd=after.indexOf("#print axioms "+e.name,proofStart);
   const proof=after.slice(proofStart,proofEnd);
   req(/^\n  \S/.test(proof),"public tactic indentation "+e.name);
   req(!/\bomega\b/.test(proof),"public arithmetic solver removed "+e.name);
   req(proof.includes("exact scalar_"+e.name),"explicit private scalar application "+e.name);
   req(audit.includes("exact "+meta.module+"."+e.name+" "+e.arguments.join(" ")),"unchanged full imported caller "+e.name);
   req(after.includes(m.core),"complete scalar core preserved "+e.name);
   req(!/\b(?:Admissible|carry|backCarry|nextColumns)\b/.test(m.core),"core has no function-valued arithmetic "+e.name);
   req(!/\b(?:N|L|i)\b/.test(m.core),"core has no hidden index parameter "+e.name);
   req(new Set(m.variables.map(x=>x.variable)).size===m.variables.length&&new Set(m.variables.map(x=>x.expression)).size===m.variables.length,"scalar map injective "+e.name);
   const restore=s=>{let r=s;for(const v of m.variables)r=r.replace(new RegExp("\\b"+v.variable+"\\b","g"),v.expression);return r;};
   req(compact(restore(m.scalar_tail))===compact(m.original_tail),"exact arithmetic tail restored by map "+e.name);
   for(const h of m.hypotheses)req(compact(restore(h.scalar_type))===compact(h.type),"complete scalar hypothesis map "+e.name+"/"+h.name);
   req(proof.includes(m.variables.map(v=>"("+v.expression+")").join(" ")),"all original scalar values supplied "+e.name);
   req(proof.includes(m.hypotheses.map(h=>h.call).join(" ")),"all exact hypothesis arguments supplied "+e.name);
 }
 req(lines(audit,/^example/).length===7&&lines(audit,/^#print axioms /).length===7,"audit has seven complete examples and queries");
 for(const n of I.helper_donor_names){
   const exact=block(donor,n);
   req(after.includes(exact),"accepted private helper body copied literally "+n);
 }
 req(after.includes("⟨hLow.1, hLow.2.1⟩ ⟨hBack.1, hBack.2.1, hBack.2.2.1⟩"),"nine-return passes exact existing premise projections");
 req(after.includes("private theorem scalar_future_indices")&&after.includes("private theorem scalar_corridor_indices"),"pure Nat index bounds explicit");
 const pool=new Map();
 for(const p of inv.source_pool){wrap(p,"inverse pool "+p.record.computed_git_blob);req(!pool.has(p.record.computed_git_blob),"unique inverse pool body");pool.set(p.record.computed_git_blob,p.body);}
 req(inv.source_pool.length===23&&inv.stages.length===22&&inv.position_count===22,"complete 23-body 22-stage inverse");
 let text=before;
 for(const [i,s] of inv.stages.entries()){
   req(eq(id(text),s.before_record)&&pool.get(s.before_record.computed_git_blob)===text,"inverse forward before "+i);
   for(const p of s.positions){req(text.slice(p.start_utf16,p.start_utf16+p.before_text.length)===p.before_text,"inverse exact before span "+i);text=text.slice(0,p.start_utf16)+p.after_text+text.slice(p.start_utf16+p.before_text.length);}
   req(eq(id(text),s.after_record)&&pool.get(s.after_record.computed_git_blob)===text,"inverse forward after "+i);
 }
 req(text===after,"inverse produces complete selected source");
 for(let i=inv.stages.length-1;i>=0;i--){
   const s=inv.stages[i];for(let j=s.positions.length-1;j>=0;j--){const p=s.positions[j];req(text.slice(p.start_utf16,p.start_utf16+p.after_text.length)===p.after_text,"inverse reverse span "+i);text=text.slice(0,p.start_utf16)+p.before_text+text.slice(p.start_utf16+p.after_text.length);}
   req(eq(id(text),s.before_record),"inverse reverse identity "+i);
 }
 req(text===before,"full exact inverse returns original failed source");
 req(inv.unchanged_audit.body===audit&&eq(inv.unchanged_audit.record,I.audit.record),"inverse preserves whole audit");
 const f={};for(const [k,w] of Object.entries(I.failure_originals))f[k]=parse(wrap(w,"genuine failure "+k));
 req(f.attempt.source_commit==="f23aaacaea6bde65cc1266ce43a97f7c4d557179"&&f.attempt.run_id===52184212153&&f.attempt.job_id===161368565967,"genuine current222 execution");
 req(f.attempt.last_started_stage==="01-compile"&&f.stage.status==="FAILED"&&f.process.name==="01-compile"&&f.started.name==="01-compile","first module compile failure only");
 req(f.process.timed_out===true&&f.process.returncode===-9,"genuine timeout and exit");
 const lex=x=>x&&x.source?x.source:String(x);
 req(lex(f.process.elapsed_seconds)==="1188.369112154"&&lex(f.process.aggregate_wall_seconds)==="1200.010028975","exact process cost lexemes");
 req(lex(f.attempt.native_costs.current_wall_seconds)==="1200.020063507"&&lex(f.attempt.native_costs.current_measured_child_cpu_seconds)==="1187.3366469999999","exact whole-attempt cost lexemes");
 req(Object.keys(f.attempt.accepted_fresh_modules).length===0&&Object.keys(f.attempt.present_fresh_objects).length===0,"no accepted fresh module or product");
 req(f.stage.context_after===null&&f.stage.process===null&&f.stage.observed_axioms===null,"failed stage NULL fields preserved");
 req(f.process.raw_streams_complete===false&&f.process.stdout.bytes===0&&f.process.stderr.bytes===0,"empty descriptors and incomplete stream qualification");
 req(f.stage.context_before["P196/Direct196Nongrowth/HighSeventeenThirdFuturePorts.lean"].git_blob===I.original_source.record.computed_git_blob,"failed stage source identity");
 req(f.stage.context_before["ImportedAudits/Foundation222_01.lean"].git_blob===I.audit.record.computed_git_blob,"failed stage unchanged audit identity");
 req(I.scope.original_costs.original_group_exhausted===true&&I.scope.original_costs.original_group_wall_cap===1200&&I.scope.original_costs.original_group_CPU_cap===1200,"old exhausted group not reset");
 req(I.scope.stalled_declaration===null&&I.scope.missing_stream_payloads_synthesized===false,"no unsupported failure location or missing stream reconstruction");
 req(I.scope.logical_failed_first_module_attempts===1&&I.scope.selected_repaired_source_native_attempts===0,"logical prior and selected-source prior distinct");
 req(I.scope.future_changed_proof_scope_authority===null&&I.scope.future_native_result===null&&I.scope.future_native_acceptance===null,"future execution remains unbound");
 req(I.current_work.source_only===true&&Object.entries(I.current_work).filter(([k])=>k!=="source_only").every(([,v])=>v===0),"source-only operation counters");
 return {schema:"p196-root179-foundation222-scalar-repair-source-checks-v1",status:"PASS_SOURCE_TEXT_MAPPING_AND_FULL_INVERSE_NOT_LEAN_ACCEPTANCE",selected_source:I.selected_source.record,original_source:I.original_source.record,audit:I.audit.record,arities:meta.endpoints.map(x=>x.arity),full_arguments:165,whole_original_arguments:222,checks,Lean_invocations:0,native_invocations:0,old_gate_invocations:0,future_changed_proof_scope_authority:null,qualification:"The checks authenticate literal source/data, public interfaces, scalar substitution boundaries, full reversible construction and original failure charges. They do not compile or certify the new Lean proof, locate the stalled original declaration, or measure performance.",check_count:checks.length};
}
