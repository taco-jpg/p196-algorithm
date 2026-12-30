function checkFull165SmallOpaqueScalarSource(I,U) {
  "use strict";
  const checks=[];
  function req(ok,id,details=null){checks.push({id,pass:!!ok,details});if(!ok)throw new Error("Source check failed: "+id);}
  const raw=s=>U.utf8Encode(s,U.LIMITS.logical_record_bytes);
  const rid=s=>U.rawIdentity(raw(s));
  const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  function whole(w,label){req(w&&typeof w.body==="string",label+".whole_body");const r=rid(w.body);req(eq(r,w.record),label+".whole_identity",r);return w.body;}
  req(I.schema==="p196-full165-small-opaque-scalar-source-input-v1","input.schema");
  const source=whole(I.selected.source,"selected.source");
  const audit=whole(I.selected.audit,"selected.audit");
  const old=whole(I.baseline.source,"baseline.scalar_source");
  const original=whole(I.baseline.original_source,"baseline.original_source");
  const metadata=JSON.parse(whole(I.baseline.endpoint_metadata,"baseline.metadata"));
  whole(I.baseline.prior_author_review,"baseline.prior_author_review");
  whole(I.utility,"utility");
  req(I.selected.source.record.computed_git_blob==="67bdac023460534466855a6cf030988378fa09f3","selected.exact_source");
  req(I.selected.audit.record.computed_git_blob==="e3c6045979757904645c60db3e75720879f7abd6","selected.exact_unchanged_audit");
  req(I.baseline.source.record.computed_git_blob==="36d21c64d6778cb9173d885b82df94279a1122ba","baseline.exact_failed_scalar_source");
  req(I.baseline.original_source.record.computed_git_blob==="9c9eb2c4689b0c3916bdcf39cc98902b18cedb32","baseline.exact_original_source");
  function decls(t) {
    const ds=[...t.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_']+)/gm)].map(m=>({private:!!m[1],kind:m[2],name:m[3],offset:m.index}));
    return ds.map((d,i)=>({...d,body:t.slice(d.offset,ds[i+1]?.offset??t.length)}));
  }
  const od=decls(old),nd=decls(source),originalDecls=decls(original),pub=nd.filter(d=>!d.private);
  req(new Set(nd.map(d=>d.name)).size===nd.length,"declarations.unique");
  req(pub.length===7&&I.scope.public_endpoints===7,"scope.seven_publics");
  req(I.scope.full_arguments===165&&JSON.stringify(I.scope.arities)==="[32,15,19,29,30,20,20]","scope.full165_arities");
  req(metadata.endpoints.length===7&&metadata.endpoints.reduce((n,e)=>n+e.arguments.length,0)===165,"metadata.full165_arguments");
  req(source.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums","imports.Foundation_only");
  req(source.slice(0,source.indexOf("private def ScalarColumn"))===old.slice(0,old.indexOf("private def ScalarColumn")),"prefix.imports_options_history_literal");
  const firstCoreOffset=old.indexOf("private theorem scalar_high_seventeen_third_future_ports");
  req(source.slice(0,firstCoreOffset)===old.slice(0,firstCoreOffset),"shared.carry_column_index_helpers_literal");
  const auditFlat=audit.replace(/\s+/g," ");
  for(let i=0;i<pub.length;i++){
    const d=pub[i],previous=od.find(x=>x.name===d.name),orig=originalDecls.find(x=>x.name===d.name),e=metadata.endpoints[i];
    req(!!previous&&previous.body===d.body,"public."+d.name+".whole_wrapper_literal");
    const header=d.body.slice(0,d.body.indexOf(":= by"));
    req(!!orig&&orig.body.slice(0,orig.body.indexOf(":= by"))===header,"public."+d.name+".original_header_literal");
    req(e.name===d.name&&e.arity===I.scope.arities[i]&&e.arguments.length===e.arity,"public."+d.name+".full_arity");
    const full=I.scope.module+"."+d.name;
    req(auditFlat.includes("exact "+full+" "+e.arguments.join(" ")),"audit."+d.name+".complete_application");
    req(audit.includes("#print axioms "+full),"audit."+d.name+".axiom_query");
    req(!/\bomega\b|\bunfold\b/.test(d.body),"public."+d.name+".no_wide_solver");
    const core="scalar_"+d.name,c=nd.find(x=>x.name===core),p=od.find(x=>x.name===core);
    req(!!c&&!!p&&c.body.slice(0,c.body.indexOf(":= by"))===p.body.slice(0,p.body.indexOf(":= by")),"core."+d.name+".signature_literal");
    req(!/\bomega\b|\bunfold\b/.test(c.body.slice(c.body.indexOf(":= by"))),"core."+d.name+".assembly_only");
  }
  req(!/^\s*(?:axiom|opaque|unsafe)\b/m.test(source)&&!/\bsorry\b|\badmit\b|\bnative_decide\b/.test(source),"proof.no_unproved_or_native_shortcuts");
  const fresh=nd.filter(d=>!od.some(o=>o.name===d.name)),helperRows=[];
  req(fresh.length===114,"helpers.exact114");
  for(const d of fresh){
    const boundary=d.body.indexOf(":= by"),head=d.body.slice(0,boundary),proof=d.body.slice(boundary);
    const natValues=[...head.matchAll(/\(([A-Za-z0-9_' ]+)\s*:\s*Nat\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
    const omega=(proof.match(/\bomega\b/g)||[]).length;
    req(d.private&&d.kind==="theorem"&&d.name.startsWith("small_"),"helper."+d.name+".opaque_private_theorem");
    req(natValues.length<=9&&(omega===0||natValues.length<=7),"helper."+d.name+".bounded_scalar_context",{nat_values:natValues.length,omega});
    req(!/\bunfold\b|\bScalarColumn\b|\bcarry\b|\bnextColumns\b|\bAdmissible\b/.test(d.body),"helper."+d.name+".isolated_scalar_interface");
    req(!/\b[a-zA-Z_][a-zA-Z_0-9']*\s*\*\s*[a-zA-Z_][a-zA-Z_0-9']*\b/.test(head),"helper."+d.name+".linear_multiplications");
    if(head.includes("%"))req((d.name==="small_future_s_exact"||d.name==="small_after_residue")&&natValues.length===1,"helper."+d.name+".single_value_residue_only");
    helperRows.push({name:d.name,nat_values:natValues.length,omega});
  }
  req(helperRows.filter(r=>r.omega===0).map(r=>r.name).sort().join("|")==="small_ae_4_ports|small_ae_5_ports","helpers.two_solver_free_port_assemblers");
  const columnRows=[];
  for(const row of I.new_fixed_columns){
    req([0,1].includes(row.l)&&[0,1].includes(row.r),"local_column."+row.l+"_"+row.r+"_"+row.y+".bit_inputs");
    const name="small_fixed_column_"+row.l+"_"+row.r+"_"+row.y,d=nd.find(x=>x.name===name);
    req(!!d&&d.body.includes("x="+row.x+" ∧ c="+row.c+" ∧ b="+row.b),"local_column."+name+".literal_claim");
    const solutions=[];
    for(let x=0;x<=10*row.r+9;x++)for(let c=0;c<=2;c++)for(let b=0;b<=1;b++)
      if(10*c<=x+row.l&&x+row.l<=10*c+9&&10*row.r<=x+b&&x+b<=10*row.r+9&&row.y+10*(c+row.r)===2*x+row.l+b)solutions.push({x,c,b});
    req(solutions.length===1&&solutions[0].x===row.x&&solutions[0].c===row.c&&solutions[0].b===row.b,"local_column."+name+".bounded_arithmetic_sanity");
    columnRows.push({name,solutions});
  }
  req(columnRows.length===24,"local_column.exact24");
  const inv=JSON.parse(whole(I.inverse,"complete_inverse"));
  req(inv.schema==="p196-full165-small-opaque-scalar-complete-source-inverse-v1"&&inv.pair_count===1&&inv.stage_count===10&&inv.position_count===10&&inv.body_count===11,"inverse.exact_shape");
  for(const [git,w] of Object.entries(inv.bodies)){whole(w,"inverse.body."+git);req(w.record.computed_git_blob===git,"inverse.body_key."+git);}
  req(eq(inv.before_record,I.baseline.source.record)&&eq(inv.after_record,I.selected.source.record),"inverse.exact_endpoints");
  req(inv.unchanged_audit.body===audit&&eq(inv.unchanged_audit.record,I.selected.audit.record),"inverse.literal_audit");
  function splice(a,at,del,ins){const out=new Uint8Array(a.length-del+ins.length);out.set(a.slice(0,at));out.set(ins,at);out.set(a.slice(at+del),at+ins.length);return out;}
  for(let i=0;i<inv.stages.length;i++){
    const s=inv.stages[i];req(s.stage===i+1&&s.spans.length===1,"inverse.stage."+s.stage+".order");
    req(i===0?eq(s.before_record,inv.before_record):eq(s.before_record,inv.stages[i-1].after_record),"inverse.stage."+s.stage+".chain");
    const a=raw(inv.bodies[s.before_record.computed_git_blob].body),b=raw(inv.bodies[s.after_record.computed_git_blob].body),p=s.spans[0];
    const del=U.decodeCanonicalBase64(p.before.canonical_base64),ins=U.decodeCanonicalBase64(p.after.canonical_base64);
    req(p.units==="utf8-bytes"&&Number.isSafeInteger(p.offset)&&p.offset>=0&&p.offset+del.length<=a.length,"inverse.stage."+s.stage+".bounded_position");
    req(eq(U.rawIdentity(del),p.before.record)&&eq(U.rawIdentity(ins),p.after.record),"inverse.stage."+s.stage+".span_identities");
    req(U.equalBytes(a.slice(p.offset,p.offset+del.length),del)&&U.equalBytes(splice(a,p.offset,del.length,ins),b),"inverse.stage."+s.stage+".forward");
    req(U.equalBytes(b.slice(p.offset,p.offset+ins.length),ins)&&U.equalBytes(splice(b,p.offset,ins.length,del),a),"inverse.stage."+s.stage+".reverse");
  }
  for(const [name,w] of Object.entries(I.failure_history.first_originals))whole(w,"history.original222."+name);
  const second=JSON.parse(whole(I.failure_history.second_actual,"history.second_actual"));
  const peer=JSON.parse(whole(I.failure_history.second_peer_receipt,"history.second_peer_receipt"));
  req(second.source?.git_blob==="36d21c64d6778cb9173d885b82df94279a1122ba"||second.results[0]?.input_identity?.git_blob==="36d21c64d6778cb9173d885b82df94279a1122ba","history.second_selected_source");
  req(second.results.length===1&&second.results[0].exit_code===-9&&second.results[0].limit_reason==="MODULE_ACTIVE_LIMIT"&&second.retained_products.length===0,"history.second_failed_only_compile");
  req(peer.verdict==="PASS_EXACT_FAILED_ATTEMPT_CUSTODY_NO_NATIVE_ADMISSION"&&peer.checks===188&&peer.failures===0,"history.peer_reused_without_replay");
  const first=I.failure_history.first_costs,secondCosts=I.failure_history.second_costs;
  req(first.aggregate_wall_lexeme==="1200.010028975"&&first.whole_attempt_wall_lexeme==="1200.020063507"&&first.whole_attempt_child_cpu_lexeme==="1187.3366469999999","history.original_cost_strings");
  req(secondCosts.active_seconds_lexeme==="179.84580438599914"&&secondCosts.cleanup_seconds_lexeme==="0.03295043700018141","history.second_cost_strings");
  function token(body,key){const m=body.match(new RegExp('"'+key+'"\\s*:\\s*(-?[0-9]+(?:\\.[0-9]+)?)'));return m?.[1];}
  req(token(I.failure_history.first_originals.process.body,"aggregate_wall_seconds")===first.aggregate_wall_lexeme&&token(I.failure_history.first_originals.attempt.body,"current_wall_seconds")===first.whole_attempt_wall_lexeme,"history.original_cost_lexemes_literal");
  req(token(I.failure_history.second_actual.body,"active_seconds")===secondCosts.active_seconds_lexeme&&token(I.failure_history.second_actual.body,"cleanup_seconds")===secondCosts.cleanup_seconds_lexeme,"history.second_cost_lexemes_literal");
  req(I.failure_history.stalled_declaration===null&&I.failure_history.charges_reset===false,"history.no_culprit_inference_or_charge_reset");
  req(I.future_changed_proof_authority===null&&I.future_native_result===null&&I.future_native_acceptance===null,"future.native_authority_unbound");
  req(Object.values(I.operation_counts).every(x=>x===0),"operations.no_native_or_old_gate");
  return {schema:"p196-full165-small-opaque-scalar-source-checks-v1",status:"PASS_SOURCE_ONLY_FULL165_SEVEN_CORE_LOCAL_SCALAR_CONSTRUCTION_UNCOMPILED",selected:I.selected.source.record,unchanged_audit:I.selected.audit.record,scope:I.scope,helper_contexts:helperRows,local_column_sanity:columnRows,inverse:{pairs:1,stages:10,positions:10,bodies:11},native_acceptance:false,operation_counts:I.operation_counts,checks,check_count:checks.length};
}
