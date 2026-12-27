function verifyRemainingFiveActualIndependent(I,U) {
  const checks=[], req=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const auth=(x,label)=>{U.assertIdentity(id(x.body),x.record,label);checks.push(label);};
  req(I.schema==="p196-remaining5-actual-independent-input-v1","Dedicated immutable source-data review input");
  auth(I.author_input,"Whole author input authenticated");
  auth(I.author_index,"Whole historical author index authenticated");
  auth(I.author_checker,"Author checker authenticated, not rerun here");
  auth(I.author_checks,"Saved author126 result authenticated");
  const A=JSON.parse(I.author_input.body), AI=JSON.parse(I.author_index.body);
  const B=A.inverse, D=B.whole_donor_bodies, F=Object.fromEntries(B.files.map(x=>[x.path.split("/").pop(),x]));
  req(B.files.length===3,"Exactly three actual-verifier/template/contract creations");
  for(const f of B.files){
    req(f.creation===true&&f.before.body==="","Explicit empty creation origin: "+f.path);
    auth(f.before,"Whole creation origin: "+f.path);auth(f.after,"Whole created body: "+f.path);
  }
  const old=F["verify-remaining5-actual.js"].after.body;
  const T=JSON.parse(F["ActualInput.NULL.json"].after.body), C=JSON.parse(F["OutputContract.json"].after.body);
  const S=JSON.parse(D.component_scope.body), M=JSON.parse(D.supplier_manifest.body);
  for(const [k,x]of Object.entries(D))auth(x,"Complete immutable producer/interface donor: "+k);
  req(D.component_controller.record.computed_git_blob==="e0e2726211c0956b150783fb0be7c4f4be921af5","Literal remaining5 producer selected");
  req(D.component_scope.record.computed_git_blob==="0443ff1f0d43c83211cfbd82ba036d055be08e51","Literal remaining5 scope selected");
  req(AI.component_independent_index==="3964d4e9d33f9cfd56f819e147e5f95fb106566f","Existing component peer reused without invocation");
  req(D.engine.record.computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","Exact executed native engine reused");
  req(D.accepted_first_helper.record.computed_git_blob==="b1c0a13401cd131a495f0d29c31db9508270fd57","Corrected accepted340 helper selected");
  req(!Object.values(D).some(x=>x.record.computed_git_blob==="0d9a0ff7551aa0f9a9ee04c40e268d298070bb07"),"N4 actual verifier is outside this construction");
  req(I.author_reproduction.entry==="verifyRemainingFiveActualSource"&&I.author_reproduction.invocations===1&&I.author_reproduction.exact===true,"Author126 reproduced exactly once before this review");
  req(JSON.parse(I.author_checks.body).check_count===126&&I.author_reproduction.result_record.computed_git_blob===I.author_checks.record.computed_git_blob,"Exact saved126 result, no old suites repeated");
  req(AI.current_actual_invocations===0&&AI.current_synthetic_fixtures===0,"Source packet claims no actual or synthetic current fixture");
  req(Object.keys(T.external_expected).length===19&&Object.values(T.external_expected).every(v=>v===null),"All nineteen current external authority fields remain NULL");
  req(Object.keys(T.raw_files).length===0&&Object.values(C.future).every(v=>v===null),"No current original or result fabricated");
  req(T.fixed_scope.body===D.component_scope.body&&T.fixed_supplier_manifest.body===D.supplier_manifest.body,"Whole fixed producer scope and supplier manifest preserved in template");
  const arities=S.targets.flatMap(r=>r.full_statements.map(x=>x.explicit_arguments));
  req(S.targets.length===5&&eq(arities,[18,18,0,6,18,18,18])&&arities.reduce((a,b)=>a+b,0)===96,"Five modules, seven full endpoints including nullary certificate, ninety-six arguments");
  req(eq(S.targets.map(r=>r.source_axiom_endpoints),S.targets.map(r=>r.endpoints)),"Every frozen source axiom query set equals its full imported endpoint set");
  req(S.targets.every(r=>r.module!==S.accepted340.module),"Accepted first module excluded from all fresh targets");
  const stages=[];for(let i=0;i<5;i++)for(let k=0;k<3;k++)stages.push({name:String(i*3+k+1).padStart(2,"0")+"-"+["compile","replay","audit"][k],kind:["compile","replay","audit"][k],target:S.targets[i]});
  req(eq(C.stages.map(x=>({name:x.name,kind:x.kind,module:x.module})),stages.map(x=>({name:x.name,kind:x.kind,module:x.target.module}))),"Fifteen stages follow exact five-target compile/replay/audit order");
  const members=[];
  for(const n of ["compiler-before-native",...stages.map(x=>x.name),"compiler-after-native"]){
    for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+t);
    if(n.startsWith("compiler-"))members.push(n+".json");
    else members.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
  }
  members.push("compact25-validation.json","accepted28-validation.json","accepted29-prefix340-validation.json","fifteen-audit-print-observations.json","original18-remaining5-acceptance.json","attempt-result.json");
  req(members.length===106&&new Set(members).size===106&&eq(members,C.raw_native_success.members),"Exact native export map: ten compiler originals, ninety stage originals, six extras");
  req(C.host_bindings.outside_native106===true&&eq(C.host_bindings.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"]),"Two complete binding originals remain separately required");
  req(C.host_bindings.prefix==="REMAINING5_HOST_BINDING"&&C.host_bindings.raw_host_binding_schema.includes("selected future host"),"Host export namespace is explicit, future host schema not invented");
  req(Object.keys(T.historical_accepted340_originals).length===7,"Seven actual340 originals kept distinct from current106");
  const tagged=[],plain=[];
  for(const [k,x]of Object.entries(T.historical_accepted340_originals)){
    auth(x,"Historical actual340 original bytes: "+k);
    const hp=S.accepted340.originals[k];U.assertIdentity(x.record,{bytes:hp.bytes,sha256:hp.sha256,computed_git_blob:hp.computed_git_blob??hp.git_blob},"Historical pin "+k);
    if(k==="root"||k==="peer"){
      const parsed=JSON.parse(x.body);
      req(x.body.includes(U.NUMBER_TAG)&&parsed.status.length>0,"Already-tagged authored authority wrapper: "+k);
      let rejected=false;try{U.parseLosslessJSON(x.body);}catch(e){rejected=String(e.message).includes("reserved lossless number tag");}
      req(rejected,"Original shared parser rejects the pinned already-tagged wrapper: "+k);tagged.push(k);
    }else{
      const parsed=U.parseLosslessJSON(x.body);
      req(parsed.number_tokens.length>0,"Lossless original native parser retains numeric tokens: "+k);plain.push(k);
    }
  }
  req(eq(tagged,["root","peer"])&&eq(plain,["attempt","failed_process","compile","replay","audit"]),"Parser distinction is exactly two authored reports versus five raw native originals");
  const producer=D.component_controller.body,engine=D.engine.body,helper=D.accepted_first_helper.body,supplier=D.supplier_helper.body;
  req(producer.includes('for kind in ("compile", "replay", "audit")')&&producer.includes('self.stage(number, kind, row, "NEW_SOURCE")'),"Literal native stage producer is current NEW_SOURCE only");
  req(producer.includes('len(self.accepted) == 5 and len(self.objects) == 34 and len(final) == 89')&&producer.includes('len(self.stage_records) == 15'),"Literal native success scope is five/34/89/fifteen");
  req(producer.includes('self.export("process", "compiler-" + phase)')&&producer.includes('self.export("stage", name)'),"Process and full stage originals are exported by literal producer");
  for(const p of members.slice(-6))req(producer.includes('"'+p+'"'),"Literal extra native original exists: "+p);
  req(helper.includes('size = r["bytes"] if "bytes" in r else r["size"]')&&helper.includes('r["bytes"] != r["size"]'),"Historical projection accepts actual bytes-or-size and rejects conflicting dual counts");
  req(helper.includes('Decimal("220.072965109")')&&helper.includes('Decimal("201.831761")')&&helper.includes('ROUND_CEILING'),"Actual340 cumulative decimal evidence and upward prior debit remain literal");
  req(eq(S.retry_budget.aggregate_debit,{wall_seconds:221,cpu_seconds:202})&&eq(S.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200}),"Exact prior221/202 and current cumulative1200 ceilings");
  req(S.retry_budget.prior_cpu_is_measured===false&&S.retry_budget.original329_doublecounted===false&&S.retry_budget.accepted_prefix_cost_refunded===false,"No invented prior CPU, original329 double charge, or prefix refund");
  req(producer.includes('wall -= debit["wall_seconds"]')&&producer.includes('cpu -= debit["cpu_seconds"]')&&producer.includes('return wall, cpu'),"Both native remaining-resource paths subtract the preserved debit");
  req(C.current_available_group_budget.wall_seconds===979&&C.current_available_group_budget.cpu_seconds===998,"Available current native budget is exactly979 wall/998 CPU");
  req(eq(C.retry_budget,S.retry_budget)&&eq(C.retry_history,S.retry_history),"Contract keeps complete original retry history and budget objects");
  req(eq(S.merged_parent_context,M.merged_parent_context)&&Object.keys(S.parent_context).length===60&&Object.keys(M.merged_parent_context).length===71&&Object.keys(S.accepted340.restored_context).length===74,"Authenticated restoration context sizes are60,71,74");
  req(supplier.includes('current_compile": False')&&supplier.includes('current_replay": False')&&supplier.includes('current_audit": False'),"Existing supplier restore adds no native replay or proof credit");
  req(helper.includes('"historical_epoch_relabelled": False')&&helper.includes('"accepted_prefix_compiles": 0')&&helper.includes('"accepted_prefix_replays": 0')&&helper.includes('"accepted_prefix_audits": 0'),"Accepted first-module restoration keeps historical epoch and zero reruns");
  req(producer.includes('len(self.context_snapshot()) == 84')&&producer.includes('"retained_parent_context_files": 74')&&producer.includes('"final_context_files": 89'),"Native installation adds ten texts, then five new objects, preserving29/74");
  req(engine.includes('"context_before": before, "context_after": after')&&engine.includes('"process": process_receipt')&&engine.includes('process_receipt = None')&&engine.includes('after = None'),"Real stage constructor preserves NULL process/context after certain failures");
  req(engine.includes('stdout + b"\\n" + stderr')&&producer.includes('"parser_input_identity": g.byte_identity(raw)'),"Exact stdout-newline-stderr parser-input identity");
  req(producer.includes('g.observed_axioms = exact_twice')&&producer.includes('finally:\n            g.observed_axioms = original_parser'),"Only exact Fifteen audit temporarily adapts duplicate observation parser");
  req(C.fifteen.stage==="06-audit"&&C.fifteen.source_compile_stage==="04-compile"&&C.fifteen.observations===2&&C.fifteen.full_endpoints===1,"Fifteen duplicate belongs only to04compile/06audit and one full endpoint");
  req(S.duplicate_audit_observation.audit.git_blob==="90d65c0bd47f92809fb9728685ebb9eb2635a013"&&S.duplicate_audit_observation.occurrences===2,"Frozen original Fifteen execution audit stays exact");
  auth(I.selected_verifier,"Complete selected actual-verifier source");
  const s=I.selected_verifier.body;
  req(s.includes('const availableGroupWall=979,availableGroupCPU=998')&&s.includes('a===debit+b'),"Actual verifier matches conservative budget and Python binary64 debit arithmetic");
  req(s.includes('same(prefixValidation.current_carrier,boundFirst')&&s.includes('same(prefixValidation.original_execution,old340.execution'),"Restored physical location is separate from historical execution provenance");
  req(s.includes('same(initial[p],parentEpoch[p]')&&s.includes('same(after[p],epoch[p]')&&s.includes('same(r.context_before,epoch'),"All complete restored/native epochs are compared losslessly in sequence");
  req(s.includes('source_commit!==prior.execution.source_commit')&&s.includes('run_id!==prior.execution.run_id'),"New original execution cannot alias failed340");
  req(s.includes('keys(binding,Object.keys(root)')&&s.includes('["input_root","runtime_root","whole_current_carrier_custody"].includes(k)'),"Only exact materialized binding path substitutions are allowed");
  req(s.includes('name==="06-audit"&&found.length===2')&&s.includes('found[0].list,found[1].list')&&s.includes('record.parser_input_identity'),"Two complete identical Fifteen lists and original parser bytes are checked");
  req(s.includes('found.length===expected.length')&&s.includes('Original unique axiom observation outside06-audit'),"Every other source/imported audit keeps exact unique endpoint observations");
  req(s.includes('new Set(x.list).size===x.list.length')&&s.includes('scope.allowed_axioms.includes(v)'),"No repeated or unapproved axiom observations");
  req(s.includes('same(stages[String(sr.number-2).padStart(2,"0")+"-compile"].observed_axioms,r.observed_axioms'),"Complete source and imported audit axiom maps must agree");
  req(s.includes('if(e.terminal_outcome==="SUCCESS")require(missingSuccess.length===0')&&s.includes('if(e.terminal_outcome==="FAILURE")'),"Partial original maps cannot enter the full-success branch");
  req(s.includes('OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION')&&s.includes('diagnostic_accepted_fresh_modules:attempt.accepted_fresh_modules'),"Partial failures remain diagnostic without automatic new admission");
  req(s.includes('ns.every(n=>stages[n]&&stages[n].status==="PASS")'),"Any reported completed-prefix module must have its own actual full triple");
  req(s.includes('MATCHED_REMAINING5_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION')&&s.includes('full_host_or_archive_admission:false'),"Native receipt match remains separate from host/archive admission");
  req(s.includes('binary_payloads_acquired_or_authenticated_by_this_verifier:false')&&s.includes('host_custody_or_archive_authenticated_by_this_verifier:false'),"Verifier does not claim artifact binary acquisition");
  req(s.includes('new Uint8Array(p.bytes)')&&s.includes('offset===p.bytes')&&s.includes('U.decodeCanonicalBase64')&&s.includes('U.assertIdentity(U.rawIdentity(bytes),p'),"Complete bounded canonical raw transport, no missing stream synthesis");
  req(s.includes('U.parseLosslessJSON')&&s.includes('U.equalLosslessValues')&&s.includes('original_numeric_tokens_rounded_or_reserialized:false'),"Actual raw numeric tokens and full fingerprint epochs remain lossless");
  req(Function(s+";return typeof verifyOriginal18RemainingFiveActual;")()==="function","Selected JavaScript constructs; actual verifier is not invoked");
  req(!/\b(?:fetch|XMLHttpRequest|exec_command|spawn_agent)\s*\(/.test(s)&&!s.includes("tools.")&&!s.includes("process.env"),"Source is local data processing only");
  auth(I.parser_amendment,"Whole parser-only successor inverse authenticated");
  const P=JSON.parse(I.parser_amendment.body);
  req(I.selected_verifier.record.computed_git_blob==="3d32219b7e1bb1f535627e1ec3695b259409baa0"&&I.selected_verifier.record.bytes===52843,"Exact selected corrected actual verifier");
  req(P.pair_count===1&&P.stage_count===1&&P.position_count===1&&P.stages.length===1,"Exactly one whole pair and one positioned correction");
  auth(P.source_pair.before,"Whole original actual verifier retained");auth(P.source_pair.after,"Whole corrected actual verifier retained");
  req(P.source_pair.before.body===old&&P.source_pair.after.body===s,"Both entire source bodies agree with the original and selected pins");
  const d=P.stages[0];
  const expectedOld='    historical[name]=hashText(item.body,item.record,"Historical340 "+name).value;';
  const expectedNew='    if(name==="root"||name==="peer"){\n      require(typeof item.body==="string","Missing pinned authored Historical340 "+name);\n      U.assertIdentity(U.rawIdentity(U.utf8Encode(item.body,U.LIMITS.logical_record_bytes)),pin(item.record),"Historical340 "+name);\n      historical[name]=JSON.parse(item.body);\n    } else {\n      historical[name]=hashText(item.body,item.record,"Historical340 "+name).value;\n    }';
  req(d.offset_units==="UTF16"&&d.offset===7140&&d.before===expectedOld&&d.after===expectedNew,"Exact bounded root-or-peer parser branch, full raw byte authentication retained");
  req(old.slice(d.offset,d.offset+d.before.length)===d.before&&old.slice(0,d.offset)+d.after+old.slice(d.offset+d.before.length)===s,"Complete forward correction reconstructs selected bytes");
  req(s.slice(d.offset,d.offset+d.after.length)===d.after&&s.slice(0,d.offset)+d.before+s.slice(d.offset+d.after.length)===old,"Complete inverse reconstructs original bytes");
  req(P.old_author_index.body===I.author_index.body&&eq(P.old_author_index.record,I.author_index.record),"Original author index remains whole and unchanged");
  req(eq(P.unchanged.template,F["ActualInput.NULL.json"].after.record)&&eq(P.unchanged.contract,F["OutputContract.json"].after.record),"Template and full output contract remain literal");
  req(P.actual_verifier_invocations===0&&P.synthetic_current_fixtures===0&&P.provider_requests===0&&P.native_execution===0&&P.ref_mutations===0,"Successor makes no actual or synthetic execution claim");
  return {schema:"p196-remaining5-actual-independent-checks-v1",status:"PASS_SOURCE_ONLY_CORRECTED_PARSER_AND_LITERAL_PRODUCER",checks,check_count:checks.length,selected_verifier:I.selected_verifier.record,parser_only_inverse:I.parser_amendment.record,corrected_finding:"Two exact pinned authored authority wrappers use JSON.parse after full byte authentication; all five historical native originals and all current native parsing stay lossless.",template:F["ActualInput.NULL.json"].after.record,contract:F["OutputContract.json"].after.record,author126_reproduction:I.author_reproduction,scope:{modules:5,endpoints:7,args:96,stages:15,native_originals:106,separate_binding_originals:2,current_external_null_fields:19},operations:{actual_verifier_calls:0,synthetic_fixtures:0,old_suites:0,provider:0,native:0,refs:0}};
}
