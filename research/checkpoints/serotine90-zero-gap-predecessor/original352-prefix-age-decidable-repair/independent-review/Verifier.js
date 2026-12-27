function verifyPrefixAge352UnfoldRepair(input,U) {
 const checks=[];
 const check=(name,ok)=>{if(!ok)throw Error("PREFIX_AGE_REPAIR_CHECK_FAILED: "+name);checks.push({name,status:"PASS"});};
 const identity=raw=>U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));
 const eq=(a,b)=>U.equalLosslessValues(a,b);
 const projection=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const parse=raw=>U.parseLosslessJSON(raw).value;
 const src=input.sources;
 check("exact peer input scope",input.schema==="p196-prefix-age352-unfold-repair-peer-input-v1");
 check("no execution or editing operations",Object.values(input.operations).every(v=>v===0));
 check("known byte utility identity",eq(identity(input.byte_utility.raw),input.byte_utility.record)
     &&input.byte_utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 for(const [name,item]of Object.entries(src))check("complete original byte identity "+name,eq(identity(item.raw),projection(item.record)));
 const old=src.failed.raw,newer=src.candidate.raw,audit=src.audit.raw,inv=JSON.parse(src.inverse.raw);
 check("exact old/new source pins",src.failed.record.computed_git_blob==="cda85373a961e58e93dca6d3280027665973a498"
     &&src.candidate.record.computed_git_blob==="4641cd0995497d46ef00af143f70364f21f78d4c");
 check("unchanged full audit pin",src.audit.record.computed_git_blob==="023285c44b1076781c335e6600d796f550d26581");
 check("complete inverse includes both whole bodies",inv.original.body===old&&inv.corrected.body===newer);
 check("inverse old/new record joins",eq(identity(old),projection(inv.original.record))&&eq(identity(newer),projection(inv.corrected.record)));
 const edit=inv.edit;
 check("sole positioned proof-opening span",edit.offset===12250
     &&edit.before==="    EarlyHeadFourWordCertificate earlyDigits := by\n  decide\n"
     &&edit.after==="    EarlyHeadFourWordCertificate earlyDigits := by\n  unfold EarlyHeadFourWordCertificate\n  decide\n");
 check("exact forward inverse",old.slice(edit.offset,edit.offset+edit.before.length)===edit.before
     &&old.slice(0,edit.offset)+edit.after+old.slice(edit.offset+edit.before.length)===newer);
 check("exact backward inverse",newer.slice(edit.offset,edit.offset+edit.after.length)===edit.after
     &&newer.slice(0,edit.offset)+edit.before+newer.slice(edit.offset+edit.after.length)===old);
 check("only38 new UTF8 bytes",src.candidate.record.bytes-src.failed.record.bytes===38
     &&newer.replace("  unfold EarlyHeadFourWordCertificate\n","")===old);
 const imports=s=>s.split("\n").filter(x=>/^import /.test(x));
 const options=s=>s.split("\n").filter(x=>/^set_option /.test(x));
 check("imports remain literal",eq(imports(old),imports(newer))&&eq(imports(newer),["import P196Research82.Source35OriginalRowIdentification"]));
 check("strict options and finite computation options unchanged",eq(options(old),options(newer))
     &&eq(options(newer),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000 in","set_option maxHeartbeats 0 in"]));
 const rows=s=>s.slice(s.indexOf("def earlyDigitRows"),s.indexOf("def earlyDigits"));
 check("entire97-row table literal",rows(old)===rows(newer));
 const times=[...rows(newer).matchAll(/-- time (\d+)/g)].map(m=>Number(m[1]));
 check("table labels exactly0through96",times.length===97&&times.every((x,i)=>x===i));
 const definition=s=>s.slice(s.indexOf("def EarlyHeadFourWordCertificate"),s.indexOf("private theorem early_word_certificate_implies_exclusion"));
 check("named proposition definition unchanged",definition(old)===definition(newer));
 check("unfold exposes finite decidable structure",definition(newer).startsWith("def EarlyHeadFourWordCertificate")
     &&definition(newer).includes("∀ n : Fin 97,")
     &&definition(newer).includes("∀ j : Fin (rows n).length")
     &&definition(newer).includes("value (fun j => (rows n).getD j 0) (rows n).length = orbit 196 n.val")
     &&definition(newer).includes("≠\n          [10,4,4,12]"));
 const header=(s,name)=>{const at=s.indexOf("theorem "+name);const end=s.indexOf(":= by",at);if(at<0||end<0)throw Error("header");return s.slice(at,end).trimEnd();};
 const names=[...newer.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
 check("three public declarations preserved",eq(names,["actual196_early_head_four_word_certificate","actual196_ten_four_four_twelve_prefix_time_ge97","original88_retained_head_four_forces_late_time"]));
 const binders=headerText=>{
   const start=headerText.replace(/^(?:theorem \w+|example)\s*/,"");let depth=0,at=-1,count=0;
   for(let i=0;i<start.length;i++){
     const c=start[i];if(c===":"&&depth===0)break;
     if(c==="("){if(depth===0)at=i+1;depth++;}
     else if(c===")"){depth--;if(depth<0)throw Error("binder depth");if(depth===0){
       const body=start.slice(at,i),colon=body.indexOf(":");if(colon<0)throw Error("binder type");
       count+=body.slice(0,colon).trim().split(/\s+/).length;
     }}
   }
   if(depth!==0)throw Error("unclosed binder");
   return count;
 };
 const examples=[...audit.matchAll(/^example\b[\s\S]*?:= by/gm)].map(m=>m[0].slice(0,-5).trimEnd());
 check("three complete imported examples",examples.length===3);
 const arities=[0,6,18];
 for(let i=0;i<names.length;i++){
   const before=header(old,names[i]),after=header(newer,names[i]);
   check("literal full public header "+names[i],before===after&&input.public_headers[i].header===after);
   check("full explicit arity "+arities[i],binders(after)===arities[i]&&binders(examples[i])===arities[i]);
   const normalize=s=>s.replace(/^(?:theorem \w+|example)\s*/,"").replace(/\s+/g," ").trim();
   check("complete imported theorem type "+names[i],normalize(after)===normalize(examples[i]));
 }
 check("full0 retained and full6+18 total24",arities.reduce((a,b)=>a+b,0)===24&&arities[0]===0);
 const printNames=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check("three original source axiom queries unchanged",eq(printNames(old),printNames(newer))&&printNames(newer).length===3);
 const ns="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate.";
 check("three full imported axiom queries",eq(printNames(audit),names.map(n=>ns+n)));
 check("complete full18 call preserves all caller arguments",audit.includes(ns+names[2]+" t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne"));
 check("ordinary kernel decide remains only terminal certificate tactic",newer.includes("EarlyHeadFourWordCertificate earlyDigits := by\n  unfold EarlyHeadFourWordCertificate\n  decide\n"));
 const withoutComments=newer.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no sorry/admit/new axiom/native_decide introduced",!/\b(?:sorry|admit|native_decide)\b/.test(withoutComments)
     &&!/^axiom\b/m.test(withoutComments)&&!/^opaque\b/m.test(withoutComments));
 check("private canonical transport remains byte-identical",
     old.slice(old.indexOf("private theorem early_word_certificate_implies_exclusion"),old.indexOf("def earlyDigitRows"))
     ===newer.slice(newer.indexOf("private theorem early_word_certificate_implies_exclusion"),newer.indexOf("def earlyDigitRows")));
 const index=JSON.parse(src.raw_index.raw),process=parse(src.process.raw),stageInput=parse(src.stage_input.raw),stageResult=parse(src.stage_result.raw);
 check("genuine original352 index identity",src.raw_index.record.computed_git_blob==="da27a7eede4898331e38bc70c65af98f113b2d7d"
     &&index.execution.source_commit==="982838f2e35315ffa940f575189b468228e1fdfc"
     &&index.execution.run_id===52084367990&&index.execution.job_id===161048305610&&index.execution.attempt===1);
 check("failed stage and no full-cohort claim",index.failed_stage==="07-compile"&&index.full_native_success===false&&index.missing_later_originals_synthesized===0);
 for(const [key,member]of [["stdout","stages/07-compile/stdout.bin"],["process","stages/07-compile/process-result.json"],["stage_input","stage-inputs/07-compile.json"],["stage_result","stage-results/07-compile.json"]]){
   const match=index.native_files.filter(x=>x.member===member);
   check("original index pointer "+member,match.length===1&&eq(projection(match[0].record),projection(src[key].record)));
 }
 check("actual failed source equals historicalcda",eq(projection(stageInput.source),projection(src.failed.record)));
 check("genuine non-timeout process return1",process.name==="07-compile"&&process.returncode===1&&process.timed_out===false
     &&process.raw_streams_complete===true&&process.stream_limit_exceeded===false);
 check("exact observed elapsed token",process.elapsed_seconds.source==="3.618653411999958");
 check("exact stdout fingerprint in process",eq(projection(process.stdout),projection(src.stdout.record)));
 check("one actual Decidable synthesis error",src.stdout.raw.includes(":240:2: error: failed to synthesize\n  Decidable (EarlyHeadFourWordCertificate earlyDigits)")
     &&(src.stdout.raw.match(/: error:/g)||[]).length===1);
 check("diagnostic sorryAx never treated as accepted axioms",src.stdout.raw.includes("sorryAx")&&stageResult.observed_axioms===null&&stageResult.status==="FAILED");
 check("stage-result missing successful fields remain NULL",stageResult.process===null&&stageResult.context_after===null
     &&stageResult.canonical_replay_key===null&&stageResult.mathematical_endpoint_credit===null
     &&stageResult.ledger_written===false&&stageResult.trace_synthesized===false);
 check("full original before epochs retained losslessly",eq(stageInput.context_before,stageResult.context_before));
 check("actual strict flags retained",process.command.includes("-j1")&&process.command.includes("-DautoImplicit=false")
     &&process.command.includes("-DElab.async=false")&&process.command.includes("-DwarningAsError=true")
     &&process.virtual_memory_bytes===8589934592&&process.default_stack_unchanged===true);
 check("actual command and module joins",eq(process.command,stageResult.command)
     &&stageResult.module==="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate"
     &&stageInput.module===stageResult.module&&process.source_commit===index.execution.source_commit);
 check("no claimed native repair acceptance",inv.status==="SOURCE_REPAIR_UNCOMPILED"
     &&inv.axiom_or_native_decide_added===false&&inv.partial_two_module_reruns_requested===0);
 return {schema:"p196-prefix-age352-unfold-repair-peer-checks-v1",status:"PASS_FOCUSED_SOURCE_REPAIR_NATIVE_PENDING",
   checks_count:checks.length,checks,selected_source:src.candidate.record,failed_source:src.failed.record,unchanged_audit:src.audit.record,
   full_public_arities:arities,total_audit_arguments:24,rows_preserved:97,positioned_edits:1,inserted_utf8_bytes:38,
   raw_failure_index:src.raw_index.record,actual_failed_process:src.process.record,
   actual_failed_elapsed_token:process.elapsed_seconds.source,actual_repair_execution:null,operations:input.operations,
   qualification:"Independent review of one proof-opening insertion and exact diagnostic/interface correspondence. No kernel compilation, actual repair success, old suite, or renewed admission is claimed."};
}
