function checkNative65Author(c,H) {
 const checks=[], failures=[];const eq=H.equal;
 const test=(name,ok)=>{const row={name,pass:!!ok};checks.push(row);if(!ok)failures.push(name);};
 const same=(name,a,b)=>test(name,eq(a,b));
 const sourceMap=new Map(c.sources.map(x=>[x.pin.git_blob,x]));
 const receiptMap=new Map(c.receipts.map(x=>[x.pin.git_blob,x.data]));
 const memberMap=new Map(c.members.members.map(x=>[x.name,x]));
 const oldBy=new Map(c.old.subjects.map(x=>[x.source.git_blob,x]));
 const resultBy=new Map(c.batch.results.map(x=>[x.source.git_blob,x]));
 const blockedBy=new Map(c.batch.blocked.map(x=>[x.source.git_blob,x]));
 function apply(text,ops,reverse=false){for(const op of reverse?[...ops].reverse():ops){const from=reverse?op.after:op.before,to=reverse?op.before:op.after;test("inverse region "+op.offset_utf16+" "+(reverse?"reverse":"forward"),text.slice(op.offset_utf16,op.offset_utf16+from.length)===from);text=text.slice(0,op.offset_utf16)+to+text.slice(op.offset_utf16+from.length);}return text;}
 same("whole controller forward",apply(c.parentRaw,c.inverse.operations),c.controllerRaw);
 same("whole controller reverse",apply(c.controllerRaw,c.inverse.operations,true),c.parentRaw);
 same("parent full pin",H.textPin(c.parentRaw),c.inverse.before);
 same("current full pin",H.textPin(c.controllerRaw),c.inverse.after);
 const oldDefs=[...c.parentRaw.matchAll(/^def\s+([A-Za-z_]\w*)\(/gm)].map(x=>({name:x[1],offset:x.index}));
 const newDefs=[...c.controllerRaw.matchAll(/^def\s+([A-Za-z_]\w*)\(/gm)].map(x=>x[1]);
 test("190 historical functions and seven additions",oldDefs.length===190&&newDefs.length===197&&new Set(newDefs).size===197);
 test("entire historical pre-entry prefix literal",c.parentRaw.slice(0,c.inverse.operations[0].offset_utf16)===c.controllerRaw.slice(0,c.inverse.operations[0].offset_utf16));
 for(const f of oldDefs)test("historical function identity "+f.name,c.parentRaw.slice(f.offset,Math.min(c.inverse.operations[0].offset_utf16,oldDefs.find(x=>x.offset>f.offset)?.offset??c.inverse.operations[0].offset_utf16))===c.controllerRaw.slice(f.offset,Math.min(c.inverse.operations[0].offset_utf16,oldDefs.find(x=>x.offset>f.offset)?.offset??c.inverse.operations[0].offset_utf16)));
 test("only new current audit call decodes UTF8",c.coreRaw.includes('audits(get_blob(stream_pin).decode("utf-8"),')&&!c.coreRaw.includes("audits(get_blob(stream_pin),"));
 same("selected dictionaries equal Root manifest",c.selection.subjects,c.base.subjects);
 same("prepared manifest changes inspected_head only",c.manifest,{...c.base,inspected_head:c.capture.checkpoint_parent});
 same("global counts equal Root counts",c.globals.NATIVE65_COUNTS,c.selection.counts);
 same("registry whole manifest binding",c.registry,c.base.providers);
 same("first1073 providers literal",c.registry.slice(0,1073),c.old.providers);
 same("eleven new provider rows literal",c.registry.slice(1073),c.newRows);
 test("1084 unique providers",c.registry.length===1084&&new Set(c.registry.map(x=>x.module)).size===1084);
 test("provider raw-byte total",c.registry.reduce((n,x)=>n+x.object.bytes,0)===c.base.provider_raw_bytes);
 for(const key of ["runtime","partial_artifact","stdlib_provider","limits","native_owner","activation_owner","retained_foundation","legacy_checkout_archive"])same("unchanged runtime field "+key,c.base[key],c.old[key]);
 same("unchanged limits",c.base.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 same("completed Original64 targets",c.authorization.targets,c.old.subjects.map(x=>x.source.git_blob));
 test("completed prior authorization joins",c.authorization.manifest_sha256===c.oldPin.sha256&&c.authorization.head===c.globals.NATIVE65_ORIGINAL64_HEAD&&c.authorization.plan_parent===c.globals.NATIVE65_ORIGINAL64_STAGE&&c.authorization.run_id==="52899638109"&&c.authorization.accepted_provider_count===1073&&c.authorization.cumulative_consumed_count===756&&c.authorization.accepted_provider_invocations===0);
 test("complete17entered plus56blocked partition",c.old.subjects.length===73&&c.batch.results.length===17&&c.batch.blocked.length===56&&new Set([...resultBy.keys(),...blockedBy.keys()]).size===73&&[...oldBy.keys()].every(x=>resultBy.has(x)!==blockedBy.has(x)));
 same("uninvoked list exact",c.batch.uninvoked,c.batch.blocked.map(x=>x.source.git_blob));
 same("ordered756 plus17 ledger",c.ledger.consumed_source_ids,[...c.oldLedger.consumed_source_ids,...c.batch.results.map(x=>x.source.git_blob)]);
 test("773 distinct consumed identities",c.ledger.count===773&&new Set(c.ledger.consumed_source_ids).size===773&&c.oldLedger.consumed_source_ids.length===756);
 const known=new Set([...c.registry.map(x=>x.module),"Std","Lean"]),ids=[],positions=[];
 let audits=0,bytes=0,uninvoked=0,repairs=0;
 for(const t of c.selection.subjects){const old=c.old.subjects[t.original64_index],src=sourceMap.get(t.source.git_blob);ids.push(t.source.git_blob);positions.push(t.original64_index);audits+=t.audits.length;bytes+=t.source.bytes;
  same("source full bytes "+t.index,H.textPin(src.raw),t.source);
  same("source import list "+t.index,src.raw.split(/\r?\n/).filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/)),t.imports);
  same("source literal audits "+t.index,src.raw.split(/\r?\n/).map(x=>x.trim()).filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits);
  same("source options "+t.index,src.raw.split(/\r?\n/).map(x=>x.trim()).filter(x=>x.startsWith("set_option ")),t.options);
  same("retained old source identity "+t.index,t.original64_source,old.source);
  for(const k of ["module","relative_source","options","literal_ordered_audits"])same("retained descriptor "+t.index+" "+k,t[k],old[k]);
  test("topological selected import "+t.index,!known.has(t.module)&&t.imports.every(x=>known.has(x)));known.add(t.module);
  test("excluded accepted and consumed "+t.index,!c.ledger.consumed_source_ids.includes(t.source.git_blob)&&!c.registry.some(x=>x.source.git_blob===t.source.git_blob));
  const a=t.source_review_authority;
  if(t.status==="ORIGINAL64_EXPLICITLY_UNINVOKED"){uninvoked++;same("unchanged uninvoked source "+t.index,t.source,old.source);same("unchanged uninvoked imports "+t.index,t.imports,old.imports);same("whole UNINVOKED record "+t.index,receiptMap.get(a.uninvoked_record.git_blob),blockedBy.get(old.source.git_blob));}
  else {repairs++;const r=resultBy.get(old.source.git_blob);test("fresh measured repair "+t.index,t.status==="MEASURED_ORIGINAL64_REPAIR_UNINVOKED"&&r.status==="REJECTED"&&r.exit_code===1&&t.source.git_blob!==old.source.git_blob);same("whole failed receipt "+t.index,receiptMap.get(a.measured_original_receipt.git_blob),r);same("measured stdout identity "+t.index,{bytes:a.measured_stdout.bytes,sha256:a.measured_stdout.sha256},r.stdout);test("closed inverse and peer locators "+t.index,/^[0-9a-f]{40}$/.test(a.whole_inverse)&&/^[0-9a-f]{40}$/.test(a.independent_peer));}
  same("expected ordered names "+t.index,t.audits,t.original64_index===70?c.corrected70.audits:old.audits);
  test("audit count retained "+t.index,t.audits.length===t.literal_ordered_audits.length);
 }
 same("62 target order",ids,c.globals.NATIVE65_TARGETS);
 same("62 original positions remain sorted",positions,[...positions].sort((a,b)=>a-b));
 test("exact62/425/1065215/56+6",ids.length===62&&new Set(ids).size===62&&audits===425&&bytes===1065215&&uninvoked===56&&repairs===6);
 test("ten accepted qualification",c.qualification.status==="TEN_EXACT_ORIGINALS_ACCEPTED"&&c.qualification.findings.length===0&&c.qualification.accepted.length===10);
 const stdouts=new Map(c.stdouts.map(x=>[x.pin.git_blob,x]));
 for(let i=0;i<c.newRows.length;i++){const row=c.newRows[i],original=resultBy.get(row.source.git_blob),receipt=receiptMap.get(row.provider.receipt.git_blob),index=c.old.subjects.findIndex(x=>x.source.git_blob===row.source.git_blob),member=memberMap.get(row.provider.member),stream=memberMap.get("source_"+index+"/STDOUT.txt"),text=stdouts.get(stream.git_blob).raw;
  same("original successful object "+index,row.object,original.candidate_object);test("original successful exit and empty stderr "+index,original.exit_code===0&&original.stderr.bytes===0);
  same("member object identity "+index,{git_blob:member.git_blob,bytes:member.bytes,sha256:member.sha256},row.object);
  same("archive whole pin "+index,row.provider.archive,c.zipArchive);
  same("source/stdout receipt "+index,{bytes:stream.bytes,sha256:stream.sha256},original.stdout);
  const parsed=[...text.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)].map(x=>({declaration:x[1],axioms:x[2]===undefined?[]:x[2].split(",").map(y=>y.trim()).filter(Boolean)}));
  same("strict complete audit output "+index,parsed,receipt.printed_axioms);
  test("allowed axioms only "+index,parsed.every(r=>r.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)))&&!text.includes("sorryAx"));
  test("existing native receipt contract "+index,receipt.status==="PASS"&&receipt.module===row.module&&receipt.source.git_blob===row.source.git_blob&&receipt.adoptable_object===true&&receipt.candidate_object.sha256===row.object.sha256&&receipt.candidate_object.bytes===row.object.bytes);
  if(i<10){same("unchanged original PASS receipt "+index,receipt,original);const q=c.qualification.accepted.find(x=>x.source.git_blob===row.source.git_blob);same("Root approved provider "+index,q.provider,row.provider);}
  else {test("source69 original rejection retained",index===69&&original.status==="REJECTED"&&original.audit_error==="Exact ordered audits required"&&receipt.original_status==="REJECTED"&&receipt.additional_compiler_invocations===0);same("source69 original receipt complete",receiptMap.get(receipt.original_receipt.git_blob),original);for(const k of ["module","source","candidate_object","exit_code","limits","stdout","stderr","elapsed_seconds","original_invocations","accepted_provider_invocations"])same("source69 retained "+k,receipt[k],original[k]);}
 }
 const all=[...c.capture.records,...c.priorChain.records],metadata=new Map(c.metadata.map(x=>[x.pin.git_blob,x]));
 test("prepared capture exact bounds",c.capture.records.length===34&&c.priorChain.records.length===708&&all.length===742&&742+119===861&&all.length<=768&&861<=896);
 test("all prepared-chain commit ids unique",new Set(all.map(x=>x.commit)).size===all.length);
 for(let i=0;i<c.capture.records.length;i++){const r=c.capture.records[i],m=metadata.get(r.metadata_pin.git_blob).data;test("authenticated append "+i,m.sha===r.commit&&m.url===r.authenticated_url&&m.tree.sha===r.tree);same("metadata parents "+i,m.parents.map(x=>x.sha),r.parents);test("actual next-parent join "+i,r.parents.includes(all[i+1].commit));}
 test("CP523/Original64 activation/stage authenticated",[c.globals.NATIVE65_ORIGINAL64_HEAD,c.globals.NATIVE65_ORIGINAL64_STAGE,c.globals.NATIVE65_ORIGINAL64_EVIDENCE_COMMIT].every(x=>all.some(r=>r.commit===x)));
 test("63+1 history exact",c.history.total_count===63&&c.history.workflow_runs.length===63&&c.history.workflow_runs.every(r=>r.workflow_id===472486473&&r.run_attempt===1&&r.status==="completed")&&c.run.id===52899638109&&c.run.run_number===64&&c.run.status==="completed"&&c.run.conclusion==="failure"&&new Set([...c.history.workflow_runs.map(r=>r.id),c.run.id]).size===64);
 test("disabled controller authority and activation",c.globals.NATIVE65_PLAN_STATUS==="UNACTIVATED_NATIVE65_PREPARATION"&&c.authority.root_authorized_current_execution===false&&c.activation.root_authorized_original===false&&c.activation.expected_plan_parent===null);
 same("activation target order",c.activation.target_git_blobs,ids);same("activation current controller",c.activation.controller,H.textPin(c.controllerRaw));same("activation current authority",c.activation.current_execution_authority,c.globals.NATIVE65_AUTHORITY_PIN);same("activation capture",c.activation.evidence_ancestry_pin,c.capturePin);
 test("physical inherited ZIP identity",c.custody.entry.sha===c.zipArchive.git_blob&&c.custody.entry.size===c.zipArchive.bytes&&c.custody.subtree_truncated===false&&c.custody.commit===c.globals.NATIVE65_ORIGINAL64_EVIDENCE_COMMIT);
 test("no live activation in map",!c.map.entries.some(x=>x.path==="research/checkpoints/494839-native311/ACTIVATE.json"));
 test("map path uniqueness",new Set(c.map.entries.map(x=>x.path)).size===c.map.entries.length);
 for(const entry of c.map.entries)test("mapped immutable pin "+entry.path,/^[0-9a-f]{40}$/.test(entry.sha)&&/^[0-9a-f]{64}$/.test(entry.sha256)&&Number.isInteger(entry.bytes)&&entry.mode==="100644"&&entry.type==="blob");
 return {schema:"P196_NATIVE65_AUTHOR_STATIC_COMPARISONS_V1",checks:checks.length,failures,rows:checks,controller_execution:false,source_execution:false,provider_execution:false,archive_bytes_read:false};
}