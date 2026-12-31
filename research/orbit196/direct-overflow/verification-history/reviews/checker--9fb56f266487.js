function checkDisabled646Repair(I,H){
 const checks=[];const add=(name,value)=>checks.push({name,pass:!!value});
 const stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
 const equal=(a,b)=>stable(a)===stable(b);
 for(const [group,rows] of Object.entries({original:I.original,selected:I.selected,receipt:I.receipt,measured:I.measured}))for(const [key,value] of Object.entries(rows))add(group+"/"+key+" exact complete bytes",equal(H.pin(value.body),value.pin));
 const C=I.selected.controller.body,O=I.original.controller.body,W=I.selected.workflow.body,P=JSON.parse(I.selected.plan.body),OP=JSON.parse(I.original.plan.body),A=JSON.parse(I.selected.activation.body),Delta=JSON.parse(I.selected.delta.body);
 let forward=O;for(const edit of Delta.changes){add("Unique forward "+edit.label,forward.split(edit.before).length===2);forward=forward.replace(edit.before,edit.after);}
 add("Seven-edit complete forward",Delta.changes.length===7&&forward===C);
 let inverse=C;for(const edit of Delta.changes.slice().reverse()){add("Unique inverse "+edit.label,inverse.split(edit.after).length===2);inverse=inverse.replace(edit.after,edit.before);}
 add("Complete inverse restores frozen c5f8",inverse===O);
 function blocks(text){const matches=[...text.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return Object.fromEntries(matches.map((m,i)=>[m[1],text.slice(m.index,i+1<matches.length?matches[i+1].index:text.indexOf('if __name__=="__main__":',m.index)>0?text.indexOf('if __name__=="__main__":',m.index):text.length).trim()]));}
 const oldBlocks=blocks(O),newBlocks=blocks(C);
 for(const [name,value] of Object.entries(oldBlocks))if(name!=="main")add("Literal original operational function "+name,newBlocks[name]===value);
 add("Only two new helpers",equal(Object.keys(newBlocks).filter(n=>!oldBlocks[n]).sort(),["bounded_terminal_diagnostics","receipt_schema_preflight"]));
 for(const key of ["repository","target","module","source_git_blob","source_plan_git_blob","original_artifact","original","original_scope","roots","hydration_limits","original_transport_exports","preflight","cleanup_qualification"])add("Original plan field literal "+key,equal(P[key],OP[key]));
 for(const [key,value] of Object.entries(OP.execution))if(key!=="authorized")add("Native execution field literal "+key,equal(P.execution[key],value));
 add("Disabled authorization",P.execution.authorized===false&&P.status.startsWith("DRAFT_DISABLED"));
 add("No invented fresh tuple",P.fresh.config===null&&P.fresh.guard===null&&P.fresh.expected_rebind===null&&P.fresh.files.length===0);
 add("Original frozen authority preserved separately",equal(P.historical_frozen_authority.tuple,OP.fresh));
 add("Repair adapter selected only as proposed source",equal(P.fresh.adapter,I.receipt.successor646.pin));
 add("Original14 tests byte-literal",equal(P.preflight.pin,I.original.tests.pin)&&P.preflight.test_count===14);
 add("Schema regression exact original script",equal(P.receipt_schema_preflight.pin,I.receipt.script.pin));
 add("Mandatory schema regression before original metadata and download",C.indexOf("receipt_schema_preflight(P,H,out)\n        originals={}")>0&&C.indexOf("receipt_schema_preflight(P,H,out)\n        originals={}")<C.indexOf('archive=H["original_artifact"]'));
 add("Schema regression follows complete14 check",C.includes('"Mandatory preflight did not run its complete14 tests")\n        receipt_schema_preflight(P,H,out)'));
 add("Regression tested adapter equals selected native adapter",newBlocks.receipt_schema_preflight.includes('pin3(binding["files"][3]["pin"])==P["fresh"]["adapter"]'));
 add("Regression requires all359 checks",newBlocks.receipt_schema_preflight.includes('report["check_count"]==359')&&newBlocks.receipt_schema_preflight.includes('len(report["checks"])==359 and all(r["ok"] is True'));
 add("Regression zero failure/no native/provider/network",newBlocks.receipt_schema_preflight.includes('report["failure_count"]==0')&&newBlocks.receipt_schema_preflight.includes('report["native_processes"]==report["provider_entries"]==report["network_actions"]==0'));
 add("Exact regression359 arithmetic",1+10+2+44*7+19*2===359&&P.receipt_schema_preflight.check_count===359);
 const receipt=JSON.parse(I.receipt.corpus.body),patch=JSON.parse(I.receipt.patch.body);
 add("44 original receipt rows",receipt.count===44&&receipt.rows.length===44);
 add("19 existing fixtures",patch.fixtures.length===19);
 add("Original exact corpus is pinned by patch",equal(patch.actual_receipts,I.receipt.corpus.pin));
 const expectedInputs=[I.receipt.patch.pin,I.receipt.corpus.pin,I.receipt.original646.pin,I.receipt.successor646.pin,I.receipt.originalScalar.pin,I.receipt.successorScalar.pin];
 add("Six exact regression input pins",equal(P.receipt_schema_preflight.files.map(r=>r.pin),expectedInputs));
 add("Exact CLI names",equal(P.receipt_schema_preflight.files.map(r=>r.argument),["--patch","--receipts","--original646","--successor646","--original-scalar","--successor-scalar"]));
 for(const row of receipt.rows){add("Original receipt identity "+row.pin.git_blob,equal(H.pin(row.raw),row.pin));}
 for(const edit of patch.edits){const left=edit.label==="frozen646"?I.receipt.original646:I.receipt.originalScalar,right=edit.label==="frozen646"?I.receipt.successor646:I.receipt.successorScalar;
  add("Regression adapter delta "+edit.label,left.body.replace(patch.old_block,patch.new_block).replace(patch.insertion_anchor,patch.helper+patch.insertion_anchor)===right.body);}
 add("No receipt adapter main execution",I.receipt.script.body.includes("isolated=ast.Module(body=functions,type_ignores=[])")&&!I.receipt.script.body.includes("subprocess")&&!I.receipt.script.body.includes("urllib"));
 add("Exact regression stages before acquisition",C.includes('(PACKET+"/RECEIPT_SOURCE_PREFLIGHT.py",P["receipt_schema_preflight"]["pin"])')&&C.includes('PACKET+"/receipt_schema/"+row["name"]'));
 add("Diagnostic helper called in terminal finally",C.includes('finally:\n        try:\n            bounded_terminal_diagnostics(out)'));
 for(const label of ["ENVELOPE_FAILURE.json","SOURCE_CONSUMPTION.json","LEAN_VERIFICATION.json","COMPLETION.json","PROCESS_RESULT.json","STDERR.txt","STDOUT.txt","TRANSPORT.json"])add("Explicit diagnostic "+label,newBlocks.bounded_terminal_diagnostics.includes('"'+label+'"'));
 add("Bounded streaming diagnostics",newBlocks.bounded_terminal_diagnostics.includes("limit=65536")&&newBlocks.bounded_terminal_diagnostics.includes("block=stream.read(65536)")&&newBlocks.bounded_terminal_diagnostics.includes("length<=67108864"));
 add("Diagnostic full SHA/Git and fragments",newBlocks.bounded_terminal_diagnostics.includes('"original":original,"complete":length<=2048,"fragments":fragments')&&newBlocks.bounded_terminal_diagnostics.includes('"offset":offset'));
 add("Full inventory preserved if log budget exhausted",newBlocks.bounded_terminal_diagnostics.includes('save(out/"TERMINAL_DIAGNOSTIC_INVENTORY.json",summary)'));
 add("No diagnostic outcome inference",newBlocks.bounded_terminal_diagnostics.includes('"native_outcome_inferred":False'));
 add("Diagnostic helper never dispatches native",!/\b(?:Popen|one_process|hydrate|stage_fresh|literal_transport)\(/.test(newBlocks.bounded_terminal_diagnostics));
 let expectedWorkflow=I.original.workflow.body.replace("name: P196 Root972 hosted646137 first entry","name: P196 Root972 hosted646137 repaired receiver first source entry")
 .replaceAll("research/checkpoints/root972-hosted646137-once/ACTIVATE.json","research/checkpoints/root972-hosted646137-reader-repair1/ACTIVATE.json")
 .replace("CONTROLLER_PIN="+JSON.stringify(I.original.controller.pin),"CONTROLLER_PIN="+JSON.stringify(I.selected.controller.pin))
 .replace("Hydrate once and run reviewed authority rebind and singleton entry","Run both pure preflights, hydrate once and run reviewed singleton entry");
 add("Exact four workflow substitutions",W===expectedWorkflow);
 add("Shared old concurrency protects overlapping activation",W.includes("group: p196-root972-hosted646137-once"));
 add("Workflow read-only permissions",W.includes("contents: read\n  actions: read")&&!/:\s*write\b/.test(W));
 add("No selected activation",A.stage_commit===null&&A.independent_control_review===null&&A.status==="DISABLED_ROOT_SELECTION_REQUIRED");
 for(const [key,row] of [["controller",I.selected.controller],["workflow",I.selected.workflow],["plan",I.selected.plan]])add("Disabled template binds "+key,equal(A[key],row.pin));
 const manifest=JSON.parse(I.measured.manifest.body);
 add("Original99 inventory",manifest.rows.length===99);
 add("Original source consumption absent in captured inventory",manifest.source_consumption_rows.length===0);
 add("Exact measured rebind KeyError",I.measured.stderr.body.includes('R=document(receipt);source=R["source"]')&&I.measured.stderr.body.endsWith("KeyError: 'source'\n"));
 add("Original run gate prevents dispatch after rebind failure",O.indexOf('need(rebound["exit_code"]==0')<O.indexOf('save(out/"NATIVE_DISPATCH_ONCE.json"'));
 for(const length of [0,1,2048,2049,4096,6144,6145,65536,67108864]){
  const head=Math.min(2048,length),tail=Math.min(4096,length),start=Math.max(2048,length-tail);
  const ranges=length<=2048?[[0,head]]:[[0,head],[start,length-start]];
  add("Synthetic exact bounded fragment ranges "+length,ranges.every(([a,n])=>a>=0&&n>=0&&a+n<=length)&&ranges.reduce((s,r)=>s+r[1],0)<=6144&&(ranges.length===1||ranges[0][0]+ranges[0][1]<=ranges[1][0]));
 }
 let used=0,emitted=0;for(const size of [1,8000,16000,27000,4000,20000]){if(used+size<=65536-4096){used+=size;emitted++;}}
 add("Synthetic log budget admits only bounded projections",used<=61440&&emitted===5);
 const failed=checks.filter(c=>!c.pass);
 return {schema:"P196_DISABLED_HOSTED646_REPAIR_AUTHOR_RESULT_V1",status:failed.length?"FAIL":"PASS_DISABLED_SOURCE_METADATA_DELTA_CHECKS",total:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,
   preserved_operational_functions:Object.keys(oldBlocks).filter(n=>n!=="main"),
   python_tests:"NOT_RUN",archive_or_log_acquisitions:0,native_calls:0,activation_or_ref_mutations:0};
}
return checkDisabled646Repair;
