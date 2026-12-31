function(input,H){
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const[k,f]of Object.entries(input.files))ck("whole-pin-"+k,same(H.pin(f.body),f.pin));
 const old=input.files.original_source.body,src=input.files.source.body,patch=JSON.parse(input.files.patch.body),oldPlan=JSON.parse(input.files.original_plan.body),plan=JSON.parse(input.files.plan.body);
 let inv=src;for(const p of [...patch.replacements].reverse()){ck("unique-selected-region-"+p.old.slice(7,17),inv.split(p.new).length===2);inv=inv.replace(p.new,p.old);}ck("unique-private-insertion",inv.split(patch.insert_text+patch.insert_before).length===2);inv=inv.replace(patch.insert_text+patch.insert_before,patch.insert_before);ck("exact-whole-source-inverse",inv===old);
 ck("measured-failed-source",patch.failed_source==="e30d2edb784e27ee9a662bd16328ef557ff004ac"&&patch.compile_log==="99dafcbddfbe0bf6104e7a1ba6f3c148c0b697df");
 ck("exact-new-source",input.files.source.pin.git_blob==="ffb9d481a4a38ec010b4ca9f1a6ea017118062f0");
 ck("only-two-replacements",patch.replacements.length===2&&patch.replacements[0].old.startsWith("  have sourceHere")&&patch.replacements[1].old.startsWith("  have sourceNext"));
 ck("snippet-literal",patch.insert_text===input.files.snippet.body+"\n");
 ck("new-private-lemmas-only",(patch.insert_text.match(/^private theorem /gm)||[]).length===2&&!/^theorem |^def |^axiom /m.test(patch.insert_text));
 ck("public-contracts-literal",same(plan.targets[0].contracts,oldPlan.targets[0].contracts));
 ck("full-audit-literal",input.files.full.body===input.files.original_full.body);
 ck("imported-audit-literal",input.files.imported.body===input.files.original_imported.body);
 const pi=JSON.parse(JSON.stringify(plan));pi.targets[0].source=oldPlan.targets[0].source;delete pi.parents.measured_repair;ck("only-plan-source-and-repair-provenance",same(pi,oldPlan));
 ck("provider-records-literal",same(plan.providers,oldPlan.providers));
 ck("all-four-qualified-zero-pending",Object.keys(plan.providers).length===4&&Object.keys(plan.pending_providers).length===0);
 ck("target-pins",same(plan.targets[0].source,input.files.source.pin)&&same(plan.targets[0].audit,input.files.full.pin)&&same(plan.targets[0].imported_audit,input.files.imported.pin));
 ck("graph-literal",same(plan.graph,oldPlan.graph)&&plan.node_count===5&&plan.project_import_edges===4);
 ck("event-counts-literal",same(plan.ordered_native_events,[3,0,6,3])&&(src.match(/^#print axioms /gm)||[]).length===3);
 ck("one-zero-cut-and-first-theorem-literal",src.slice(0,src.indexOf(patch.insert_text))===old.slice(0,old.indexOf(patch.insert_before)));
 ck("no-caller-premise-change",plan.targets[0].contracts.every(c=>src.includes(c.header)));
 ck("normalization-here-inputs",src.includes("previous gHereBound lowBeforeBit highBit nextHighBit\n      lowBefore lowHere reverseHere emittedHere"));
 ck("normalization-next-inputs",src.includes("sourceHere gNextBound nextHighBit lastHighBit reverseNext\n      (by simpa only [nextNine] using emittedNext)"));
 ck("exact-existing-carry-widths",patch.replacements[0].new.includes("(carry g (K-i)) (carry g (K-(i+1))) (carry g (i+1))")&&patch.replacements[1].new.includes("(g (i+1)) (carry g (K-(i+1))) (carry g (K-(i+2)))"));
 ck("no-new-proof-escape",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(src));
 ck("source-only",plan.status==="SOURCE_ONLY_UNCOMPILED"&&plan.targets[0].object===null&&plan.native_actions===0);
 ck("failed-identity-stays-consumed",plan.parents.measured_repair.failed_source_remains_consumed===true);
 return{schema:"P196_PAIRED_NINE_MEASURED_REPAIR_ROOT_PEER_RESULT_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_REPAIR_REVIEW_ONLY":"FAIL_REPAIR_REVIEW",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_calls:0};
}
