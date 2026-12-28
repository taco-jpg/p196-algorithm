(function generateFifthSource03Collector(beforePublisher,beforeWorkflow,C,G){
 if(G.textPin(beforePublisher).git_blob!==C.baseline.publisher.git_blob||G.textPin(beforeWorkflow).git_blob!==C.baseline.workflow.git_blob)throw Error("exact executed baseline");
 function transform(text,groups){const records=[];for(const [label,before,after,count]of groups){const n=text.split(before).length-1;if(n!==count)throw Error(label+" occurrences "+n);const input=G.textPin(text);text=text.split(before).join(after);records.push({label,before,after,occurrences:count,input,output:G.textPin(text)});}let back=text;for(let i=records.length-1;i>=0;i--){const r=records[i];if(back.split(r.after).length-1!==r.occurrences)throw Error("reverse "+r.label);back=back.split(r.after).join(r.before);}return{text,records,reverse:back};}
 const oldTable=beforePublisher.match(/EXPECTED = \{\n[\s\S]*?\n\}/)?.[0];if(!oldTable)throw Error("EXPECTED table");
 const table="EXPECTED = {\n"+C.originals.map(a=>'    '+a.id+': ('+a.bytes+', "'+a.sha256+'", "'+a.label+'"),').join("\n")+"\n}";
 const pg=[
 ["source preparation scope","Phase-nine Fifth Carry624 SOURCE02 preparation","Phase-nine Fifth Carry624 SOURCE03 preparation",1],
 ["collector identity","e8-phase-nine-fifth-carry624-source02-first-collector01",C.slug,3],
 ["producer run","ORIGINAL_RUN = 52213058260","ORIGINAL_RUN = "+C.producer.run,1],
 ["producer job","ORIGINAL_JOB = 161461203104","ORIGINAL_JOB = "+C.producer.job,1],
 ["producer head",'ORIGINAL_HEAD = "cd35385c23ada666d1059b0d923af0a01e9e227c"','ORIGINAL_HEAD = "'+C.producer.head+'"',1],
 ["exact selected originals",oldTable,table,1],
 ["original output prefix",'PREFIX = "reports/research/EightPhaseNineFifthCarry624Source02/52213058260"','PREFIX = "'+C.output_prefix+'"',1],
 ["source producer workflow","e8-phase-nine-fifth-carry624-source-prepare02","e8-phase-nine-fifth-carry624-source-prepare03",2],
 ["explicit receipt-first tuple","for aid in (18016947805, 18017331986):","for aid in ("+C.download_order.join(", ")+"):",1]
 ];
 const P=transform(beforePublisher,pg);if(P.reverse!==beforePublisher)throw Error("publisher complete inverse");
 const pp=G.textPin(P.text);
 if(pp.bytes!==C.baseline.publisher.bytes)throw Error("unexpected byte guard change");
 const wg=[
 ["workflow scope","Phase-nine Fifth Carry624 SOURCE02 publication","Phase-nine Fifth Carry624 SOURCE03 publication",1],
 ["workflow collector identity","e8-phase-nine-fifth-carry624-source02-first-collector01",C.slug,7],
 ["runtime publisher path","e8_phase_nine_fifth_carry624_source02_first_collector01_v1",C.control_dir.split("/").at(-1),4],
 ["current publisher digest",C.baseline.publisher.sha256,pp.sha256,1]
 ];
 const W=transform(beforeWorkflow,wg);if(W.reverse!==beforeWorkflow)throw Error("workflow complete inverse");
 return{publisher:P.text,workflow:W.text,derivation:{schema:"p196.e8.fifth-source03-first-collector-exact-derivation.v1",publisher:{baseline:C.baseline.publisher,current:pp,groups:P.records},workflow:{baseline:C.baseline.workflow,current:G.textPin(W.text),groups:W.records},forward_and_reverse_exact:true,publisher_groups:P.records.length,publisher_occurrences:P.records.reduce((a,b)=>a+b.occurrences,0),workflow_groups:W.records.length,workflow_occurrences:W.records.reduce((a,b)=>a+b.occurrences,0),publisher_byte_guard_unchanged:true,publisher_bytes:pp.bytes,producer_success_guards_unchanged:true,archive_algorithm_changes:0,resource_changes:0,explicit_receipt_first_semantics_unchanged:true,intermediate_identities_are_computed_only:true}};
})
