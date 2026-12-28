(function generateUpperTailMemorySourceCollector(bp,bw,C,G){
 if(G.textPin(bp).git_blob!==C.baseline.publisher.git_blob||G.textPin(bw).git_blob!==C.baseline.workflow.git_blob)throw Error("selected executed baseline");
 if(!Array.isArray(C.originals)||C.originals.length!==2||C.originals[0].label!=="original_upload_receipt"||C.originals[1].label!=="original_output")throw Error("terminal receipt-first selection");
 function change(s,groups){const rows=[];for(const[label,before,after,count]of groups){if(typeof before!=="string"||!before||typeof after!=="string"||!after||s.split(before).length-1!==count)throw Error("forward "+label);const input=G.textPin(s);s=s.split(before).join(after);rows.push({label,before,after,occurrences:count,input,output:G.textPin(s)});}let reversed=s;for(const r of rows.slice().reverse()){if(reversed.split(r.after).length-1!==r.occurrences)throw Error("inverse "+r.label);reversed=reversed.split(r.after).join(r.before);}return{text:s,groups:rows,reversed};}
 const oldTable=bp.match(/EXPECTED = \{\n[\s\S]*?\n\}/)?.[0];if(!oldTable)throw Error("baseline archive table");
 const newTable="EXPECTED = {\n"+C.originals.map(a=>"    "+a.id+": ("+a.bytes+', "'+a.sha256+'", "'+a.label+'"),').join("\n")+"\n}";
 const pub=change(bp,[
 ["scope","Phase-nine Seventh Sixth625 SOURCE02 preparation03","UpperTail Ten Refinement Sixth625 SOURCE02 preparation02",1],
 ["collector identity","e8-phase-nine-seventh-carry625-source03-first-collector01",C.slug,3],
 ["producer run","ORIGINAL_RUN = 52291667445","ORIGINAL_RUN = "+C.producer.run,1],
 ["producer job","ORIGINAL_JOB = 161716466617","ORIGINAL_JOB = "+C.producer.job,1],
 ["producer head",'ORIGINAL_HEAD = "cd5ca757368273cf2b8fe2ce8f07ef975b6a4306"','ORIGINAL_HEAD = "'+C.producer.head+'"',1],
 ["exact original archive table",oldTable,newTable,1],
 ["output prefix",'PREFIX = "reports/research/EightPhaseNineSeventhCarry625Source03/52291667445"','PREFIX = "'+C.output_prefix+'"',1],
 ["producer branch and workflow","e8-phase-nine-seventh-carry625-source-prepare03",C.producer.branch.replace(/^research\//,""),2],
 ["receipt-first original tuple","for aid in (18050235686, 18048084366):","for aid in ("+C.download_order.join(", ")+"):",1]
 ]);
 if(pub.reversed!==bp)throw Error("publisher exact inverse");
 const pp=G.textPin(pub.text),wf=change(bw,[
 ["scope","Phase-nine Seventh Sixth625 SOURCE02 preparation03 publication","UpperTail Ten Refinement Sixth625 SOURCE02 preparation02 publication",1],
 ["collector identity","e8-phase-nine-seventh-carry625-source03-first-collector01",C.slug,7],
 ["publisher directory","e8_phase_nine_seventh_carry625_source03_first_collector01_v1",C.control_dir.split("/").at(-1),4],
 ["publisher exact length","assert p.stat().st_size == 15256","assert p.stat().st_size == "+pp.bytes,1],
 ["publisher exact digest",C.baseline.publisher.sha256,pp.sha256,1]
 ]);
 if(wf.reversed!==bw)throw Error("workflow exact inverse");
 return{publisher:pub.text,workflow:wf.text,inverse:{schema:"p196.e8.upper-tail-source02-first-collector-exact-inverse.v1",publisher:{baseline:C.baseline.publisher,current:pp,groups:pub.groups},workflow:{baseline:C.baseline.workflow,current:G.textPin(wf.text),groups:wf.groups},all_forward_and_reverse_bytes_exact:true,limits_changed:0,archive_algorithm_changes:0,producer_success_guards_unchanged:true,explicit_receipt_first_preserved:true,intermediate_pins_computed_only:true}};
})
