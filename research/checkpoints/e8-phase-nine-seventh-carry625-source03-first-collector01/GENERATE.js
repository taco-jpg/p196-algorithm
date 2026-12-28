(function generateSeventhSource03Collector(bp,bw,C,G){
 if(G.textPin(bp).git_blob!==C.baseline.publisher.git_blob||G.textPin(bw).git_blob!==C.baseline.workflow.git_blob)throw Error("executed baseline");
 function change(s,gs){const rs=[];for(const[label,before,after,n]of gs){if(s.split(before).length-1!==n)throw Error("forward "+label);const input=G.textPin(s);s=s.split(before).join(after);rs.push({label,before,after,occurrences:n,input,output:G.textPin(s)});}let back=s;for(const r of [...rs].reverse()){if(back.split(r.after).length-1!==r.occurrences)throw Error("reverse "+r.label);back=back.split(r.after).join(r.before);}return{text:s,groups:rs,reverse:back};}
 const table=bp.match(/EXPECTED = \{\n[\s\S]*?\n\}/)[0],next="EXPECTED = {\n"+C.originals.map(a=>'    '+a.id+': ('+a.bytes+', "'+a.sha256+'", "'+a.label+'"),').join("\n")+"\n}";
 const p=change(bp,[
 ["scope","Upper-tail Ten Refinement Sixth625 SOURCE01 preparation","Phase-nine Seventh Sixth625 SOURCE02 preparation03",1],
 ["collector identity","e8-upper-tail-ten-sixth625-source01-first-collector01",C.slug,3],
 ["producer run","ORIGINAL_RUN = 52281749745","ORIGINAL_RUN = "+C.producer.run,1],
 ["producer job","ORIGINAL_JOB = 161683473011","ORIGINAL_JOB = "+C.producer.job,1],
 ["producer head",'ORIGINAL_HEAD = "3a47ae7fcdb3a7d471b545add9ed1d9af7b5d2df"','ORIGINAL_HEAD = "'+C.producer.head+'"',1],
 ["exact originals",table,next,1],
 ["output prefix",'PREFIX = "reports/research/EightUpperTailTenSixth625Source01/52281749745"','PREFIX = "'+C.output_prefix+'"',1],
 ["producer branch/workflow","e8-upper-tail-ten-sixth625-source-prepare01","e8-phase-nine-seventh-carry625-source-prepare03",2],
 ["receipt-first tuple","for aid in (18046165387, 18045242956):","for aid in ("+C.download_order.join(", ")+"):",1]]);
 if(p.reverse!==bp)throw Error("publisher inverse");
 const pp=G.textPin(p.text),w=change(bw,[
 ["scope","Upper-tail Ten Refinement Sixth625 SOURCE01 publication","Phase-nine Seventh Sixth625 SOURCE02 preparation03 publication",1],
 ["collector identity","e8-upper-tail-ten-sixth625-source01-first-collector01",C.slug,7],
 ["publisher directory","e8_upper_tail_ten_sixth625_source01_first_collector01_v1",C.control_dir.split("/").at(-1),4],
 ["publisher length","assert p.stat().st_size == 15237","assert p.stat().st_size == "+pp.bytes,1],
 ["publisher digest",C.baseline.publisher.sha256,pp.sha256,1]]);
 if(w.reverse!==bw)throw Error("workflow inverse");
 return{publisher:p.text,workflow:w.text,inverse:{schema:"p196.e8.seventh-source03-first-collector-exact-inverse.v1",publisher:{baseline:C.baseline.publisher,current:pp,groups:p.groups},workflow:{baseline:C.baseline.workflow,current:G.textPin(w.text),groups:w.groups},all_forward_and_reverse_bytes_exact:true,limits_changed:0,archive_algorithm_changes:0,producer_success_guards_unchanged:true,explicit_receipt_first_preserved:true,intermediate_pins_computed_only:true}};
})
