(function deriveHeadsIntakeFailureCollector(B,C,G){
 const files={},edits={};function apply(file,input,groups){let s=input;const rows=[];for(const [label,from,to,count]of groups){const before=s,positions=[];let at=0;while((at=s.indexOf(from,at))!==-1){positions.push(at);at+=from.length;}if(!from||positions.length!==count)throw Error(label+" expected "+count+" got "+positions.length);for(let i=positions.length-1;i>=0;i--)s=s.slice(0,positions[i])+to+s.slice(positions[i]+from.length);rows.push({label,before_file:G.textPin(before),after_file:G.textPin(s),before:from,after:to,count,regions:positions.map((p,i)=>({before_start_utf16:p,before_end_utf16:p+from.length,after_start_utf16:p+i*(to.length-from.length),after_end_utf16:p+i*(to.length-from.length)+to.length}))});}files[file]=s;edits[file]={baseline:G.textPin(input),current:G.textPin(s),groups:rows};}
 const bc=JSON.parse(B.baselineConfig),slug=x=>x.replace(/^research\//,""),titleOld="Preserve exact failed q14 SOURCE03 native02 over Sixth625 artifacts as immutable Git objects only.",titleNew="Preserve exact failed Heads intake01 over Seam625 diagnostic artifacts as immutable Git objects only.";
 const oldBlock=B.baselinePublisher.slice(B.baselinePublisher.indexOf("EXPECTED = {"),B.baselinePublisher.indexOf("PREFIX = "));
 const block="EXPECTED = {\n"+C.selected_archives.map(a=>"    "+a.id+": ("+a.bytes+", "+JSON.stringify(a.sha256)+", "+JSON.stringify(a.label)+"),").join("\n")+"\n}\n";
 apply("publisher",B.baselinePublisher,[
 ["description",titleOld,titleNew,1],
 ["collector_namespace",slug(bc.branch),slug(C.branch),3],
 ["producer_run","ORIGINAL_RUN = "+bc.producer.run,"ORIGINAL_RUN = "+C.producer.run,1],
 ["producer_job","ORIGINAL_JOB = "+bc.producer.job,"ORIGINAL_JOB = "+C.producer.job,1],
 ["producer_head",bc.producer.head,C.producer.head,1],
 ["exact_original_archive_metadata",oldBlock,block,1],
 ["output_prefix",B.baselinePublisher.match(/^PREFIX = .*$/m)[0],"PREFIX = "+JSON.stringify(C.output_prefix),1],
 ["producer_namespace",slug(bc.producer.branch),slug(C.producer.branch),2],
 ["explicit_receipt_first_tuple","for aid in sorted(EXPECTED):","for aid in ("+C.original_acquisition_order.join(", ")+"):",1]
 ]);
 const pp=G.textPin(files.publisher);
 const oldSlug=slug(bc.branch),newSlug=slug(C.branch),oldDir=bc.control_directory,newDir=C.control_directory;
 const count=(s,t)=>s.split(t).length-1;
 apply("workflow",B.baselineWorkflow,[
 ["description","E8 immutable original failed q14 SOURCE03 native02 over Sixth625 result publication","E8 immutable original failed Heads intake01 over Seam625 diagnostic publication",1],
 ["collector_namespace",oldSlug,newSlug,count(B.baselineWorkflow,oldSlug)],
 ["current_control_path",oldDir,newDir,count(B.baselineWorkflow,oldDir)],
 ["publisher_exact_bytes","assert p.stat().st_size == "+bc.controls.publisher.bytes,"assert p.stat().st_size == "+pp.bytes,1],
 ["publisher_exact_SHA256",bc.controls.publisher.sha256,pp.sha256,1]
 ]);
 for(const [name,e]of Object.entries(edits)){let s=files[name];for(const group of e.groups.slice().reverse()){if(G.textPin(s).git_blob!==group.after_file.git_blob)throw Error("reverse stage "+group.label);for(const r of group.regions.slice().reverse()){if(s.slice(r.after_start_utf16,r.after_end_utf16)!==group.after)throw Error("reverse region "+group.label);s=s.slice(0,r.after_start_utf16)+group.before+s.slice(r.after_end_utf16);}if(G.textPin(s).git_blob!==group.before_file.git_blob)throw Error("reverse before "+group.label);}if(s!==B[name==="publisher"?"baselinePublisher":"baselineWorkflow"])throw Error("whole reverse "+name);}
 return {publisher:files.publisher,workflow:files.workflow,inverse:{schema:"p196.heads-seam625-intake01-first-diagnostic-collector01-exact-inverse.v1",status:"EXACT_ALL_POSITIONED_FORWARD_AND_REVERSE",files:edits,scope:"Fixed identities and deliberate fixed receipt-first iterator only; exact FAILURE run/job predicates, complete archive-loop body and all non-main definitions unchanged."},config_inverse:{schema:"p196.heads-seam625-intake01-first-diagnostic-collector01-config-inverse.v1",baseline:G.textPin(B.baselineConfig),current:G.textPin(JSON.stringify(C,null,2)+"\n"),before:B.baselineConfig,after:JSON.stringify(C,null,2)+"\n",historical_baseline_status_preserved:true}};
})