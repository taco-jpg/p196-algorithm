function generate(c,baselinePublisher,baselineWorkflow,hash){
 const inverse={publisher:[],workflow:[]};
 function change(s,kind,label,oldText,newText,n){const count=s.split(oldText).length-1;if(count!==n)throw Error(label+" count "+count+" != "+n);inverse[kind].push({label,old:oldText,new:newText,count});return s.split(oldText).join(newText);}
 let p=baselinePublisher;
 const pub=[
 ["description","Preserve exact successful Leading7/16 Crop623 SOURCE02 preparation artifacts as immutable Git objects only.","Preserve exact failed PostSeven Foundation624 intake01 metadata artifacts as immutable Git objects only.",1],
 ["collector_slug","e8-seven-sixteen-crop623-source02-first-collector01",c.slug,3],
 ["producer_run","52240269960",String(c.producer.run),2],
 ["producer_job","161547895026",String(c.producer.job),1],
 ["producer_head","a98051ca29bdabad39b9e4a951db62a464f5e650",c.producer.head,1],
 ["expected_archives","    18027817249: (488, \"ce8a3b28fed57d7ee0bf49e15e63eb18e746a72a840369036602d0e7bdf335af\", \"original_upload_receipt\"),\n    18027981979: (8679648, \"06896fb4b683b1721978ebd61a9f7dedf05de6dce6e6b088155e0c8b1f0e5b51\", \"original_output\"),",c.selected_originals.map(x=>"    "+x.id+": ("+x.bytes+", "+JSON.stringify(x.sha256)+", "+JSON.stringify(x.label)+"),").join("\n"),1],
 ["original_prefix","reports/research/EightSevenSixteenCrop623Source02/",c.prefix.slice(0,c.prefix.lastIndexOf("/")+1),1],
 ["producer_conclusion","original[\"conclusion\"] == \"success\"","original[\"conclusion\"] == \"failure\"",1],
 ["producer_slug","e8-seven-sixteen-crop623-source-prepare02","e8-postseven-after-foundation624-intake01",2],
 ["producer_job_conclusion","jobs[\"jobs\"][0][\"conclusion\"] == \"success\"","jobs[\"jobs\"][0][\"conclusion\"] == \"failure\"",1],
 ["download_order","for aid in (18027817249, 18027981979):","for aid in ("+c.selected_originals.map(x=>x.id).join(", ")+"):",1]
 ];
 for(const [label,o,n,count]of pub)p=change(p,"publisher",label,o,n,count);
 const pp=hash(p);let w=baselineWorkflow;
 const wf=[
 ["display_name","E8 immutable original successful Leading7/16 Crop623 SOURCE02 publication","E8 immutable original failed PostSeven Foundation624 intake01 diagnostic publication",1],
 ["collector_slug","e8-seven-sixteen-crop623-source02-first-collector01",c.slug,8],
 ["control_directory","research/ci/e8_seven_sixteen_crop623_source02_first_collector01_v1",c.control_dir,4],
 ["publisher_bytes","p.stat().st_size == 15211","p.stat().st_size == "+pp.bytes,1],
 ["publisher_sha256","58db2541d899e3fb812f200eb7652e272ec4b589e66cb1931a08cdc395eb493e",pp.sha256,1]
 ];
 for(const [label,o,n,count]of wf)w=change(w,"workflow",label,o,n,count);
 function reverse(x,list){for(const q of list.slice().reverse()){if(x.split(q.new).length-1!==q.count)throw Error("inverse "+q.label);x=x.split(q.new).join(q.old);}return x;}
 if(reverse(p,inverse.publisher)!==baselinePublisher||reverse(w,inverse.workflow)!==baselineWorkflow)throw Error("whole inverse mismatch");
 return {publisher:p,workflow:w,inverse,publisher_pin:pp,workflow_pin:hash(w),only_literal_substitutions:true};
}
