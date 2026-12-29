return function observe(H,sourceText,indexText,correspondenceText,reviewText,dossierText,terminalText,failurePin){
 const s=JSON.parse(sourceText),i=JSON.parse(indexText),c=JSON.parse(correspondenceText),r=JSON.parse(reviewText);
 const checks=[];function ck(label,pass){checks.push({label,pass:!!pass});if(!pass)throw Error(label);}
 function pinEq(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
 function bytesEq(a,b){return a.length===b.length&&a.every((v,k)=>v===b[k]);}
 function countEq(a,b){const x=Object.keys(a).sort(),y=Object.keys(b).sort();return JSON.stringify(x)===JSON.stringify(y)&&x.every(k=>a[k]===b[k]);}
 ck("SOURCE identity in INDEX",pinEq(H.pin(sourceText),i.packet));
 ck("Peer SOURCE identity",pinEq(H.pin(sourceText),r.source));
 ck("Peer INDEX identity",pinEq(H.pin(indexText),r.index));
 ck("Whole correspondence identity",pinEq(H.pin(correspondenceText),s.selected.whole_correspondence));
 ck("Available independent dossier identity",pinEq(H.pin(dossierText),r.completion_dossier));
 ck("Available observed terminal identity",pinEq(H.pin(terminalText),r.complete_observed_local_terminal));
 ck("Qualified independent SOURCE decision",r.decision==="PASS_FIXED_C44_SOURCE_ONLY_WITH_LOCAL_TRACE_CUSTODY_QUALIFICATION");
 ck("Detailed independent local trace remains unavailable",r.custody.unavailable_detailed_local_trace.currently_available===false&&r.custody.unavailable_detailed_local_trace.hosted_by_this_lane===false);
 ck("All 26 complete inline records present",s.records.length===26&&i.records.length===26);
 ck("Inline paths unique",new Set(s.records.map(x=>x.path)).size===26);
 for(const x of s.records){const y=i.records.find(t=>t.path===x.path);ck("Whole inline bytes: "+x.path,pinEq(H.pin(x.complete_utf8),x.identity));ck("INDEX join: "+x.path,!!y&&pinEq(x.identity,y.identity)&&x.mode===y.mode&&x.role===y.role);}
 ck("Two complete correspondence pairs",c.pairs.length===2);
 let forward=0,inverse=0;
 for(const p of c.pairs){
  for(const side of ["before","after"])ck("Whole "+p.role+" "+side,pinEq(H.pin(p[side].complete_utf8),p[side].identity));
  for(const dir of ["forward","inverse"]){const from=dir==="forward"?"before":"after",to=dir==="forward"?"after":"before";let cur=H.utf8(p[from].complete_utf8);
   for(let j=0;j<p[dir].length;j++){const e=p[dir][j],a=H.utf8(e.before),b=H.utf8(e.after),o=e.offset_utf8;ck(p.role+" "+dir+" preimage "+j,Number.isInteger(o)&&o>=0&&o+a.length<=cur.length&&bytesEq(cur.slice(o,o+a.length),a));const n=new Uint8Array(cur.length-a.length+b.length);n.set(cur.slice(0,o));n.set(b,o);n.set(cur.slice(o+a.length),o+b.length);cur=n;}
   ck(p.role+" whole "+dir+" result",bytesEq(cur,H.utf8(p[to].complete_utf8)));if(dir==="forward")forward+=p[dir].length;else inverse+=p[dir].length;
  }
 }
 ck("All twelve forward and inverse spans",forward===12&&inverse===12);
 const pp=c.pairs.find(x=>x.role==="C44-plan"),dp=c.pairs.find(x=>x.role==="C44-DATA");
 const pb=JSON.parse(pp.before.complete_utf8),pa=JSON.parse(pp.after.complete_utf8),db=JSON.parse(dp.before.complete_utf8),da=JSON.parse(dp.after.complete_utf8);
 ck("Selected complete plan",pinEq(pp.after.identity,s.selected.plan));ck("Selected complete DATA",pinEq(dp.after.identity,s.selected.DATA));
 ck("40 to 41 ordered parts",pb.parts.length===40&&pa.parts.length===41);for(let k=0;k<40;k++)ck("Literal prior part "+k,JSON.stringify(pb.parts[k])===JSON.stringify(pa.parts[k]));
 const old=db.request_template.inputs,now=da.request_template.inputs;ck("153 to 156 aliases",Object.keys(old).length===153&&Object.keys(now).length===156);for(const k of Object.keys(old))ck("Literal prior alias "+k,JSON.stringify(old[k])===JSON.stringify(now[k]));
 ck("Selected count maps agree by exact complete key/value set",countEq(s.counts,i.counts)&&countEq(s.counts,r.counts));
 ck("Prospective physical counts",s.counts.candidate_files===39016&&s.counts.physical_leaf_operations===20511&&s.counts.change_records===20510);
 ck("Selected fixed measurement",s.current_measurement.parts===41&&s.current_measurement.components===42&&s.current_measurement.aliases===156&&s.current_measurement.declared_input_bytes===152323517&&s.current_measurement.maximum_declared_input_bytes===31124752&&s.current_measurement.new_selected_implicit_tuples===0);
 for(const k of ["final_native31","final_docs32","final_candidate","final_counts","final_INPUT","authority","controller","actual_accounting","actual_generated_map","complete_final_fit","actual_runtime","native_credit"])ck("Unbound actual field "+k,s[k]===null);
 ck("Observer failure retained",failurePin.git_blob==="6a59f7b15f3c38c852351ea0d28f059fb53ecc66");
 return {schema:"p196.root301.C44-bounded-source-observer.v1",status:"PASS",checks,passed:checks.length,failed:0,source:H.pin(sourceText),index:H.pin(indexText),correspondence:H.pin(correspondenceText),independent_review:H.pin(reviewText),observer_failure:failurePin,qualification:"This bounded SOURCE observer supplements the qualified independent review. It does not replace the unavailable local detailed trace, execute the accounting worker, or accept a final candidate/native result. The earlier false count-map failure was solely object-key serialization order; exact key/value comparison is used only for count maps. Ordered parts and old aliases retain literal comparisons."};
};