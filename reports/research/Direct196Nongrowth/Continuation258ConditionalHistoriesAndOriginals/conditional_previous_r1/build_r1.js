function buildR1(i) {
 const u=eval(i.utilities), pin=u.pin, p=JSON.parse(i.original_packet), checks=[];
 const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name)};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("original packet pin",eq(pin(i.original_packet),i.original_pin));
 ck("full11/full16",eq(p.argument_counts,[11,16])&&p.full_endpoint_count===2);
 ck("complete original26",Object.keys(p.files).length===26);
 for(const[n,f]of Object.entries(p.files))ck("original:"+n,eq(pin(f.content),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}));
 const sp="generic/NongrowingConditionalPreviousColumn.lean.txt",ap="actual/ElevenSixFourteenActualNongrowingConditionalPrevious.lean.txt";
 const old=p.files[sp].content;
 const edits=[{old:"hPoint.2.1 (by rw [hEtaZero]; decide)",current:"hPoint.2.1 (by rw [hEtaZero])"},{old:"hPoint.2.2 (by rw [hEtaOne]; decide)",current:"hPoint.2.2 (by rw [hEtaOne])"}];
 let source=old;
 for(const[n,e]of edits.entries()){ck("forward unique"+n,source.split(e.old).length===2);source=source.replace(e.old,e.current)}
 let inverse=source;
 for(const[n,e]of edits.entries()){ck("inverse unique"+n,inverse.split(e.current).length===2);inverse=inverse.replace(e.current,e.old)}
 ck("whole inverse",inverse===old);ck("sixteen bytes deleted",pin(old).bytes-pin(source).bytes===16);
 const od=u.declarations(old),nd=u.declarations(source);
 ck("declaration set",eq(Object.keys(od),Object.keys(nd)));
 for(const n of Object.keys(od)){ck("header:"+n,od[n].header===nd[n].header);if(od[n].private)ck("private proof:"+n,od[n].text===nd[n].text)}
 const gm=JSON.parse(p.files["generic/ENDPOINTS.json"].content),am=JSON.parse(p.files["actual/ENDPOINTS.json"].content);
 ck("full11 header",gm.complete_public_header===nd[gm.endpoint].header&&u.args(nd[gm.endpoint].header,gm.endpoint).length===11);
 ck("full16 source exact",pin(p.files[ap].content).git_blob==="6921e703264bfa92a061887f1feb35908b988f2d"&&am.public_argument_count===16);
 ck("old metadata pin",eq(gm.source,pin(old)));
 const oldmeta=JSON.stringify(gm);gm.source=pin(source);const restored=JSON.parse(JSON.stringify(gm));restored.source=pin(old);
 ck("metadata inverse",JSON.stringify(restored)===oldmeta);
 ck("generic audit unchanged",pin(p.files["generic/ImportedAudit.lean.txt"].content).git_blob==="ec69844807622962f1b70c49e0372c2061eded97");
 ck("actual audit unchanged",pin(p.files["actual/ImportedAudit.lean.txt"].content).git_blob==="7438a94ce87efdffa5c534f7c9f937085fab5be8");
 ck("trailing tactics removed",!source.includes("rw [hEtaZero]; decide")&&!source.includes("rw [hEtaOne]; decide"));
 ck("final newline",source.endsWith("\n"));
 const delta={schema:"p196-conditional-previous-r1-proof-delta-v1",source_author:"verification_route",origin:"direct196_frontier independent static review",classification:"PRE_NATIVE_STATIC_REPAIR_NO_NATIVE_FAILURE_CLAIM",original_packet:i.original_pin,original_source:pin(old),current_source:pin(source),edits,removed_bytes:16,whole_source_inverse:true,public_headers_unchanged:true,argument_counts:[11,16],audits_unchanged:true,actual_source_unchanged:true,original_author_artifacts:i.original_author_artifacts,new_native:0,host_execution:false};
 const findings=["Only two trailing ; decide spans are removed, eight bytes each.","Both complete public statements and argument lists are unchanged.","Every private helper body is unchanged.","Both full literal audits are unchanged.","The complete actual consumer source is unchanged.","The original26-file source packet remains embedded byte-exactly.","Current generic metadata changes only its source pin.","Static pre-native correction only; no native failure is claimed.","Parent/classifier native status remains pending as originally recorded."];
 const report={schema:"p196-conditional-previous-r1-author-data-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY",checks,passed:checks.length,failed:0,findings,findings_count:findings.length,modules:[gm,am],delta,native:0,host_execution:false};
 const files={};const add=(n,t)=>{if(files[n])throw Error("duplicate");files[n]={...pin(t),content:t}};
 add(sp,source);add("generic/ImportedAudit.lean.txt",p.files["generic/ImportedAudit.lean.txt"].content);add("generic/ENDPOINTS.json",JSON.stringify(gm,null,2)+"\n");
 add(ap,p.files[ap].content);add("actual/ImportedAudit.lean.txt",p.files["actual/ImportedAudit.lean.txt"].content);add("actual/ENDPOINTS.json",p.files["actual/ENDPOINTS.json"].content);
 add("SOURCE_REPAIR.json",JSON.stringify(delta,null,2)+"\n");add("AUTHOR_CHECKS.json",JSON.stringify(report,null,2)+"\n");add("history/OriginalSourcePacket.json",i.original_packet);
 const packet={schema:"p196-conditional-previous-column-pair-source-r1",status:"SOURCE_ONLY_AWAITING_INDEPENDENT_REVIEW_AND_NATIVE",source_author:"verification_route",modules:[gm,am],full_endpoint_count:2,argument_counts:[11,16],parent_source_packet:p.parent_source_packet,parent_classifier_status:p.parent_classifier_status,original_packet:i.original_pin,history_complete:true,files};
 return {packet:JSON.stringify(packet,null,2)+"\n",report:JSON.stringify(report,null,2)+"\n",source,delta:JSON.stringify(delta,null,2)+"\n"};
}