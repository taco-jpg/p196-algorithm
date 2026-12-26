function buildOriginalMemberBindings(I,U,G){
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),checks=[],specs=[],unique=new Map();
 const need=(id,x)=>{checks.push({id,status:x?"PASS":"FAIL"});if(!x)throw Error(id);};
 const bind=(f,local)=>{const q=pin(f.content);need("auth:"+local,q.git_blob===f.sha);return{commit:f.commit,path:f.path,...q,local_file:local};};
 for(const {key,short,index}of I.selection){
  const car=I.carriers[key],module="P196.Actual196NongrowthAdjacency."+short;
  const fm=JSON.parse(car.fileManifest.content),manifest=JSON.parse(car.memberManifest.content),report=JSON.parse(car.report.content);
  const src=I.moduleFiles[short].source,aud=I.moduleFiles[short].audit,ac=JSON.parse(I.moduleFiles[short].accepted.content);
  const sp=pin(src.content),ap=pin(aud.content);
  need(short+"_source_accepted",sp.sha256===ac.source_sha256&&sp.bytes===ac.source_bytes&&src.sha===sp.git_blob&&aud.sha===ap.git_blob);
  const imports=[...src.content.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
  const names=["artifact-bindings.json","dependency-context.json","actual-run-identity.json","native-attempt-result.json","accepted-targets.json","actual-target-files/"+module.replaceAll(".","/")+".lean","actual-target-files/"+module.replaceAll(".","/")+".olean","actual-imported-audits/ImportedAudit"+index+".lean.txt","accepted-modules/"+module+".json"];
  for(const kind of ["compile","replay","audit"]){const n=String(index).padStart(2,"0")+"-"+kind;names.push("stages/"+n+".json","stages/"+n+".started.json","logs/"+n+".log");}
  const members=names.map(n=>{const z=fm.files["members/"+n];need(short+"_manifest:"+n,!!z&&z.role==="unchanged-original-zip-member");if(n!=="artifact-bindings.json")need(short+"_original_pin:"+n,manifest.files[n]?.bytes===z.bytes&&manifest.files[n]?.sha256===z.sha256);return{member:n,commit:car.commit,path:car.prefix+"/members/"+n,bytes:z.bytes,sha256:z.sha256,git_blob:z.git_blob,local_file:"original-members/"+key+"/"+n};});
  const get=n=>members.find(x=>x.member===n);
  const reportChecks=[{path:["schema"],value:report.schema},{path:["status"],value:report.status},{path:["checks_failed"],value:0},{path:["blockers"],value:[]}];
  const container=key==="boundary"?"selected_modules":key==="outer"?"modules":"accepted_modules";
  const j=report[container].findIndex(x=>x.module===module);need(short+"_intake_selected",j>=0);
  for(const role of["source","audit","object"]){const field=key==="returned"?"original_"+role:role,n=report[container][j][field],expected=get(role==="source"?names[5]:role==="object"?names[6]:names[7]);reportChecks.push({path:[container,j,field],value:n});need(short+"_intake_"+role,n.bytes===expected.bytes&&n.sha256===expected.sha256&&n.git_blob===expected.git_blob);}
  if(key==="boundary")reportChecks.push({path:["original_native_head"],value:fm.original.head_sha},{path:["original_native_run_id"],value:fm.original.run_id},{path:["core_validator_invocations"],value:1});
  else if(key==="outer")reportChecks.push({path:["original"],value:fm.original},{path:["core_invocation","core_invocation"],value:1});
  else reportChecks.push({path:["original"],value:fm.original},{path:["restore_ready"],value:true},{path:["intake_invocations"],value:1});
  for(const t of reportChecks){let x=report;for(const k of t.path)x=x[k];need(short+"_report_value:"+t.path.join("."),eq(x,t.value));}
  const spec={expected:{module,run_id:fm.original.run_id,run_attempt:1,source_commit:fm.original.head_sha,original_source_packet_commit:ac.original_source_packet_commit,target_index:index,source:sp,audit:ap,imports,source_imports:imports,endpoints:ac.endpoints},original:fm.original,original_cohort_status:"STANDALONE_ACCEPTED_ALL_TARGETS",carrier:{commit:car.commit,prefix:car.prefix},archive:{bytes:fm.original_archive_bytes,sha256:fm.original_archive_sha256,computed_git_blob:fm.computed_original_zip_git_blob,whole_blob_stored:false,original_artifact_acquisitions:fm.original_artifact_acquisitions},intake_review:bind(car.report,"original-members/"+key+"/INTAKE_REVIEW.json"),intake_assertions:reportChecks,file_manifest:bind(car.fileManifest,"original-members/"+key+"/FILE_MANIFEST.json"),transport_receipt:bind(car.transport,"original-members/"+key+"/TRANSPORT_RECEIPT.json"),members,source_member:get(names[5]),object:get(names[6]),audit_member:get(names[7]),accepted_module:get(names[8]),manifest:get(names[0]),dependency_context:get(names[1]),run_identity:get(names[2]),native_result:get(names[3]),cohort_receipt:get(names[4]),stage_receipts:["compile","replay","audit"].map(k=>get("stages/"+String(index).padStart(2,"0")+"-"+k+".json")),stage_started:["compile","replay","audit"].map(k=>get("stages/"+String(index).padStart(2,"0")+"-"+k+".started.json")),stage_logs:["compile","replay","audit"].map(k=>get("logs/"+String(index).padStart(2,"0")+"-"+k+".log")),trace:null,canonical_replay_key:null};
  need(short+"_object_accepted",ac.object.bytes===spec.object.bytes&&ac.object.sha256===spec.object.sha256);
  for(const z of [...members,spec.intake_review,spec.file_manifest,spec.transport_receipt]){const previous=unique.get(z.local_file);need(short+"_unique_binding:"+z.local_file,!previous||previous.git_blob===z.git_blob);unique.set(z.local_file,z);}
  specs.push(spec);
 }
 const grafts=[...unique.values()].map(z=>({path:z.local_file,bytes:z.bytes,sha256:z.sha256,git_blob:z.git_blob,origin_commit:z.commit,origin_path:z.path,role:"previously-intaken-original-member-or-evidence"}));
 return{descriptor:{schema:"p196-affine-nine-original-member-restoration-v1",status:"BOUND_PREVIOUSLY_INTAKEN_ORIGINAL_BYTES",selected_modules:specs.map(s=>s.expected.module),new_original_acquisitions:0,new_intake_invocations:0,new_proof_commands:0,whole_archive_reconstruction:false,modules:specs},grafts,checks};
}
