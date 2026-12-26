
const cfg=load("UniversalCoreConfig"),base=load("UniversalBaseCenterPairPacketParsed"),files=load("UniversalPayloadPrecheck"),spec=JSON.parse(files["input.json"]);
const report=load("UniversalAuthorStaticReportPartial");
function A(ok,name){if(!ok)throw Error("Static check failed: "+name);report.checks.push({name,passed:true});}
function E(a,b,name){A(canon(a)===canon(b),name);}
const meta=JSON.parse(load("UniversalOwner:metadata").structuredContent.content),short=cfg.module.split(".").pop();
const source=files["sources/"+short+".lean.txt"],audit=files["audits/"+short+".lean.txt"],row=spec.modules[0];
E(source,load("UniversalOwner:source").structuredContent.content,"Source exact owner readback");
E(audit,load("UniversalOwner:audit").structuredContent.content,"Audit exact owner readback");
E(textPin(source),meta.source,"Source complete bytes SHA256 Git identity");
E(textPin(audit),meta.audit,"Audit complete bytes SHA256 Git identity");
for(const k of ["module","imports","endpoints","audit_header","type_examples","audit_layout"])E(row[k],meta[k],"Complete metadata field "+k);
E(row.source.original_commit,cfg.source_owner,"Current source immutable owner");
E(row.audit.original_commit,cfg.source_owner,"Current audit immutable owner");
E(row.source.original_path,cfg.source_directory+"/"+short+".lean.txt","Current source exact owner path");
E(row.audit.original_path,cfg.source_directory+"/ImportedAudit.lean.txt","Current audit exact owner path");
E(row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(x=>"#print axioms "+x+"\n").join(""),audit,"Batched imported audit reconstruction");
A((audit.match(/^example(?:\s|$)/gm)||[]).length===1,"Exactly one literal full type example");
A((audit.match(/^#print axioms /gm)||[]).length===1,"Exactly one named axiom request");
E(source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),row.imports,"Literal current source direct imports");
E(row.imports,[cfg.ordinary_center,cfg.phase],"Exact two semantic direct imports");
for(const[p,s]of Object.entries(load("UniversalCoreSourcePacket").files))E(files["owner-material/"+short+"/"+p],s,"Complete source owner packet body "+p);
const sourceReviewRaw=load("UniversalOwner:review").structuredContent.content,sourceReview=JSON.parse(sourceReviewRaw);
E(files[row.source_review.local_review_path],sourceReviewRaw,"Independent source review exact full raw");
E(textPin(sourceReviewRaw).git_blob,cfg.source_review_blob,"Independent source review actual blob");
A(sourceReview.independent_check_count===298&&sourceReview.mathematical_finding_count===26,"Independent source review full298 plus26");
E(row.source_review.source_sha256,textPin(source).sha256,"Review summary source binding");
E(row.source_review.audit_sha256,textPin(audit).sha256,"Review summary audit binding");
E(row.source_review.review_artifact.sha256,textPin(sourceReviewRaw).sha256,"Review summary raw binding");
E(spec.source_review,{...row.source_review,source_review_count:1},"Top-level and module source review consistency");
E(JSON.parse(files["source-review.json"]),spec.source_review,"Payload source review summary consistency");
E(row.source_review.controller_authorship,"verification_route","Controller authored by verification_route");
E(row.source_review.independent_controller_reviewer,"root","Independent controller review assigned Root");
E(row.source_review.source_authorship,"direct196_frontier","Source authorship Direct");
const originalLedger=load("UniversalOrdinaryOriginalLedgerParsed"),centers=originalLedger.accepted_imports;
const phase=load("PhaseFiveCoreActualAcceptedImport"),previous=JSON.parse(base.files["input.json"]);
E(spec.center_batch_acceptances,centers,"Both original center descriptors preserved verbatim");
E(spec.phase5_core_acceptances,[phase],"Original Phase5 descriptor preserved verbatim");
E(files["original-intakes/ExitCentersR1.json"],load("UniversalOrdinaryOriginalLedgerBody"),"Full center intake ledger verbatim");
E(files["original-intakes/Phase5CCenterCore.json"],load("PhaseFiveCoreActualDurableBody"),"Full Phase5 intake ledger verbatim");
E(spec.expected_center_original_dependencies,previous.expected_all_dependencies,"Original center three-import map unchanged");
E(centers[0].original_dependencies,centers[1].original_dependencies,"Both centers have same original old3 context");
E(phase.original_dependencies,spec.expected_foundation_dependencies,"Phase original Foundation identity exact");
E(spec.nine_tail_acceptances,previous.nine_tail_acceptances,"NineTail descriptor untouched");
E(spec.mirrored_acceptances,previous.mirrored_acceptances,"MirroredTail descriptor untouched");
for(const p of [...spec.nine_tail_acceptances,...spec.mirrored_acceptances,...centers,phase]){
 const label=p.module;
 const refs=[...Object.values(p.files),...Object.values(p.module_files),p.source,p.object,...(p.original_root_result?[p.original_root_result]:[])];
 for(const[rindex,r]of refs.entries()){
  E(Object.keys(r).sort(),["bytes","commit","encoding","path","sha256"],label+" strict descriptor keys "+rindex);
  E(r.commit,p.carrier_commit,label+" exact carrier "+rindex);
  E(r.encoding,"raw",label+" raw encoding "+rindex);
  A(r.path.startsWith(p.publication_root+"/"),label+" original root path "+rindex);
  A(Number.isInteger(r.bytes)&&r.bytes>=0&&/^[a-f0-9]{64}$/.test(r.sha256),label+" byte and hash pin "+rindex);
 }
 E(p.source.sha256,p.expected_source_sha256,label+" source pin matches original receipt");
 E(p.module_files["ImportedAudit.lean"].sha256,p.expected_audit_sha256,label+" audit pin matches original receipt");
 A(p.expected_endpoints.length===p.expected_type_examples.length,label+" complete intended types retained");
 E(textPin(p.expected_audit_header+p.expected_type_examples.join("\n")+"\n"+p.expected_endpoints.map(x=>"#print axioms "+x+"\n").join("")).sha256,p.expected_audit_sha256,label+" original full audit hash");
 E(spec.expected_all_dependencies[p.module],identity(p),label+" exact copied identity map");
}
E(centers.map(p=>p.original_batch_index),[0,1],"Both original batch indices retained");
E(centers.map(p=>p.required_restoration_mode),["ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX","ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX"],"Original accepted-prefix restoration mandatory");
E(centers.map(p=>p.original_module_order),[[cfg.mirror_center,cfg.ordinary_center],[cfg.mirror_center,cfg.ordinary_center]],"Complete original two-target order retained");
E(centers.map(p=>p.prior_target_module_indices),[[],[0]],"Exact original prior index lists");
E(centers[0].expected_prior_targets,[],"Index zero original empty prefix");
E(centers[1].expected_prior_targets,[{module:cfg.mirror_center,source_sha256:centers[0].source.sha256,object_sha256:centers[0].object.sha256,result_sha256:centers[0].module_files["result.json"].sha256}],"Index one prefix binds exact accepted index zero");
E(centers[0].original_root_result,centers[1].original_root_result,"One complete root result shared by both originals");
for(const k of ["carrier_commit","publication_root","source_commit","workflow_run"])E(centers[0][k],centers[1][k],"Same original center batch "+k);
const rootResult=JSON.parse(load("UniversalOrdinaryOriginalRootResult").structuredContent.content);
E(rootResult.accepted_modules.map(x=>x.module),[cfg.mirror_center,cfg.ordinary_center],"Genuine root accepted order");
E(rootResult.status,"TWO_MODULES_TWO_ENDPOINTS_PASS","Genuine complete center batch status");
A(rootResult.native_processes===6&&rootResult.dependency_compilations===0&&rootResult.dependency_replays===0,"Original center root six stages zero old");
for(let i=0;i<2;i++){
 const r=rootResult.accepted_modules[i],p=centers[i];
 E(r.source_sha256,p.source.sha256,"Original center root source index "+i);
 E(r.object_sha256,p.object.sha256,"Original center root object index "+i);
 E(r.result_sha256,p.module_files["result.json"].sha256,"Original center root result index "+i);
 E(r.explicit_type_examples,p.expected_type_examples,"Original center root complete intended type index "+i);
}
store("UniversalAuthorStaticReportPartial",report);
return {checks:report.checks.length};
