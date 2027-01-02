function buildLiteral33RepairCore(x,H) {
 const clone=v=>JSON.parse(JSON.stringify(v)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const oldCat=JSON.parse(x.old_catalog),old=oldCat.sources[0],oldM=JSON.parse(x.old_manifest),ns=x.namespace;
 if(!x.source_utf8||!x.source_identity||!same(H(x.source_utf8),x.source_identity)||x.source_identity.git_blob===old.source_identity.git_blob)throw Error("Actual distinct fresh source required");
 if(!x.source_review||x.source_review.status!=="CLOSED_DISTINCT_ROOT_SOURCE_REVIEW_NATIVE_PENDING"||!x.source_review.PEER||!x.source_review.PEER.git_blob)throw Error("Actual closed Root source review required before assembly");
 if(x.driver!==old.imported_audit_source_utf8||!same(H(x.driver),old.imported_audit_source_identity))throw Error("Literal imported driver changed");
 const imports=[...x.source_utf8.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(q=>q[1].trim().split(/\s+/));
 const directives=[...x.source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(q=>q[1]);
 if(!same(imports,old.imports)||!same(directives,old.literal_audit_directives))throw Error("Import/audit interface changed");
 const cat=clone(oldCat),t=cat.sources[0];
 t.source_identity=x.source_identity;t.full_source_utf8=x.source_utf8;t.predecessor=x.predecessor;t.source_review=x.source_review;
 t.original_catalog_sequence=null;t.full_topological_sequence=1;t.native_entries_at_preparation=0;t.entry_kind="FRESH_ORIGINAL_FIRST_COMPILATION";
 cat.qualification="Fresh measured canonical-stage33 proof-resource repair with closed source review; all four copied qualifications and the literal three-contract imported driver remain unchanged. Consumed c056 is retained only as original rejection history.";
 const catalog=JSON.stringify(cat,null,2)+"\n";
 const specMatch=x.old_controller.match(/^TARGET_SPECS = json.loads\(r'''([\s\S]*?)'''\)/m);
 if(!specMatch)throw Error("Exact TARGET_SPECS block absent");
 const specs=JSON.parse(specMatch[1]);if(specs.length!==1||!same(specs[0].source,old.source_identity))throw Error("Wrong executed source specification");
 specs[0].source=x.source_identity;specs[0].predecessor=x.predecessor;
 const exclusions=oldM.excluded_prior_source_ids.slice();
 if(exclusions.includes(old.source_identity.git_blob)||exclusions.includes(x.source_identity.git_blob))throw Error("Wrong consumed/fresh exclusion boundary");
 exclusions.push(old.source_identity.git_blob);
 const line=x.old_controller.match(/^EXCLUDED_PRIOR_SOURCES = \(([^\n]*)\)$/m);
 if(!line||!same(JSON.parse("["+line[1]+"]"),oldM.excluded_prior_source_ids))throw Error("Executed exclusions differ");
 const oldSlug=oldM.prefix.split("/").pop(),oldBegin=oldM.root_binding_details.admission_delimiters.begin,oldEnd=oldM.root_binding_details.admission_delimiters.end;
 const spans=[];let controller=x.old_controller;
 function one(before,after,name){if(controller.split(before).length!==2)throw Error(name+": nonunique basis");spans.push({name,before,after});controller=controller.replace(before,after);}
 one('PREFIX = '+JSON.stringify(oldM.prefix),'PREFIX = '+JSON.stringify(ns.prefix),"live prefix");
 one('ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+oldSlug+'-" + RUN)','ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+ns.slug+'-" + RUN)',"temporary root");
 one('CLAIM_MARKER = '+JSON.stringify(oldM.claim_marker),'CLAIM_MARKER = '+JSON.stringify(ns.marker),"live reservation marker");
 one('TARGET_SOURCES = ("'+old.source_identity.git_blob+'",)','TARGET_SOURCES = ("'+x.source_identity.git_blob+'",)',"fresh selected source");
 one('ROOT_ADMISSION_BEGIN = '+JSON.stringify(oldBegin),'ROOT_ADMISSION_BEGIN = "<!-- '+ns.admission+' -->"',"admission begin");
 one('ROOT_ADMISSION_END = '+JSON.stringify(oldEnd),'ROOT_ADMISSION_END = "<!-- /'+ns.admission+' -->"',"admission end");
 one(line[0],"EXCLUDED_PRIOR_SOURCES = ("+exclusions.map(v=>JSON.stringify(v)).join(", ")+")","append consumed c056 exclusion");
 one(specMatch[0],"TARGET_SPECS = json.loads(r'''"+JSON.stringify(specs,null,2)+"''')","exact fresh source and measured predecessor metadata");
 one('    name = "'+oldSlug+'-" + RUN + "-" + label','    name = "'+ns.slug+'-" + RUN + "-" + label',"artifact uploader namespace");
 let inverse=controller;for(const s of [...spans].reverse()){if(inverse.split(s.after).length!==2)throw Error("Nonunique inverse");inverse=inverse.replace(s.after,s.before);}if(inverse!==x.old_controller)throw Error("Controller inverse differs");
 const rendererSpans=[];let renderer=x.old_renderer;
 function rOne(before,after,name){if(renderer.split(before).length!==2)throw Error(name+": nonunique renderer basis");rendererSpans.push({name,before,after});renderer=renderer.replace(before,after);}
 rOne(H(x.old_controller).git_blob,H(controller).git_blob,"exact selected controller");
 rOne(old.source_identity.git_blob,x.source_identity.git_blob,"fresh selected source");
 rOne(oldBegin,"<!-- "+ns.admission+" -->","admission begin");
 rOne(oldEnd,"<!-- /"+ns.admission+" -->","admission end");
 const workflow=x.old_workflow.split(oldSlug).join(ns.slug).split(oldM.workflow_job_name).join(ns.job);
 return{catalog,controller,renderer,workflow,exclusions,controller_delta:{basis:H(x.old_controller),successor:H(controller),spans,forward_inverse_exact:true},renderer_delta:{basis:H(x.old_renderer),successor:H(renderer),spans:rendererSpans},workflow_replacements:[{before:oldSlug,after:ns.slug,occurrences:x.old_workflow.split(oldSlug).length-1},{before:oldM.workflow_job_name,after:ns.job,occurrences:x.old_workflow.split(oldM.workflow_job_name).length-1}]};
}
