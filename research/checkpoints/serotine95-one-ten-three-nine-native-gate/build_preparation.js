
function pretty(value){ return JSON.stringify(value,null,2)+"\n"; }
function canonical(value){
  const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
  return JSON.stringify(norm(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
}
function clone(value){return JSON.parse(JSON.stringify(value));}
function patchText(state,before,after,label,count=1){
  const actual=state.text.split(before).length-1;
  if(actual!==count)throw new Error(label+": expected "+count+" matches, got "+actual);
  state.patches.push({ordinal:state.patches.length+1,label,occurrences:count,before,after});
  state.text=state.text.split(before).join(after);
}
function replayPatches(text,patches,inverse=false){
  const ps=inverse?[...patches].reverse():patches;
  for(const p of ps){
    const a=inverse?p.after:p.before,b=inverse?p.before:p.after;
    if(text.split(a).length-1!==p.occurrences)throw new Error("Ambiguous "+p.label);
    text=text.split(a).join(b);
  }return text;
}
function pythonRegions(text){
  const out={},top=[...text.matchAll(/^(def|class) ([A-Za-z_][A-Za-z0-9_]*)\b.*$/gm)];
  const guard=text.indexOf('if __name__=="__main__":');
  for(let i=0;i<top.length;i++){
    const m=top[i],end=i+1<top.length?top[i+1].index:guard;
    const body=text.slice(m.index,end);
    if(m[1]==="def")out[m[2]]=body;
    else{
      const methods=[...body.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\b.*$/gm)];
      for(let k=0;k<methods.length;k++)out[m[2]+"."+methods[k][1]]=body.slice(methods[k].index,k+1<methods.length?methods[k+1].index:body.length);
    }
  }return out;
}
function typesOf(source,audit,module){
  const publicTypes={},rawPublic={},rawExpanded={},expanded={};
  const ms=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)];
  for(const m of ms){const key=module+"."+m[1],end=source.indexOf(":=",m.index+m[0].length);if(end<0)throw new Error("Missing theorem body");rawPublic[key]=source.slice(m.index+m[0].length,end);publicTypes[key]=rawPublic[key].trim();}
  const es=[...audit.matchAll(/^example\b/gm)],names=Object.keys(publicTypes);
  if(es.length!==names.length)throw new Error("Audit cardinality");
  es.forEach((m,i)=>{const end=audit.indexOf(":=",m.index+m[0].length);rawExpanded[names[i]]=audit.slice(m.index+m[0].length,end);expanded[names[i]]=rawExpanded[names[i]].trim();});
  if(canonical(publicTypes)!==canonical(expanded))throw new Error("Full expanded type mismatch");
  return {publicTypes,expanded,rawPublic,rawExpanded,names};
}
function buildPreparation(cfg,base,records,H){
  if(records.length!==3)throw new Error("Three actual paired sources required");
  const foundation="P196.Foundations.LychrelDigitSums",files={},grafts=[],sourceReviews=[];
  const moduleTypes=[],targets=[];
  for(let i=0;i<records.length;i++){
    const r=records[i],s=r.source.content,a=r.audit.content,review=r.reviewJson;
    const sp=H.pin(s),ap=H.pin(a),rp=H.pin(r.review.content);
    if(r.source.sha!==sp.git_blob_sha1||r.audit.sha!==ap.git_blob_sha1||r.review.sha!==rp.git_blob_sha1)throw new Error("Git identity mismatch");
    const parsed=typesOf(s,a,r.module),endpoints=parsed.names;
    if(endpoints.length!==[2,4,4][i])throw new Error("Target endpoint count");
    if(review.schema!=="p196-independent-source-api-review-v1"||review.status!=="SOURCE_API_PASS_NATIVE_PENDING"||review.reviewed_commit!==r.pair||review.module!==r.module)throw new Error("Genuine source review contract");
    if(review.checks_failed!==0||review.blockers.length!==0||review.native_acceptance!==false||review.full_expanded_audit_matches_public_type_byte_for_byte!==true)throw new Error("Review status");
    if(canonical(review.endpoints)!==canonical(endpoints)||canonical(review.full_public_types)!==canonical(parsed.publicTypes)||canonical(review.full_expanded_types)!==canonical(parsed.expanded))throw new Error("Review full types");
    for(const [role,pin,path] of [["source",sp,r.sourceOriginPath],["audit",ap,r.auditOriginPath]]){
      const q=review[role];if(q.commit!==r.pair||q.path!==path||q.bytes!==pin.bytes||q.sha256!==pin.sha256||q.git_blob_sha1!==pin.git_blob_sha1)throw new Error("Review "+role+" role");
    }
    const imports=[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
    const expectedImports=i<2?[foundation]:[records[1].module];
    if(canonical(imports)!==canonical(expectedImports))throw new Error("Exact Foundation or preceding Nine import");
    const auditImports=[...a.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
    if(canonical(auditImports)!==canonical([r.module]))throw new Error("Audit import");
    const sourceCommands=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
    const auditCommands=[...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
    if(canonical(auditCommands)!==canonical(endpoints))throw new Error("Audit axiom order");
    const namespaces=[...s.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),ends=[...s.matchAll(/^end (.+)$/gm)].map(m=>m[1]);
    if(canonical(namespaces)!==canonical([r.module])||canonical(ends)!==canonical([r.module]))throw new Error("Namespace contract");
    const nstart=s.indexOf("namespace "+r.module+"\n"),nend=s.lastIndexOf("end "+r.module);
    for(const m of s.matchAll(/^#print axioms (.+)$/gm)){if(!(nstart<m.index&&m.index<nend))throw new Error("Axiom command placement");}
    const resolved=sourceCommands.map(c=>c.includes(".")?c:r.module+"."+c);
    if(canonical(resolved)!==canonical(endpoints))throw new Error("Source axiom normalization");
    const sourceFile="sources/"+r.module.split(".").pop()+".lean.txt",auditFile="sources/"+r.label+"ImportedAudit.lean.txt",reviewFile="reviews/"+r.label+".COMBINED_REVIEW.json";
    files[sourceFile]=s;files[auditFile]=a;files[reviewFile]=r.review.content;
    const reviewPin={commit:r.reviewCommit,path:r.reviewPath,bytes:rp.bytes,sha256:rp.sha256,git_blob:rp.git_blob_sha1,local_file:reviewFile};
    sourceReviews.push(reviewPin);
    targets.push({module:r.module,endpoints,source_origin_commit:r.pair,source_origin_path:r.sourceOriginPath,source_path:cfg.prefix+"/"+sourceFile,source_bytes:sp.bytes,source_sha256:sp.sha256,source_git_blob:sp.git_blob_sha1,audit_origin_commit:r.pair,audit_origin_path:r.auditOriginPath,audit_path:cfg.prefix+"/"+auditFile,audit_bytes:ap.bytes,audit_sha256:ap.sha256,audit_git_blob:ap.git_blob_sha1,imports,source_axiom_commands:sourceCommands,audit_axiom_commands:auditCommands,source_axiom_namespace:r.module,source_axiom_resolved_endpoints:resolved,explicit_imported_types:endpoints.length,original_source_review:reviewPin,source_or_audit_edited:false});
    moduleTypes.push({module:r.module,endpoints,full_public_types:parsed.publicTypes,full_expanded_types:parsed.expanded,raw_public_types:parsed.rawPublic,raw_expanded_types:parsed.rawExpanded,source_axiom_commands:sourceCommands,audit_axiom_commands:auditCommands,source_namespace:r.module,resolved_source_endpoints:resolved});
  }
  const descriptor=H.sha256(canonical(targets));
  const scope=clone(base.scope);
  Object.assign(scope,{schema:"p196-r126-one-ten-three-nine-fixed-three-scope-v1",status:"UNFROZEN",source_commit:null,activation_base:null,activation_branch:cfg.activation_branch,source_api_review:"SOURCE_API_PASS_NATIVE_PENDING",root_control_review:null,independent_control_review:null,targets,new_module_count:3,new_endpoint_count:10,old_module_count:1,new_native_stages:9});
  files["scope.json"]=pretty(scope);
  const project=clone(base.project);
  Object.assign(project,{schema:"p196-r126-one-ten-three-nine-project-closure-v1",new_module_count:3,new_endpoint_count:10,new_native_stages:9,new_modules:targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints})),project_order:[foundation,...targets.map(t=>t.module)],project_edges:Object.fromEntries([[foundation,[]],...targets.map(t=>[t.module,[...t.imports]])])});
  files["PROJECT_CLOSURE.json"]=pretty(project);
  files["FULL_TYPE_INVENTORY.json"]=pretty({schema:"p196-r126-one-ten-three-nine-full-types-v1",new_module_count:3,new_endpoint_count:10,modules:moduleTypes,all_complete_types_match:true,source_audit_edits:0});
  for(const name of ["ORIGINAL_GIT_BINDINGS.json","INTAKE.json","minimal-dependency-closure.json"]){files[name]=base.texts[name];}
  for(const name of ["original92-actual-evidence.tar.gz","original92_SHA256SUMS.json","original-foundation-acceptance.json","original_provider.py"]){
    const m=base.directory.find(x=>x.name===name);if(!m)throw new Error("Missing original Git graft "+name);
    grafts.push({path:name,git_blob:m.sha,bytes:m.size,origin_commit:cfg.baseline_commit,origin_path:cfg.baseline_prefix+"/"+name});
  }
  const pins={};
  for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","ORIGINAL_GIT_BINDINGS.json","INTAKE.json"]){const p=H.pin(files[name]);pins[name]={bytes:p.bytes,sha256:p.sha256};}
  const c={text:base.controller,patches:[]};
  patchText(c,'"""Inactive fixed gate: OldestPrefix; one module/two endpoints/Foundation only."""','"""Inactive fixed gate: OneTenThree + NineAncestor + TenAncestor; three modules/ten endpoints/one original Foundation."""',"fixed gate description");
  patchText(c,'WORK=TEMP/"r95-oldest-prefix-work"','WORK=TEMP/"r95-one-ten-three-nine-work"',"work directory");
  patchText(c,'EVIDENCE=TEMP/"r95-oldest-prefix-evidence"','EVIDENCE=TEMP/"r95-one-ten-three-nine-evidence"',"evidence directory");
  patchText(c,'SOURCE_PACKET="'+cfg.baseline_prefix+'"','SOURCE_PACKET="'+cfg.prefix+'"',"packet directory");
  patchText(c,'BRANCH="research/serotine95-oldest-prefix-native-20261224"','BRANCH="'+cfg.activation_branch+'"',"future activation branch");
  patchText(c,'WORKFLOW=".github/workflows/research-serotine95-oldest-prefix.yml"','WORKFLOW="'+cfg.active_workflow+'"',"future workflow path");
  const moduleBlock=base.controller.slice(base.controller.indexOf("EXPECTED_MODULES=["),base.controller.indexOf("EXPECTED_OLD_MODULES="));
  patchText(c,moduleBlock,"EXPECTED_MODULES="+JSON.stringify(targets.map(t=>t.module),null,1)+"\nEXPECTED_ENDPOINTS="+JSON.stringify(targets.flatMap(t=>t.endpoints),null,1)+"\n","exact target order");
  const descriptorLine=base.controller.match(/^TARGET_DESCRIPTOR_SHA=.+$/m)[0];
  patchText(c,descriptorLine,'TARGET_DESCRIPTOR_SHA="'+descriptor+'"',"target descriptor digest");
  const pinBlock=base.controller.slice(base.controller.indexOf("INPUT_PINS="),base.controller.indexOf("CONTROL_PATHS="));
  patchText(c,pinBlock,"INPUT_PINS="+JSON.stringify(pins,null,1)+"\n","metadata digests");
  const controlBlock=base.controller.slice(base.controller.indexOf("CONTROL_FILES=["),base.controller.indexOf("FREEZE_FIELDS="));
  const controlFiles=["scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","minimal-dependency-closure.json","original92_SHA256SUMS.json","original-foundation-acceptance.json","original_provider.py",cfg.controller,cfg.workflow,...sourceReviews.map(x=>x.local_file),"CONTROL_DELTA.json","FUNCTION_BINDINGS.json","AUTHOR_CHECKS.json","READINESS.json","CONTROL_REVIEW_CONTRACT.json","CHECKPOINT.md"];
  const executableFiles=controlFiles.filter(x=>!["scope.json","CONTROL_DELTA.json","FUNCTION_BINDINGS.json","AUTHOR_CHECKS.json","READINESS.json","CONTROL_REVIEW_CONTRACT.json","CHECKPOINT.md"].includes(x));
  patchText(c,controlBlock,"CONTROL_FILES="+JSON.stringify(controlFiles,null,1)+"\nEXECUTABLE_INPUT_FILES="+JSON.stringify(executableFiles,null,1)+"\n","complete source review and control inputs");
  patchText(c,'scope["schema"]=="p196-r126-oldest-prefix-fixed-one-scope-v1"','scope["schema"]=="p196-r126-one-ten-three-nine-fixed-three-scope-v1"',"scope schema");
  patchText(c,'scope["new_module_count"]==1 and scope["new_endpoint_count"]==2','scope["new_module_count"]==3 and scope["new_endpoint_count"]==10',"scope module and endpoint counts");
  patchText(c,'scope["old_module_count"]==1 and scope["new_native_stages"]==3','scope["old_module_count"]==1 and scope["new_native_stages"]==9',"scope stage count");
  patchText(c,'"BLOCKED: fixed oldest-prefix scope is not frozen"','"BLOCKED: fixed one-ten-three-nine scope is not frozen"',"inactive guard label");
  patchText(c,'review["schema"]=="p196-r126-oldest-prefix-control-review-v1"','review["schema"]=="p196-r126-one-ten-three-nine-control-review-v1"',"control review schema");
  patchText(c,'review["new_module_count"]==1 and review["new_endpoint_count"]==2','review["new_module_count"]==3 and review["new_endpoint_count"]==10',"control review counts");
  patchText(c,'review["old_module_count"]==1 and review["new_native_stages"]==3','review["old_module_count"]==1 and review["new_native_stages"]==9',"control stage count");
  patchText(c,'"controller":"prepare_oldest_prefix_gate.py"','"controller":"'+cfg.controller+'"',"controller review role");
  patchText(c,'"workflow":"research-serotine95-oldest-prefix.yml.txt"','"workflow":"'+cfg.workflow+'"',"workflow review role");
  patchText(c,'allowed_workflows={"research-serotine95-oldest-prefix.yml","research-serotine95-metadata.yml"}','allowed_workflows={"'+cfg.workflow.replace(".txt","")+'","research-serotine95-metadata.yml"}',"allowed future workflow");
  patchText(c,'(HERE/"research-serotine95-oldest-prefix.yml.txt").read_bytes()','(HERE/"'+cfg.workflow+'").read_bytes()',"exact workflow bytes guard");
  patchText(c,'project["schema"]=="p196-r126-oldest-prefix-project-closure-v1"','project["schema"]=="p196-r126-one-ten-three-nine-project-closure-v1"',"closure schema");
  patchText(c,'project["old_module_count"]==1 and project["new_module_count"]==1','project["old_module_count"]==1 and project["new_module_count"]==3',"closure module counts");
  patchText(c,'project["new_endpoint_count"]==2 and project["new_native_stages"]==3','project["new_endpoint_count"]==10 and project["new_native_stages"]==9',"closure endpoint and stage counts");
  patchText(c,'        assert index==0\n','        assert index in (0,1,2)\n',"all three genuine source review indices");
  patchText(c,'assert len(self.receipts)==3 and len(self.accepted)==1','assert len(self.receipts)==9 and len(self.accepted)==3',"complete acceptance cardinality");
  patchText(c,'"modules":self.accepted,"endpoint_count":2,"explicit_imported_types":2','"modules":self.accepted,"endpoint_count":10,"explicit_imported_types":10',"accepted endpoint and type counters");
  patchText(c,'"strict_compilations":1,"official_same_object_replays":1,"native_processes":3','"strict_compilations":3,"official_same_object_replays":3,"native_processes":9',"accepted native stage counters");
  patchText(c,'for index in range(1,2):','for index in range(1,4):',"collect all three actual imported audits");
  patchText(c,'"serotine95-oldest-prefix-context-"','"serotine95-one-ten-three-nine-context-"',"context artifact name");
  patchText(c,'("r95-oldest-prefix-preflight.log","r95-oldest-prefix-preparation.log","r95-oldest-prefix-native.log")','("r95-one-ten-three-nine-preflight.log","r95-one-ten-three-nine-preparation.log","r95-one-ten-three-nine-native.log")',"actual workflow log names");
  patchText(c,'bundle=TEMP/"r95-oldest-prefix-evidence.tar.gz"','bundle=TEMP/"r95-one-ten-three-nine-evidence.tar.gz"',"evidence bundle name");
  files[cfg.controller]=c.text;
  const w={text:base.workflow,patches:[]};
  patchText(w,"name: Verify Serotine95 oldest folded prefix obstruction","name: Verify Serotine95 OneTenThree, NineAncestor and TenAncestor","workflow title");
  patchText(w,"oldest-prefix","one-ten-three-nine","workflow branch paths and artifact names",w.text.split("oldest-prefix").length-1);
  patchText(w,"prepare_oldest_prefix_gate.py",cfg.controller,"workflow controller invocation",w.text.split("prepare_oldest_prefix_gate.py").length-1);
  patchText(w,"Check one reviewed module, two endpoints and genuine Foundation provenance","Check three reviewed modules, ten endpoints and genuine Foundation provenance","preflight label");
  patchText(w,"One strict compile, official same-object replay and two-type imported audit","Three strict compiles, official same-object replays and ten-type imported audits","native label");
  files[cfg.workflow]=w.text;
  for(const [original,state] of [[base.controller,c],[base.workflow,w]]){if(replayPatches(original,state.patches)!==state.text||replayPatches(state.text,state.patches,true)!==original)throw new Error("Whole inverse");}
  const bRegions=pythonRegions(base.controller),nRegions=pythonRegions(c.text),bindings=[];
  if(canonical(Object.keys(bRegions))!==canonical(Object.keys(nRegions)))throw new Error("Callable inventory changed");
  for(const name of Object.keys(bRegions))bindings.push({name,unchanged:bRegions[name]===nRegions[name],before:H.pin(bRegions[name]),after:H.pin(nRegions[name])});
  for(const name of ["restore_original_imports","prepare","provider_module","native_limits","child_limits","observed_axioms","NativeGate.__init__","NativeGate.sources","NativeGate.objects","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage","execute","main"]){if(bRegions[name]!==nRegions[name])throw new Error("Protected executable region changed: "+name);}
  const delta={schema:"p196-r126-one-ten-three-nine-control-delta-v1",baseline_commit:cfg.baseline_commit,baseline_prefix:cfg.baseline_prefix,current_prefix:cfg.prefix,controller:{baseline_path:cfg.baseline_prefix+"/prepare_oldest_prefix_gate.py",current_path:cfg.prefix+"/"+cfg.controller,before:H.pin(base.controller),after:H.pin(c.text),patches:c.patches,forward_exact:true,inverse_exact:true},workflow:{baseline_path:cfg.baseline_prefix+"/research-serotine95-oldest-prefix.yml.txt",current_path:cfg.prefix+"/"+cfg.workflow,before:H.pin(base.workflow),after:H.pin(w.text),patches:w.patches,forward_exact:true,inverse_exact:true},source_audit_edits:0,original_restoration_changes:0,native_stage_body_changes:0,resource_limit_changes:0};
  files["CONTROL_DELTA.json"]=pretty(delta);
  files["FUNCTION_BINDINGS.json"]=pretty({schema:"p196-r126-one-ten-three-nine-function-bindings-v1",baseline_commit:cfg.baseline_commit,regions:bindings,unchanged_count:bindings.filter(x=>x.unchanged).length,changed_count:bindings.filter(x=>!x.unchanged).length,changed_regions:bindings.filter(x=>!x.unchanged).map(x=>x.name),native_stage_body_unchanged:true,foundation_restoration_unchanged:true});
  return {files,grafts,scope,project,targets,descriptor,moduleTypes,sourceReviews,controllerPatches:c.patches,workflowPatches:w.patches,bindings,controlFiles,executableFiles};
}
