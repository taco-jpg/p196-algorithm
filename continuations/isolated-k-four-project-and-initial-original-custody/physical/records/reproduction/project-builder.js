return function buildProject(H, input, coverage, proposal, context, proof){
 const J=x=>JSON.stringify(x,null,2)+"\n";
 const root="reproduction/orbit196/nongrowth-windows/k-four-unit-four";
 const files={},add=(path,raw,role)=>{if(files[path])throw Error("Duplicate "+path);files[path]={path,role,mode:"100644",type:"blob",identity:H.pin(raw),complete_utf8:raw};};
 const originalCommit="1e1d05bc35b5827abe40bb4c1e04b8230c880ba2",originalTree="5d799fb807a208ab629f0ee6691975a51c5e85c8";
 const selected=proposal.selected_origins;
 const originRows=[];
 const originsFor=pin=>selected.filter(x=>x.identity.git_blob===pin.git_blob).flatMap(x=>x.checkpoint_original_paths.map(q=>({commit:originalCommit,tree:originalTree,path:q.path,mode:q.mode,type:q.type,identity:x.identity})));
 for(const row of coverage.coverage){
  const body=input["source/"+row.relative_path];
  const currentModule=row.module==="P196.Agent104P620Witness.PalindromeBridge"?"P196.Prefixes.Decimal196.Prefix739.PalindromeBridge":row.module;
  const currentPath=currentModule.replaceAll(".","/")+".lean";
  const changedImport=row.module==="P196.Direct196Nongrowth.KFourOuterStepImage";
  if(changedImport && (!body.complete_utf8.startsWith("import P196.Agent104P620Witness.PalindromeBridge\n") || body.complete_utf8.split("import P196.Agent104P620Witness.PalindromeBridge").length!==2))throw Error("Exact Outer import");
  const currentRaw=changedImport?body.complete_utf8.replace("import P196.Agent104P620Witness.PalindromeBridge","import P196.Prefixes.Decimal196.Prefix739.PalindromeBridge"):body.complete_utf8;
  add(currentPath,currentRaw,changedImport?"one-import-source-successor":"literal-source");
  const native=context.unique_source_mapping.find(x=>x.module===row.module);
  originRows.push({role:"source",original_module:row.module,current_module:currentModule,current_path:root+"/"+currentPath,original_identity:row.source,current_identity:H.pin(currentRaw),repository_origins:originsFor(row.source),native_custody:{path:native.native_path,identity:row.source},transformation:changedImport?"one complete import replacement":currentModule!==row.module?"literal body; mathematical module path":"literal",public_declarations_and_proof_bodies:"unchanged",fresh_project_acceptance:null});
  if(row.audit){
   const path="audits/"+row.module.split(".").pop()+"/ImportedAudit.lean";add(path,input[path].complete_utf8,"literal-imported-audit");
   originRows.push({role:"audit",module:row.module,current_path:root+"/"+path,identity:row.audit,repository_origins:originsFor(row.audit),native_custody:{identity:row.audit,coverage_record:row.module},transformation:"literal",fresh_project_acceptance:null});
  }
  if(row.admission){const path="historical/admissions/"+row.module.split(".").pop()+".json";add("evidence/admissions/"+row.module.split(".").pop()+".json",input[path].complete_utf8,"literal-historical-admission");}
 }
 for(const row of selected)if(["actual","independent_actual"].includes(row.role)){
  const name=row.module.split(".").pop()+".json",from="historical/"+row.role+"/"+name,path="evidence/"+row.role+"/"+name;
  add(path,input[from].complete_utf8,"literal-historical-"+row.role);
 }
 for(const [path,key,role]of [
  ["evidence/A6-ACCEPTANCE.json","historical/A6-acceptance.json","literal-historical-A6"],
  ["evidence/HISTORICAL-COVERAGE.json","inputs/coverage-assessment.json","literal-paused-coverage-assessment"],
  ["evidence/NATIVE-SOURCE-CONTEXT.json","inputs/native-source-context.json","literal-source-context"],
  ["evidence/CP217-ORIGINAL-PROPOSAL.json","inputs/original-proposal.json","literal-superseded-placement-proposal"]])add(path,input[key].complete_utf8,role);
 const selectedMap=selected.map(x=>{
  let path;
  if(x.role==="source")path=x.module.replaceAll(".","/")+".lean";
  else if(x.role==="audit")path="audits/"+x.module.split(".").pop()+"/ImportedAudit.lean";
  else if(x.role==="admission")path="evidence/admissions/"+x.module.split(".").pop()+".json";
  else path="evidence/"+x.role+"/"+x.module.split(".").pop()+".json";
  const changed=x.role==="source"&&x.module==="P196.Direct196Nongrowth.KFourOuterStepImage";
  if(!changed&&files[path].identity.git_blob!==x.identity.git_blob)throw Error("Selected identity "+path);
  return {module:x.module,role:x.role,current_path:root+"/"+path,original_identity:x.identity,current_identity:files[path].identity,repository_origins:originsFor(x.identity),standalone_git_custody:x.checkpoint_original_paths.length===0?x.identity:null,transformation:changed?"one complete import replacement":"literal"};
 });
 add("ORIGINAL-PATHS.json",J({schema:"p196.k-four-unit-four.original-paths.v1",subject_root:root,original_checkpoint:{commit:originalCommit,tree:originalTree},source_and_audit_rows:originRows,selected_checkpoint_identities:selectedMap,repository_identity_count:13,repository_alias_count:16,project_module_count:14,original_source_bytes:421131,current_source_bytes:421141,imported_audit_count:12,qualification:"An empty repository_origins array means no authenticated original repository path is asserted. Native filesystem custody is recorded separately. The old .lean.txt-only placement proposal is preserved as history. Current sources use real .lean paths; the literal Bridge body moves to the mathematical Prefix739 module and OuterStepImage changes only that import, with the full inverse preserved.",fresh_verification:null}),"authored-provenance");
 const providers=Object.values(input).filter(r=>r.path.startsWith("original/providers/")).map(r=>({path:r.path,identity:r.identity,complete_utf8:r.complete_utf8}));
 add("evidence/ORIGINAL-REPOSITORY-PROOFS.json",J({schema:"p196.k-four-unit-four.original-repository-proofs.v1",original_checkpoint:{commit:originalCommit,tree:originalTree},providers,typed_path_proofs:proof.original_paths,checks:proof.checks,qualification:"Complete ordinary Git source/provider proof only; no native execution or current mathematical admission."}),"authored-original-proof");
 add("lean-toolchain","leanprover/lean4:v4.19.0\n","authored-toolchain-selection");
 add("lakefile.toml",'name = "p196_k_four_unit_four"\nversion = "1.0.0"\ndefaultTargets = ["P196"]\n\n[[lean_lib]]\nname = "P196"\nglobs = ["P196.+"]\n',"authored-isolated-lake-configuration");
 return {root,files,originRows,selectedMap};
};