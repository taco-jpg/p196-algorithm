function buildNative657Rows(oldRows,overrides,H) {
 const clone=x=>JSON.parse(JSON.stringify(x)),by=new Map(oldRows.map(r=>[r.path,clone(r)])),history=[];
 const prefix="author_evidence/native656_complete_predecessor/";
 for(const old of oldRows) {
  const text=overrides[old.path];
  if(["MANIFEST.json","BINDING.json"].includes(old.path)||(typeof text==="string"&&H.id(text).git_blob!==old.git_blob)) {
   const preserved_path=prefix+old.path;
   if(by.has(preserved_path)&&by.get(preserved_path).git_blob!==old.git_blob)throw Error("History collision "+preserved_path);
   if(typeof overrides[preserved_path]==="string"&&H.id(overrides[preserved_path]).git_blob!==old.git_blob)throw Error("History text differs");
   by.set(preserved_path,{...clone(old),path:preserved_path});
   history.push({old_path:old.path,preserved_path,...clone(old)});
  }
 }
 for(const[path,text]of Object.entries(overrides))by.set(path,{path,...H.id(text),mode:"100644",type:"blob"});
 const rows=[...by.values()].sort((a,b)=>a.path.localeCompare(b.path));
 const inverse=oldRows.map(old=>{
  const saved=history.find(x=>x.old_path===old.path),current_path=saved?saved.preserved_path:old.path,row=by.get(current_path);
  if(!row||!["bytes","sha256","git_blob","mode","type"].every(k=>old[k]===row[k]))throw Error("Whole predecessor inverse "+old.path);
  return{old_path:old.path,current_path,...clone(old)};
 });
 return{rows,overwrites:history,inverse};
}
function constructNative657(oldRows,overrides,providerFiles,H) {
 const built=buildNative657Rows(oldRows,overrides,H),oldBy=new Map(oldRows.map(r=>[r.path,r])),entries=[];
 const control_prefix="research/checkpoints/ffba-left-tail-verified52/native657-middle-fifteen-runtime-controls-20261223";
 const provider_prefix="research/checkpoints/ffba-left-tail-verified52/original656-selected370-byte-provider-20261223";
 const workflow_path=".github/workflows/ffba-middle-fifteen-native657.yml";
 const historyPrefix="author_evidence/native656_complete_predecessor/";
 for(const row of built.rows) {
  let locator;
  if(typeof overrides[row.path]==="string")locator={kind:"COMPLETE_CURRENT_TEXT",key:row.path,...H.id(overrides[row.path]),individual_blob_creation_not_inferred:true};
  else {
   const oldPath=row.path.startsWith(historyPrefix)?row.path.slice(historyPrefix.length):row.path,old=oldBy.get(oldPath);
   if(!old||!["bytes","sha256","git_blob","mode","type"].every(k=>old[k]===row[k]))throw Error("Actual old route "+row.path);
   locator={kind:"ACTUAL_NATIVE656_REUSED_BLOB",old_control_tree:"4dda70ac16a0354d57684a2b76f3548e3fa8f518",old_relative_path:oldPath,actual_git_blob:old.git_blob,bytes:old.bytes,sha256:old.sha256,mode:old.mode};
  }
  entries.push({path:control_prefix+"/"+row.path,relative_path:row.path,section:"controls",bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob,mode:row.mode,type:row.type,locator});
 }
 for(const[path,text]of Object.entries(providerFiles).sort(([a],[b])=>a.localeCompare(b))) {
  if(path.startsWith("/")||path.split("/").includes(".."))throw Error("Unsafe provider path");
  const id=H.id(text);
  entries.push({path:provider_prefix+"/"+path,relative_path:path,section:"provider",...id,mode:"100644",type:"blob",locator:{kind:"COMPLETE_COPY370_AUTHOR_FILE",key:path,...id,individual_blob_creation_not_inferred:true}});
 }
 const workflow=overrides["workflow.template.yml.txt"];
 entries.push({path:workflow_path,relative_path:"ffba-middle-fifteen-native657.yml",section:"workflow",...H.id(workflow),mode:"100644",type:"blob",locator:{kind:"COMPLETE_CURRENT_TEXT",key:"workflow.template.yml.txt",individual_blob_creation_not_inferred:true}});
 if(new Set(entries.map(x=>x.path)).size!==entries.length)throw Error("Duplicate destination");
 return{
  schema:"p196-native657-complete-inert-construction/v1",
  status:"ROOT_ACTUAL_MATERIALIZATION_REVIEW_UNIQUE_ACTIVATION_REQUIRED",
  base_commit:"68de8fb62c74579d21880de3c8ec83126dc1a29e",
  base_tree:"e2f5ee02aecfe1a26082cfd98e6d24bbedb14640",
  control_prefix,provider_prefix,workflow_path,
  predecessor_control_tree:"4dda70ac16a0354d57684a2b76f3548e3fa8f518",
  counts:{controls:built.rows.length,provider:Object.keys(providerFiles).length,workflows:1,total:entries.length,old_control_files:oldRows.length,old_inverse_rows:built.inverse.length,complete_current_texts:Object.keys(overrides).length},
  entries,control_rows:built.rows,old_inverse:built.inverse,old_overwrites:built.overwrites,
  new_text_object_identity_semantics:"Complete current/provider texts have computed content identities. Individual remote blob creation is not inferred; Root materializes or authenticates each before the actual tree gate.",
  root_owns_actual_tree_commit_ref_activation_and_original:true,
  actions:{subject_executions:0,provider_executions:0,candidate_actions:0,ref_actions:0,original_endpoint_calls:0}
 };
}