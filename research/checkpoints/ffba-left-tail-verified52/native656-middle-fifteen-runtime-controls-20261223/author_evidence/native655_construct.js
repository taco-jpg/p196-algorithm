function createNative655Construction(oldRows,overrides,providerRows,providerDirectory,H,buildRows) {
 const base_commit="dc55467e98afba21fce0177d9244c69000b53e91",base_tree="6d200f0fbd2f7e8f0645a474c657723a90238779";
 const controlPrefix="research/checkpoints/ffba-left-tail-verified52/native655-middle-fifteen-runtime-controls-20261223";
 const providerPrefix="research/checkpoints/ffba-left-tail-verified52/"+providerDirectory;
 const workflowPath=".github/workflows/ffba-middle-fifteen-native655.yml",oldTree="5e5379d15878a4603549984843e66d342c75de76";
 const built=buildRows(oldRows,overrides,H.id),oldBy=new Map(oldRows.map(r=>[r.path,r])),entries=[];
 function identity(r){return{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob,mode:r.mode||"100644",type:r.type||"blob"};}
 for(const r of built.rows){
  let locator;
  if(typeof overrides[r.path]==="string"){const id=H.id(overrides[r.path]);if(!["bytes","sha256","git_blob"].every(k=>id[k]===r[k]))throw Error("Complete current text mismatch "+r.path);locator={kind:"COMPLETE_CURRENT_TEXT",key:r.path,...id,individual_blob_creation_not_inferred:true};}
  else{const prefix="author_evidence/native654_complete_predecessor/",priorPath=r.path.startsWith(prefix)?r.path.slice(prefix.length):r.path,prior=oldBy.get(priorPath);if(!prior||!["bytes","sha256","git_blob","mode","type"].every(k=>prior[k]===r[k]))throw Error("Prior actual path mismatch "+r.path);locator={kind:"ACTUAL_NATIVE654_REUSED_BLOB",old_control_tree:oldTree,old_relative_path:priorPath,actual_git_blob:prior.git_blob,bytes:prior.bytes,sha256:prior.sha256,mode:prior.mode};}
  entries.push({path:controlPrefix+"/"+r.path,relative_path:r.path,section:"controls",...identity(r),locator});
 }
 for(const r of providerRows){if(!r.path||r.path.startsWith("/")||r.path.split("/").includes(".."))throw Error("Unsafe provider path");entries.push({path:providerPrefix+"/"+r.path,relative_path:r.path,section:"provider",...identity(r),locator:{kind:"ACTUAL_UNCHANGED_COPY367_PROVIDER_BLOB",old_provider_tree:"60e763a5c62570112febedcad63a63fe554bdf35",old_relative_path:r.path,actual_git_blob:r.git_blob,...identity(r)}});}
 const workflow=overrides["workflow.template.yml.txt"];if(typeof workflow!=="string")throw Error("Workflow full text missing");
 entries.push({path:workflowPath,relative_path:"ffba-middle-fifteen-native655.yml",section:"workflow",...H.id(workflow),mode:"100644",type:"blob",locator:{kind:"COMPLETE_CURRENT_TEXT",key:"workflow.template.yml.txt",individual_blob_creation_not_inferred:true}});
 if(new Set(entries.map(r=>r.path)).size!==entries.length)throw Error("Duplicate destination");
 return{schema:"p196-native655-complete-inert-construction/v1",status:"ROOT_ACTUAL_MATERIALIZATION_REVIEW_AND_UNIQUE_ACTIVATION_REQUIRED",base_commit,base_tree,control_prefix:controlPrefix,provider_prefix:providerPrefix,workflow_path:workflowPath,predecessor_control_tree:oldTree,counts:{controls:built.rows.length,provider:providerRows.length,workflows:1,total:entries.length,old_control_files:oldRows.length,old_inverse_rows:built.inverse.length},entries,control_rows:built.rows,old_inverse:built.inverse,old_overwrites:built.history,root_owns_actual_tree_commit_ref_activation_and_original:true,actions:{subject_executions:0,provider_executions:0,candidate_actions:0,ref_actions:0}};
}