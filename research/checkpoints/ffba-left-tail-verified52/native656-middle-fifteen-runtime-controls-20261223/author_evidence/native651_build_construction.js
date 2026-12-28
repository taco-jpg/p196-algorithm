function createNative651Construction(oldRows,overrides,providerRows,providerDirectory,hash,buildRows) {
  const oldByPath=new Map(oldRows.map(r=>[r.path,r]));
  const built=buildRows(oldRows,overrides,hash);
  const controlPrefix="research/checkpoints/ffba-left-tail-verified52/native651-middle-fifteen-runtime-controls-20261223";
  const providerPrefix="research/checkpoints/ffba-left-tail-verified52/"+providerDirectory;
  const entries=[];
  for(const row of built.rows) {
    let locator;
    if(typeof overrides[row.path]==="string") {
      locator={kind:"COMPLETE_CURRENT_TEXT",key:row.path,identity:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},individual_blob_creation_not_inferred:true};
    } else {
      const prefix="author_evidence/native650_complete_predecessor/";
      const oldPath=row.path.startsWith(prefix)?row.path.slice(prefix.length):row.path;
      const before=oldByPath.get(oldPath);
      if(!before||before.git_blob!==row.git_blob||before.bytes!==row.bytes||before.sha256!==row.sha256)throw Error("Unknown reused path "+row.path);
      locator={kind:"ACTUAL_NATIVE650_REUSED_BLOB",old_control_tree:"dfb95a196c4c27476e77cfccac1b163f845e2649",old_relative_path:oldPath,actual_git_blob:before.git_blob,bytes:before.bytes,sha256:before.sha256,mode:before.mode};
    }
    entries.push({path:controlPrefix+"/"+row.path,relative_path:row.path,section:"controls",bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob,mode:row.mode,type:"blob",locator});
  }
  for(const row of providerRows) {
    entries.push({path:providerPrefix+"/"+row.path,relative_path:row.path,section:"provider",bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob,mode:row.mode??"100644",type:"blob",locator:{kind:"EXACT_COPY360_AUTHOR_MEMBER",path:row.path,git_blob:row.git_blob}});
  }
  const workflow=overrides["workflow.template.yml.txt"],wi=hash(workflow);
  entries.push({path:".github/workflows/ffba-middle-fifteen-native651.yml",relative_path:".github/workflows/ffba-middle-fifteen-native651.yml",section:"workflow",...wi,mode:"100644",type:"blob",locator:{kind:"COMPLETE_CURRENT_TEXT",key:"workflow.template.yml.txt",identity:wi,individual_blob_creation_not_inferred:true}});
  if(new Set(entries.map(r=>r.path)).size!==entries.length)throw Error("Duplicate destination");
  return {control_rows:built.rows,old_inverse:built.inverse,old_overwrites:built.history,entries};
}
