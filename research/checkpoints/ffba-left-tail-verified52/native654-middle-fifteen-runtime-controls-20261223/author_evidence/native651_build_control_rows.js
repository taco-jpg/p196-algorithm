function buildControlRows(oldRows, overrides, id) {
  const current=new Map(oldRows.map(r=>[r.path,{...r}]));
  const history=[],inverse=[];
  for (const [path,text] of Object.entries(overrides)) {
    if(typeof text!=="string")throw Error("Nontext override "+path);
    const after={path,...id(text),mode:"100644",type:"blob"},before=current.get(path);
    if(before&&before.git_blob!==after.git_blob) {
      const retained="author_evidence/native650_complete_predecessor/"+path;
      if(current.has(retained)&&current.get(retained).git_blob!==before.git_blob)throw Error("Historical collision "+retained);
      current.set(retained,{...before,path:retained});history.push({old_path:path,preserved_path:retained,identity:{bytes:before.bytes,sha256:before.sha256,git_blob:before.git_blob,mode:before.mode}});
    }
    current.set(path,after);
  }
  for(const row of oldRows) {
    const direct=current.get(row.path);
    const preserved=direct&&direct.git_blob===row.git_blob?row.path:"author_evidence/native650_complete_predecessor/"+row.path;
    const match=current.get(preserved);
    if(!match||match.bytes!==row.bytes||match.git_blob!==row.git_blob||match.sha256!==row.sha256||match.mode!==row.mode)throw Error("Whole650 inverse missing "+row.path);
    inverse.push({old_path:row.path,current_preserved_path:preserved,bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob,mode:row.mode});
  }
  return {rows:[...current.values()].sort((a,b)=>a.path.localeCompare(b.path)),history,inverse};
}
