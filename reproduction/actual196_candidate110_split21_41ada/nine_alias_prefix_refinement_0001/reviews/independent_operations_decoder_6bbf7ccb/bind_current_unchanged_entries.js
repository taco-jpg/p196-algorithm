function bindCurrentUnchangedEntries(I) {
 const changed=new Set(I.pathDelta.changed);
 const keys=Object.keys(I.oldMap).filter(k=>!changed.has(k)).sort();
 const leaves=I.ownedTree.tree.filter(x=>x.type==="blob");
 const expected=keys.map(path=>({path,mode:"100644",size:I.oldMap[path].bytes,sha:I.oldMap[path].git_blob}));
 const actual=keys.map(path=>{const x=leaves.find(y=>y.path===path);return x?{path,mode:x.mode,size:x.size,sha:x.sha}:null;});
 const pass=JSON.stringify(actual)===JSON.stringify(expected);
 return {schema:"p196.frontier.nine_alias.current_unchanged_tree_binding.v1",reviewed_commit:I.subject.commit,passed:pass?1:0,failed:pass?0:1,entries:keys.length,rows:[{id:"current_child_tree.150_retained_entries",pass,actual,expected}],old_checks_replayed:0,subject_calls:0};
}
