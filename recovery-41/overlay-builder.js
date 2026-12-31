return function planSubjectOverlay(H,T,before,operations,subtrees){
 const checks=[];function need(ok,label){checks.push({condition:label,pass:!!ok});if(!ok)throw Error(label);}
 const name=p=>{need(typeof p==="string"&&p&&p.split("/").every(x=>x&&x!=="."&&x!=="..")&&!p.includes("\\")&&!p.includes("\0"),"SAFE_PATH:"+p);return p;};
 const parent=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"";
 const leaf=p=>p.slice(p.lastIndexOf("/")+1);
 const equal=(a,b)=>a&&b&&["path","mode","type","sha","size"].every(k=>a[k]===b[k]);
 const typed=(p,mode,pin)=>{name(p);need(["100644","100755"].includes(mode)&&pin&&Number.isSafeInteger(pin.bytes)&&pin.bytes>=0&&/^[0-9a-f]{40}$/.test(pin.git_blob)&&/^[0-9a-f]{64}$/.test(pin.sha256),"TYPED_FILE:"+p);return{path:leaf(p),mode,type:"blob",sha:pin.git_blob,size:pin.bytes};};
 const original={};for(const[p,row]of Object.entries(before)){need(p===""||name(p),"DIRECTORY_PATH");need(row&&Array.isArray(row.entries)&&(!row.sha||T(H,row.entries).sha===row.sha),"WHOLE_NATIVE_PREIMAGE:"+p);need(!row.sha||p===""||row.entries.length>0,"NO_UNSELECTED_EMPTY_TREE:"+p);original[p]={sha:row.sha,entries:row.entries.map(x=>({...x}))};}
 need(original[""]?.sha,"ROOT_PREIMAGE");
 const domain=new Set();for(const op of operations){need(["A","M","R"].includes(op.op),"EXACT_OPERATION");for(const p of op.op==="R"?[op.path,op.destination]:[op.path]){name(p);need(!domain.has(p),"UNIQUE_OPERATION_PATH:"+p);domain.add(p);need(original[parent(p)],"COMPLETE_PARENT_DOMAIN:"+p);}if(op.op!=="A")typed(op.path,op.mode,op.before);typed(op.op==="R"?op.destination:op.path,op.mode,op.after);if(op.op==="R")need(["bytes","sha256","git_blob"].every(k=>op.before[k]===op.after[k]),"LITERAL_R:"+op.path);}
 for(const op of subtrees){name(op.path);need(!domain.has(op.path)&&original[parent(op.path)]&&/^[0-9a-f]{40}$/.test(op.before)&&/^[0-9a-f]{40}$/.test(op.after)&&op.before!==op.after,"EXACT_REUSED_SUBTREE:"+op.path);need([...domain].every(p=>!p.startsWith(op.path+"/")&&!op.path.startsWith(p+"/")),"SUBTREE_DISJOINT_LEAF_DOMAIN:"+op.path);domain.add(op.path);}
 const clone=rows=>Object.fromEntries(Object.entries(rows).map(([p,r])=>[p,r.entries.map(x=>({...x}))]));
 function mutate(work,op,reverse){
  const oldPath=reverse&&op.op==="R"?op.destination:op.path;
  const newPath=op.op==="R"?(reverse?op.path:op.destination):op.path;
  const old=reverse?op.after:op.before,after=reverse?op.before:op.after;
  const kind=reverse&&op.op==="A"?"D":op.op;
  const rows=work[parent(oldPath)],index=rows.findIndex(x=>x.path===leaf(oldPath));
  if(kind==="A"){need(index<0,"ABSENT_ADDITION:"+oldPath);rows.push(typed(oldPath,op.mode,after));return;}
  need(index>=0&&equal(rows[index],typed(oldPath,op.mode,old)),"EXACT_OPERATION_PREIMAGE:"+oldPath);
  if(kind==="M"){rows[index]=typed(oldPath,op.mode,after);return;}
  rows.splice(index,1);
  if(kind==="R"){const dst=work[parent(newPath)];need(!dst.some(x=>x.path===leaf(newPath)),"ABSENT_RELOCATION_DESTINATION:"+newPath);dst.push(typed(newPath,op.mode,after));}
 }
 function replaceSubtree(work,op,reverse){const rows=work[parent(op.path)],index=rows.findIndex(x=>x.path===leaf(op.path));need(index>=0&&rows[index].type==="tree"&&rows[index].mode==="040000"&&rows[index].sha===(reverse?op.after:op.before),"EXACT_SUBTREE_PREIMAGE:"+op.path);rows[index]={path:leaf(op.path),mode:"040000",type:"tree",sha:reverse?op.before:op.after};}
 function finish(work){const out={};for(const p of Object.keys(work).sort((a,b)=>b.split("/").length-a.split("/").length||b.localeCompare(a))){const entries=work[p].map(x=>({...x}));const sha=p!==""&&!entries.length?null:T(H,entries).sha;out[p]={sha,entries};if(p!==""){const rows=work[parent(p)],index=rows.findIndex(x=>x.path===leaf(p));if(sha===null){if(index>=0)rows.splice(index,1);}else{const value={path:leaf(p),mode:"040000",type:"tree",sha};if(index>=0){need(rows[index].type==="tree","DIRECTORY_COLLISION:"+p);rows[index]=value;}else rows.push(value);}}}return out;}
 const work=clone(original);for(const op of operations)mutate(work,op,false);for(const op of subtrees)replaceSubtree(work,op,false);const after=finish(work);
 const inverse=clone(after);for(const op of operations.slice().reverse())mutate(inverse,op,true);for(const op of subtrees.slice().reverse())replaceSubtree(inverse,op,true);const restored=finish(inverse);
 function canonical(entries){return entries.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha,...(x.type==="blob"?{size:x.size}:{})})).sort((a,b)=>a.path.localeCompare(b.path));}
 for(const[p,row]of Object.entries(original))need(restored[p].sha===row.sha&&JSON.stringify(canonical(restored[p].entries))===JSON.stringify(canonical(row.entries)),"COMPLETE_DIRECTORY_FORWARD_INVERSE:"+p);
 const changed=Object.keys(after).filter(p=>after[p].sha!==original[p].sha);
 const counts={A:operations.filter(x=>x.op==="A").length,M:operations.filter(x=>x.op==="M").length,R:operations.filter(x=>x.op==="R").length,D:0,reused_subtrees:subtrees.length,changed_directories:changed.length,added_directories:changed.filter(p=>original[p].sha===null&&after[p].sha!==null).length,removed_directories:changed.filter(p=>original[p].sha!==null&&after[p].sha===null).length};
 return{schema:"p196.subject-overlay.partial-native-tree-plan.v1",before:original,after,root_before:original[""].sha,root_after:after[""].sha,operations,subtrees,changed_directories:changed,counts,checks,conditions:checks.length,whole_directory_inverse:true,mathematical_or_native_acceptance:false};
};