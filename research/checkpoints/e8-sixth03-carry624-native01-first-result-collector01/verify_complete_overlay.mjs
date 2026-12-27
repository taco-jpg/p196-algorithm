export function verifyCompleteOverlay(subject, files, parentCommit, packet, config, textPin, treeHash) {
 const checks=[], ck=(label,pass,evidence)=>{checks.push({label,pass:!!pass,evidence});if(!pass)throw Error(label);};
 const normalize=a=>a.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((x,y)=>{const a=x.path+(x.type==="tree"?"/":""),b=y.path+(y.type==="tree"?"/":"");return a<b?-1:a>b?1:0;});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), paths=new Set([""]);
 for(const f of files){const a=f.path.split("/");for(let i=1;i<a.length;i++)paths.add(a.slice(0,i).join("/"));}
 const nodes=new Map(subject.nodes.map(n=>[n.path,n]));
 ck("exact changed directory path set",eq([...paths].sort(),[...nodes.keys()].sort()),{expected:[...paths].sort(),actual:[...nodes.keys()].sort()});
 ck("exact candidate and sole parent",subject.full_commit.sha===subject.commit&&subject.full_commit.tree.sha===subject.tree&&subject.full_commit.parents.length===1&&subject.full_commit.parents[0].sha===config.parent,{commit:subject.commit,tree:subject.tree,parent:config.parent});
 ck("fixed parent exact",parentCommit.sha===config.parent&&parentCommit.tree.sha===config.parent_tree,{parent:config.parent,tree:config.parent_tree});
 ck("root predecessor tree exact",nodes.get("").before_sha===config.parent_tree,config.parent_tree);
 let inherited=0, additions=0;
 for(const path of [...paths].sort((a,b)=>b.split("/").length-a.split("/").length)){
  const n=nodes.get(path),prefix=path?path+"/":"",old=new Map(n.before_entries.map(e=>[e.path,e])),expected=new Map(n.before_entries.map(e=>[e.path,{...e}]));
  ck("canonical parent "+path,n.before_sha?treeHash(n.before_entries)===n.before_sha:n.before_entries.length===0,{sha:n.before_sha,entries:n.before_entries.length});
  const childNames=new Set(files.filter(f=>f.path.startsWith(prefix)).map(f=>f.path.slice(prefix.length).split("/")[0]));
  for(const name of childNames){
   const childPath=prefix+name,direct=files.find(f=>f.path===childPath);
   if(direct){ck("absent direct predecessor "+childPath,!old.has(name),direct.pin);expected.set(name,{path:name,mode:"100644",type:"blob",sha:direct.pin.git_blob});additions++;}
   else{
    const ch=nodes.get(childPath),prior=old.get(name);
    ck("exact child predecessor "+childPath,!!ch&&(!prior||prior.type==="tree")&&ch.before_sha===(prior?.sha||null),{prior:prior||null,bound_before:ch?.before_sha});
    expected.set(name,{path:name,mode:"040000",type:"tree",sha:ch.sha});
   }
  }
  const exp=normalize([...expected.values()]),actual=normalize(n.fresh_complete_metadata.tree);
  ck("exact full overlay "+path,eq(exp,actual),{sha:n.sha,entries:actual.length});
  ck("fresh complete canonical node "+path,n.fresh_complete_metadata.sha===n.sha&&!n.fresh_complete_metadata.truncated&&treeHash(actual)===n.sha,n.sha);
  ck("independent canonical prediction "+path,treeHash(exp)===n.sha,n.sha);
  for(const e of n.before_entries)if(!childNames.has(e.path)){ck("preserved predecessor "+prefix+e.path,eq(e,actual.find(x=>x.path===e.path)),e);inherited++;}
  for(const e of actual)ck("no unlisted entry "+prefix+e.path,expected.has(e.path)&&eq(expected.get(e.path),e),e);
 }
 ck("complete leaf count",additions===files.length,{additions,files:files.length});
 ck("complete root identity",nodes.get("").sha===subject.tree,subject.tree);
 const bindings=[];
 for(const f of files){
  const parts=f.path.split("/"),chain=[];let path="";
  for(let i=0;i<parts.length;i++){
   const n=nodes.get(path),entry=n.fresh_complete_metadata.tree.find(e=>e.path===parts[i]);
   ck("path component "+f.path+" "+i,!!entry,{tree:n.sha,name:parts[i]});chain.push({tree:n.sha,path,entry});
   if(i===parts.length-1)ck("exact leaf "+f.path,entry.type==="blob"&&entry.mode==="100644"&&entry.sha===f.pin.git_blob&&entry.size===f.pin.bytes,f.pin);
   else{path=parts.slice(0,i+1).join("/");ck("exact subtree link "+path,entry.type==="tree"&&entry.sha===nodes.get(path)?.sha,entry.sha);}
  }
  ck("complete ordinary text pin "+f.path,eq(textPin(f.text),f.pin),f.pin);
  bindings.push({path:f.path,role:f.role,pin:f.pin,complete_readback:true,chain});
 }
 const workflow=files.find(f=>f.path===config.workflow_path),consumer=config.control_dir+"/publish_original_artifacts.py",publisher=files.find(f=>f.path===consumer);
 ck("one exact runtime checkout consumer",packet.runtime_checkout_paths.length===1&&packet.runtime_checkout_paths[0]===consumer&&!!publisher,consumer);
 ck("one selected sparse path matches invocation",workflow.text.includes("/"+consumer+"\n")&&workflow.text.includes("pathlib.Path('"+consumer+"')")&&workflow.text.includes("1260s python3 "+consumer+"\n"),consumer);
 ck("workflow selected current pin",workflow.pin.git_blob===packet.current_workflow.git_blob,workflow.pin);
 ck("publisher selected current pin",publisher.pin.git_blob===packet.current_publisher.git_blob,publisher.pin);
 ck("packet inventory exact",packet.members.length+1===files.length&&packet.candidate_file_count_including_packet===files.length,files.length);
 return {checks,check_count:checks.length,ordinary_additions:files.length,complete_changed_nodes:nodes.size,unchanged_inherited_entries:inherited,complete_file_bindings:bindings,runtime_checkout_leaf_count:1,runtime_checkout_leaves:bindings.filter(r=>r.path===consumer),workflow_binding:bindings.find(r=>r.path===config.workflow_path),overwrites:0,deletions:0,unlisted_changes:0};
}
