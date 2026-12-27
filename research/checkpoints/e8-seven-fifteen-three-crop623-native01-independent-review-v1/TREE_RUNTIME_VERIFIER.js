(I,G)=>{
 const checks=[];const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const check=(id,ok,detail)=>{checks.push({check:id,result:ok?"PASS":"FAIL",detail});if(!ok)throw Object.assign(Error(id),{checks});};
 const simple=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 const norm=a=>a.map(simple).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const tree=sha=>{const v=I.trees[sha];if(!v)throw Error("missing fresh tree "+sha);return v;};
 for(const [sha,v] of Object.entries(I.trees))check("fresh complete canonical tree "+sha,v.sha===sha&&v.truncated===false&&G.treeHash(v.tree.map(simple))===sha,{entries:v.tree.length});
 function resolve(root,path){let sha=root;const parts=path.split("/"),chain=[];for(let n=0;n<parts.length;n++){const e=tree(sha).tree.find(e=>e.path===parts[n]);if(!e)return {exists:false,path,missing_at:parts.slice(0,n+1).join("/")};chain.push({tree:sha,entry:simple(e)});if(n===parts.length-1)return {exists:true,path,entry:e,chain};if(e.type!=="tree")return {exists:false,path,non_directory:parts.slice(0,n+1).join("/")};sha=e.sha;}}
 const candidate=I.commits.candidate,parent=I.commits.parent,baseline=I.commits.executed_baseline,w=I.whole,p=I.packet;
 check("candidate fresh commit exact sole parent",candidate.sha===w.candidate&&candidate.tree.sha===w.tree&&eq(candidate.parents.map(x=>x.sha),[w.sole_parent]),{commit:candidate.sha,tree:candidate.tree.sha,parents:candidate.parents.map(x=>x.sha)});
 check("fixed parent fresh tree exact",parent.sha===w.sole_parent&&parent.tree.sha===w.parent_tree&&w.sole_parent===p.fixed_parent.commit&&w.parent_tree===p.fixed_parent.tree,{commit:parent.sha,tree:parent.tree.sha});
 check("actual executed baseline commit tree",baseline.sha===p.derivation.executed_baseline.head&&baseline.tree.sha===p.derivation.executed_baseline.tree,{commit:baseline.sha,tree:baseline.tree.sha});
 for(const row of I.baseline_bindings.bindings){const r=resolve(baseline.tree.sha,row.path),pin=row.expected||row.descriptor;check("fresh executed baseline leaf "+row.path,r.exists&&r.entry.type==="blob"&&r.entry.mode==="100644"&&r.entry.sha===(pin.git_blob||row.resolution.entry.sha)&&(!pin.bytes||r.entry.size===pin.bytes),{entry:r.entry});}
 const changed=[];
 function walk(before,after,path){
  if(before===after)return;
  const a=before?tree(before).tree:[],b=tree(after).tree;changed.push({path,before,after});
  const am=new Map(a.map(e=>[e.path,e])),bm=new Map(b.map(e=>[e.path,e]));
  for(const e of a){const q=bm.get(e.path);check("parent entry retained "+(path?path+"/":"")+e.path,!!q&&q.type===e.type&&q.mode===e.mode&&(e.type==="tree"||q.sha===e.sha),{before:simple(e),after:q&&simple(q)});}
  for(const e of b){const q=am.get(e.path),full=(path?path+"/":"")+e.path;if(e.type==="tree"){if(!q||q.sha!==e.sha)walk(q?.sha||null,e.sha,full);}else if(!q)added.push({path:full,mode:e.mode,type:e.type,sha:e.sha,bytes:e.size});}
 }
 const added=[];walk(parent.tree.sha,candidate.tree.sha,"");
 const originalPrefix=I.manifest.complete_original_source_subtree.path;
 const originalEntries=I.original_audit.entries.filter(e=>e.path.startsWith(originalPrefix+"/"));
 const intended=[...w.selected_leaf_bindings.map(r=>({path:r.path,mode:"100644",type:"blob",sha:r.pin.git_blob,bytes:r.pin.bytes})),...originalEntries.map(r=>({path:r.path,mode:r.mode,type:r.type,sha:r.sha,bytes:r.bytes}))];
 check("all 492 added paths exact, no hidden mutation",added.length===492&&intended.length===492&&eq(added.slice().sort((a,b)=>a.path.localeCompare(b.path)),intended.slice().sort((a,b)=>a.path.localeCompare(b.path))),{count:added.length,direct:w.selected_leaf_bindings.length,original:originalEntries.length});
 check("all 19 changed overlay nodes exact",w.complete_changed_nodes.length===19&&w.complete_changed_nodes.every(n=>{const v=tree(n.sha);const r=n.path?resolve(candidate.tree.sha,n.path):{exists:true,entry:{sha:candidate.tree.sha}};return r.exists&&r.entry.sha===n.sha&&eq(norm(v.tree),norm(n.expected_entries));}),w.complete_changed_nodes.map(n=>({path:n.path,sha:n.sha})));
 for(const n of w.complete_changed_nodes){const r=n.path?resolve(parent.tree.sha,n.path):{exists:true,entry:{sha:parent.tree.sha}};check("overlay parent branch exact "+(n.path||"/"),n.before_sha?r.exists&&r.entry.sha===n.before_sha&&!tree(n.before_sha).truncated&&!n.before_entries.some(e=>!tree(n.before_sha).tree.some(x=>eq(simple(e),simple(x)))):!r.exists,{before:n.before_sha,after:n.sha});}
 const originalResolved=resolve(candidate.tree.sha,originalPrefix);
 check("complete original subtree exact identity",originalResolved.exists&&originalResolved.entry.type==="tree"&&originalResolved.entry.sha===I.manifest.complete_original_source_subtree.sha,originalResolved.entry);
 check("all original425 leaves preserved through fresh metadata",originalEntries.length===425&&originalEntries.every(r=>{const x=resolve(candidate.tree.sha,r.path);return x.exists&&x.entry.sha===r.sha&&x.entry.mode===r.mode&&x.entry.type===r.type&&x.entry.size===r.bytes;}),{files:originalEntries.length,subtree:originalResolved.entry.sha});
 const sparseLines=I.workflow.split("\n");const si=sparseLines.findIndex(l=>l.trim()==="sparse-checkout: |");check("one literal sparse checkout block",si>=0&&sparseLines.filter(l=>l.trim()==="sparse-checkout: |").length===1,si+1);
 const selected=[];for(let j=si+1;j<sparseLines.length;j++){const m=sparseLines[j].match(/^ {12}\/([^\s]+)$/);if(m)selected.push(m[1]);else break;}
 check("exact 87 unique non-cone file selectors",selected.length===87&&new Set(selected).size===87&&I.workflow.includes("sparse-checkout-cone-mode: false")&&eq([...selected].sort(),I.sparse.paths.map(x=>x.path).sort()),{count:selected.length});
 const outer=I.outer,inputs=[];
 const add=(path,role,pin)=>inputs.push({path,role,...pin&&{pin}});
 add(p.workflow,"workflow");add(p.controls_directory+"/wrapper_plan.json","outer_plan",p.selected_controls.outer);add(outer.wrapper.path,"wrapper",outer.wrapper);
 for(const [name,b] of Object.entries(outer.helpers))add(b.path,"helper."+name,b);
 for(const name of ["parts_manifest","inventory","delta_parts_manifest","original_delta_pack_receipt"])add(outer.intake_transport[name].path,"intake."+name,outer.intake_transport[name]);
 for(const a of I.inverse.runtime_source_aliases)add(a.path,a.opaque?"source_bundle_direct":"source_freeze_direct",a.pin);
 add(p.controls_directory+"/display_original_failed_target_logs.py","diagnostic",I.inverse.helper_whole_identity.diagnostic.current);
 const baseDir=outer.intake_transport.parts_manifest.path.split("/").slice(0,-1).join("/");
 for(const r of I.base_parts.parts)add(baseDir+"/"+r.path,"base_opaque_part",{sha256:r.sha256,bytes:r.bytes});
 for(const r of I.crop_parts.parts)add(r.path,"Crop_opaque_part",{git_blob:r.git_blob_sha,sha256:r.sha256,bytes:r.bytes});
 const required=[...new Set(inputs.map(x=>x.path))].sort();
 check("all runtime checkout requirements equal the exact sparse selector set",eq(required,[...selected].sort()),{required:required.length,selected:selected.length});
 check("no missing maintenance file consumer in native wrapper",!I.wrapper.includes("maintenance")&&!I.packer.includes("MAINTENANCE")&&!I.diagnostic.includes("MAINTENANCE"),"Frozen source-plan evidence is inside the pinned local bundle; source-preparer maintenance paths are not opened by this native wrapper.");
 const leafBindings=[];
 for(const path of selected){const claimed=I.sparse.paths.find(x=>x.path===path),r=resolve(candidate.tree.sha,path),req=inputs.filter(x=>x.path===path);
  check("runtime leaf fresh exact "+path,r.exists&&r.entry.type==="blob"&&r.entry.mode==="100644"&&r.entry.sha===claimed.sha&&req.every(x=>!x.pin||(!x.pin.git_blob||x.pin.git_blob===r.entry.sha)&&(!x.pin.bytes&&x.pin.bytes!==0||x.pin.bytes===r.entry.size)),{entry:r.entry,consumers:req.map(x=>x.role)});
  if(claimed.origin!=="NEW_EXACT_CONTROL"&&!I.inverse.runtime_source_aliases.some(a=>a.path===path)){const oldLeaf=resolve(parent.tree.sha,path);check("inherited runtime leaf unchanged "+path,oldLeaf.exists&&eq(simple(oldLeaf.entry),simple(r.entry)),{sha:r.entry.sha});}
  leafBindings.push({path,entry:simple(r.entry),bytes:r.entry.size,consumers:req.map(x=>x.role)});
 }
 check("two reconstruction outputs are generated, not missing selectors",["archive","delta_archive"].every(k=>!selected.includes(outer.intake_transport[k].path)&&I.workflow.includes('--output "$GITHUB_WORKSPACE/'+outer.intake_transport[k].path+'"')),{base:outer.intake_transport.archive,delta:outer.intake_transport.delta_archive});
 check("base 13 parts contiguous complete lengths",I.base_parts.parts.length===13&&I.base_parts.parts.every((x,i)=>x.index===i)&&I.base_parts.parts.reduce((a,x)=>a+x.bytes,0)===outer.intake_transport.archive.bytes&&I.base_parts.archive_sha256===outer.intake_transport.archive.sha256,{parts:13,bytes:I.base_parts.archive_bytes});
 let offset=0;for(const part of I.crop_parts.parts){check("Crop part contiguous "+part.path,part.offset===offset&&part.bytes>0&&part.bytes<=4194304,{offset,bytes:part.bytes});offset+=part.bytes;}
 check("Crop 57 opaque parts exact whole binding",I.crop_parts.parts.length===57&&offset===outer.intake_transport.delta_archive.bytes&&I.crop_parts.original_member_sha256===outer.intake_transport.delta_archive.sha256&&I.crop_parts.original_member_git_blob_created===false,{parts:57,bytes:offset,whole_blob_not_created:true});
 for(const a of I.inverse.runtime_source_aliases){const alias=resolve(candidate.tree.sha,a.path),origin=resolve(candidate.tree.sha,a.origin_path);check("source direct alias matches exact original "+a.path,alias.exists&&origin.exists&&alias.entry.sha===origin.entry.sha&&alias.entry.sha===a.pin.git_blob&&alias.entry.size===a.pin.bytes,{alias:a.path,origin:a.origin_path,sha:a.pin.git_blob});}
 return {schema:"p196.seven-fifteen-three-native01-independent-fresh-tree-runtime-checks.v1",status:"PASS",checks,check_count:checks.length,failures:[],fresh_tree_count:Object.keys(I.trees).length,added_files:added,changed_overlay_nodes:w.complete_changed_nodes.map(n=>({path:n.path,before:n.before_sha,after:n.sha})),all_changed_nodes:changed,complete_runtime_leaf_bindings:leafBindings,complete_original_subtree:{path:originalPrefix,sha:originalResolved.entry.sha,files:originalEntries.length},actions:{opaque_body_reads:0,local_source_remote_reads:0,original_requests:0,runtime_invocations:0,ref_mutations:0}};
}