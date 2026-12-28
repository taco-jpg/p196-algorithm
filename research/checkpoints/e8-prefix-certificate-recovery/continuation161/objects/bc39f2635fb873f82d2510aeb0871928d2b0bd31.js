function verifyLeading716MetadataSuccessor(child,historical,oldCanonical,runtime,oldRuntime,graft,files,G,H,overlayVerify){
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),checks=[];
 const ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 const overlay=overlayVerify(child,files);ck("all fresh metadata overlay checks",overlay.failed===0,overlay.passed);
 ck("sole historical parent",child.parent===historical.commit&&child.parent_tree===historical.tree&&child.full_commit.parents.length===1&&child.full_commit.parents[0].sha===historical.commit);
 ck("fixed ROOT159 ancestor",historical.parent==="94723a897214b7340c2a12bdad8d52e01f45889a"&&historical.parent_tree==="ea5a4b827e1659cb3cd35a31ebcd13b6b65f6ec1"&&historical.full_commit.parents.length===1&&historical.full_commit.parents[0].sha===historical.parent);
 ck("exact fourteen additive metadata files",files.length===14&&child.added.length===14&&files.every(f=>f.path.startsWith("research/checkpoints/e8-seven-sixteen-crop623-native02/metadata02/")));
 const canonical=JSON.parse(JSON.stringify(oldCanonical));canonical.root=child.tree;
 for(const node of child.nodes)if(canonical.nodes[node.path])canonical.nodes[node.path]={sha:node.sha,complete_metadata:node.fresh_complete_metadata};
 for(const [path,node]of Object.entries(canonical.nodes)){
  ck("current complete canonical node "+path,node.complete_metadata.sha===node.sha&&node.complete_metadata.truncated===false&&G.treeHash(node.complete_metadata.tree)===node.sha,node.sha);
  if(path===""){ck("current root identity",node.sha===child.tree);continue;}
  const parts=path.split("/"),name=parts.pop(),parent=canonical.nodes[parts.join("/")],entry=parent?.complete_metadata.tree.find(x=>x.path===name);
  ck("current complete canonical directory link "+path,entry?.type==="tree"&&entry?.mode==="040000"&&entry?.sha===node.sha);
 }
 const originals=new Map(oldRuntime.paths.map(x=>[x.path,x]));let differences=0;
 for(const row of runtime.paths){
  const old=originals.get(row.path);ck("unchanged runtime identity "+row.path,!!old&&eq(row.pin,old.pin)&&row.mode===old.mode&&row.type===old.type,row.pin);
  if(!eq(row,old)){const a=JSON.parse(JSON.stringify(row)),b=JSON.parse(JSON.stringify(old));delete a.origin_path;delete b.origin_path;ck("sole allowed runtime descriptor correction",row.role==="freeze_receipt"&&eq(a,b)&&row.origin_path==="reports/research/EightSevenSixteenCrop623Source02/52240269960/original_output/freeze/FREEZE_RECEIPT.json");differences++;}
  const parts=row.path.split("/"),name=parts.pop(),node=canonical.nodes[parts.join("/")],leaf=node?.complete_metadata.tree.find(x=>x.path===name);
  ck("current candidate complete runtime leaf "+row.path,leaf?.sha===row.pin.git_blob&&leaf?.size===row.pin.bytes&&leaf?.mode==="100644"&&leaf?.type==="blob",leaf);
  canonical.leaves[row.path]={...leaf,path:row.path};
 }
 ck("all87 current leaves and one descriptive correction",runtime.paths.length===87&&oldRuntime.paths.length===87&&differences===1);
 const parts=graft.path.split("/"),name=parts.pop(),node=canonical.nodes[parts.join("/")],leaf=node?.complete_metadata.tree.find(x=>x.path===name);
 ck("exact393-file original graft retained",leaf?.sha===graft.tree&&leaf?.type==="tree"&&graft.tree==="e272e1d7a28b72225b9440d07266b8b5e328c7d5"&&graft.files===393);
 canonical.leaves[graft.path]={...leaf,path:graft.path};
 ck("no external activation or protected acquisition",child.ref_writes===0&&child.runtime_actions===0&&child.original_requests===0&&child.opaque_body_reads===0&&child.local_remote_gets===0);
 return{schema:"p196.e8-leading716-native02-corrected-whole-checks.v1",status:"PASS_CURRENT_METADATA_CHILD_AND_COMPLETE_UNCHANGED_RUNTIME",candidate:child.commit,tree:child.tree,historical_candidate:historical.commit,fixed_ROOT159:historical.parent,overlay,checks,additional_check_count:checks.length,total_current_whole_checks:overlay.passed+checks.length,complete_runtime_canonical:canonical,reused_historical_whole_checks:1950,original_graft_files:393,ordinary_metadata_additions:14,ref_actions:0,runtime_actions:0};
}