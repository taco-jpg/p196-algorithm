function provenanceReview(i,H,G){
 const out=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function ck(check,pass,detail){out.push({check,result:pass?"PASS":"FAIL",...(detail===undefined?{}:{detail})});if(!pass)throw Error(check);}
 for(const[k,v]of Object.entries(i))ck("input "+k,eq(G.textPin(v.text),v.pin),v.pin.git_blob);
 const j=k=>JSON.parse(i[k].text),c=j("config"),s=j("Seam_partial_custody"),p=j("PostLate_custody"),sr=j("baseline_receipt"),pr=j("PostLate_receipt"),reuse=j("reuse_map"),existing=j("existing_paths");
 function canonical(label,obj,expected,count){
  ck(label+" complete metadata",obj.sha===expected&&obj.truncated===false);
  const dirs=new Map([["",{sha:expected,entries:[]}]]),files=new Map(),seen=new Set();
  for(const row of obj.tree){ck(label+" unique safe row "+seen.size,!seen.has(row.path)&&!row.path.startsWith("/")&&!row.path.split("/").some(x=>!x||x==="."||x==="..")&&["blob","tree"].includes(row.type));seen.add(row.path);if(row.type==="tree")dirs.set(row.path,{sha:row.sha,entries:[]});else files.set(row.path,row);}
  for(const r of obj.tree){const n=r.path.lastIndexOf("/"),parent=n<0?"":r.path.slice(0,n),d=dirs.get(parent);if(!d)throw Error("Missing canonical parent "+parent);d.entries.push({path:r.path.slice(n+1),sha:r.sha,type:r.type,mode:r.mode});}
  for(const[path,d]of dirs)ck(label+" canonical node "+path,G.treeHash(d.entries)===d.sha,{sha:d.sha,entries:d.entries.length});
  ck(label+" leaf count",files.size===count);return{dirs,files};
 }
 const sm=canonical("Seam",j("Seam_recursive_metadata").recursive,c.graft.sha,1242),pm=canonical("PostLate",j("PostLate_recursive_metadata"),p.graft_tree,1961);
 ck("canonical node counts",sm.dirs.size===196&&pm.dirs.size===272);
 ck("Seam historical failure preserved",sr.status==="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"&&sr.error_type==="URLError"&&sr.files.length===1246);
 ck("partial custody qualification",s.retained_files===1242&&s.raw_archive_parts===28&&s.raw_archives_complete===true&&s.all1246_collector_file_rows_published===false&&s.proof_acceptance===false);
 ck("PostLate complete publication",p.status==="COMPLETE_EXACT_GRAFT_VERIFIED"&&p.original_files===1961&&p.all_full_file_metadata_equal&&p.all_tree_hashes_equal&&pr.files.length===1961&&pr.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF");
 const post=new Map(),seam=new Map(),source=new Map(sr.files.map(x=>[x.path,x]));
 for(const[n,r]of pr.files.entries()){const t=pm.files.get(r.path.slice(p.graft_path.length+1));ck("PostLate committed row "+n,r.path.startsWith(p.graft_path+"/")&&!post.has(r.path)&&t?.sha===r.git_blob_sha&&t.size===r.bytes&&t.mode==="100644"&&/^[a-f0-9]{64}$/.test(r.sha256),r.git_blob_sha);post.set(r.path,{git_blob:r.git_blob_sha,sha256:r.sha256,bytes:r.bytes});}
 for(const[n,r]of s.existing_files.entries()){const t=sm.files.get(r.path.slice(s.prefix.length+1)),f=source.get(r.path),v={git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes};ck("Seam committed row "+n,r.path.startsWith(s.prefix+"/")&&!seam.has(r.path)&&t?.sha===r.git_blob&&t.size===r.bytes&&t.mode==="100644"&&f&&eq(v,{git_blob:f.git_blob_sha,sha256:f.sha256,bytes:f.bytes}),r.git_blob);seam.set(r.path,v);}
 ck("exact existing paths",existing.count===1242&&existing.graft===c.graft.sha&&eq(existing.files,Object.fromEntries(seam)));
 ck("four unflushed paths excluded",s.unflushed_file_rows.length===4&&s.unflushed_file_rows.every(r=>!seam.has(r.path)&&source.get(r.path)?.git_blob_sha===r.git_blob));
 ck("reuse registry complete",reuse.count===1942&&Object.keys(reuse.records).length===1942&&reuse.new_object_assumptions===0&&reuse.status==="EXACT_PREVIOUSLY_PUBLISHED_BYTE_IDENTITIES_NOT_A_MODULE_MAP_UNION");
 const counts={POSTLATE_COMPLETE_ORIGINAL_CUSTODY:0,SEAM_PARTIAL_FRESH_CANONICAL_CUSTODY:0};
 for(const[sha,r]of Object.entries(reuse.records)){const m=r.authority==="POSTLATE_COMPLETE_ORIGINAL_CUSTODY"?post:r.authority==="SEAM_PARTIAL_FRESH_CANONICAL_CUSTODY"?seam:null;ck("exact previously published blob "+sha,m&&sha===r.git_blob&&eq(m.get(r.authority==="POSTLATE_COMPLETE_ORIGINAL_CUSTODY"?r.example_path:r.path),{git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes}));counts[r.authority]++;}
 ck("authority partition 1824 and 118",counts.POSTLATE_COMPLETE_ORIGINAL_CUSTODY===1824&&counts.SEAM_PARTIAL_FRESH_CANONICAL_CUSTODY===118);
 const large=reuse.records["77d4b9c604011a623affcb3ddaec82def6758778"];
 ck("large Depth2 retained in PostLate",large.bytes===39635184&&large.sha256==="f261054e3737312fb6b3e841a1015ff987bb9f88b3d3a17fce4d9f22e2cae1ea"&&large.authority==="POSTLATE_COMPLETE_ORIGINAL_CUSTODY"&&large.example_path.endsWith("/RankDataRecovered/Depth2.olean"));
 const checkout=j("contract").checkout,wd=j("workflow_inverse"),wf=i.workflow.text,sparse=wf.split("          sparse-checkout: |\n")[1].split("          sparse-checkout-cone-mode:")[0].trim().split("\n").map(x=>x.trim().slice(1));
 ck("exact 33 sparse selectors",checkout.length===33&&new Set(sparse).size===33&&eq(sparse,checkout.map(r=>r.path))&&eq(wd.checkout,checkout));
 const expected=new Map([[c.control_prefix+"/publish_original_artifacts.py",i.publisher.pin],[c.control_prefix+"/BLOB_REUSE.json",i.reuse_map.pin],[c.control_prefix+"/EXISTING_PATHS.json",i.existing_paths.pin]]);
 let parts=0;
 for(const key of ["receipt_parts","data_parts"]){const m=j(key),a=c.archives.find(x=>x.id===m.artifact_id);ck(key+" exact whole archive binding",a&&eq(a.parts,i[key].pin)&&a.bytes===m.archive_bytes&&a.sha256===m.archive_sha256&&m.recompression===false);let offset=0;const mp=c.graft.path+"/original_archives/"+m.artifact_id+"/PARTS.json";expected.set(mp,i[key].pin);ck(key+" full manifest retained",eq(existing.files[mp],i[key].pin));
  for(const[n,r]of m.parts.entries()){const pin={git_blob:r.git_blob_sha,sha256:r.sha256,bytes:r.bytes};ck(key+" exact range and part "+n,r.path===c.graft.path+"/original_archives/"+m.artifact_id+"/part-"+String(n).padStart(3,"0")+".bin"&&r.offset===offset&&r.bytes===Math.min(4194304,m.archive_bytes-offset)&&eq(existing.files[r.path],pin),r.git_blob_sha);offset+=r.bytes;parts++;expected.set(r.path,pin);}
  ck(key+" complete contiguous range",offset===m.archive_bytes&&m.parts.length===Math.ceil(offset/4194304));
 }
 ck("all 28 opaque parts accounted",parts===28&&expected.size===33);
 for(const[n,r]of checkout.entries())ck("runtime input "+n,eq(expected.get(r.path),r.pin),r.path);
 return{schema:"p196.e8.seam-saved-archive-completion.independent-provenance-checks.v1",status:"PASS",check_count:out.length,checks:out,canonical_nodes:{Seam:196,PostLate:272},committed_files:{Seam:1242,PostLate:1961},reuse_identities:1942,saved_parts:28,opaque_body_reads:0,original_requests:0};
}
