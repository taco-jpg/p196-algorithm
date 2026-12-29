/* Assemble the exact review input through a caller-supplied readGit(blobId).
   readGit must return complete UTF-8 text. This performs no proof or workflow action. */
async function reproduceHostedReview(manifest,readGit,pin,reviewHosted){
 const cache=new Map;
 const normal=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob||p.git_blob_sha1});
 async function get(p){const id=p.git_blob||p.blob;if(!cache.has(id))cache.set(id,await readGit(id));const b=cache.get(id);if(JSON.stringify(normal(pin(b)))!==JSON.stringify(normal(p)))throw Error("Exact input "+id);return b;}
 const capsule=await get(manifest.selected_capsule),native_capsule=await get(manifest.native_capsule),old_hosted_capsule=await get(manifest.prior_hosted_capsule);
 const M=JSON.parse(capsule),N=JSON.parse(native_capsule),O=JSON.parse(old_hosted_capsule),files={},native_files={},old_hosted={};
 for(const r of M.files)files[r.relative_path]=await get(r);
 for(const r of N.files)native_files[r.relative_path]=await get(r);
 for(const k of manifest.old_comparison_paths){const row=O.files.find(r=>r.relative_path===k);if(!row)throw Error("Missing original "+k);old_hosted[k]=await get(row);}
 const observations=JSON.parse(await get(manifest.read_only_observations)),fixtures=JSON.parse(await get(manifest.fixture_results));
 return reviewHosted({capsule,workflow:await get(M.workflow),files,native_capsule,native_files,old_hosted_capsule,old_hosted,observations,fixtures},pin);
}
