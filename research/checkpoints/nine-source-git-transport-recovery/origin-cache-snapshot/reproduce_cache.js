function reproduceOriginCache(readText){
 const base="research/checkpoints/nine-source-git-transport-recovery",docs=base+"/origin-cache-snapshot";
 const manifest=JSON.parse(readText(base+"/GIT_ORIGIN_CACHE.json")),addresses_text=readText(docs+"/READ_ADDRESSES.json"),original_metadata_text=readText(base+"/ORIGIN_COMMIT_METADATA.json");
 const make=Function(readText(docs+"/hash_factory.js")+";return makeHash;")();
 const h=make(readText(docs+"/streaming_digests.js"),readText(docs+"/hash_text.js")),H=s=>{const p=h(s);return{bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob};};
 const texts={};
 for(const e of manifest.entries)if(e.verification_method==="complete_utf8_bytes_sha256_git_blob_and_original_tree_path"&&!(e.expected.git_blob_sha1 in texts))texts[e.expected.git_blob_sha1]=readText(e.cache_path);
 const input={manifest,addresses:JSON.parse(addresses_text),addresses_text,original_metadata:JSON.parse(original_metadata_text),original_metadata_text,trees:JSON.parse(readText(docs+"/ORIGINAL_TREE_METADATA.json")),texts};
 const check=Function(readText(docs+"/check_origin_cache.js")+";return checkOriginCache;")(),actual=check(input,H);
 if(JSON.stringify(actual)!==JSON.stringify(JSON.parse(readText(docs+"/DATA_SNAPSHOT_CHECKS.json"))))throw Error("Returned cache static reproduction differs");
 return actual;
}
