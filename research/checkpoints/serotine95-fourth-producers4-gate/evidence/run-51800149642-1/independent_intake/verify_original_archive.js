function verifyClassifierOriginalArchive(parts,metadata,bundle,inflateRaw,onBatch){
 const {U,G,verifyMemberBatch}=bundle,{chunks,members,fileManifest,receipt}=metadata,checks=[];
 const ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error("Classifier archive: "+name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("fixed_chunk_count",parts.length===19&&chunks.chunks.length===19,parts.length);
 ck("original_size_cap",chunks.bytes===38850129&&chunks.bytes<=67108864,chunks.bytes);
 const zip=new Uint8Array(chunks.bytes);let offset=0;
 for(let i=0;i<parts.length;i++){
  const q=chunks.chunks[i],b=U.b64decode(parts[i]);
  ck("consecutive_chunk:"+i,q.index===i&&q.offset===offset&&b.length===q.bytes,{index:i,offset,bytes:b.length});
  zip.set(b,offset);offset+=b.length;
 }
 ck("exact_reconstructed_length",offset===chunks.bytes,offset);
 const zipPin={bytes:zip.length,sha256:U.sha256(zip),git_blob:G(zip,U)};
 ck("whole_zip_sha256",zipPin.sha256===chunks.sha256&&zipPin.sha256===receipt.original_archive_sha256&&zipPin.sha256==="36b623324f37cef4a7f536b7e09a8e0b9e1802b8b2101cf14b610090bfeeea99",zipPin.sha256);
 ck("whole_zip_git_blob",zipPin.git_blob===chunks.original_zip_git_blob&&zipPin.git_blob===receipt.original_zip_git_blob&&zipPin.git_blob==="d58eff923e8339d30bda21052b97fac2cf1bf1d0",zipPin.git_blob);
 const index=U.indexZip(zip);
 ck("safe_original_directory",index.count===204&&index.count===members.member_count&&index.count<=240&&index.uncompressed_bytes===members.uncompressed_bytes&&index.uncompressed_bytes<=268435456,{count:index.count,uncompressed:index.uncompressed_bytes});
 ck("all_original_member_names",eq(index.entries.map(x=>x.path).sort(),Object.keys(members.members).sort()),index.count);
 ck("whole_zip_file_manifest",fileManifest.files["original-artifact.zip"].bytes===zipPin.bytes&&fileManifest.files["original-artifact.zip"].sha256===zipPin.sha256&&fileManifest.files["original-artifact.zip"].git_blob===zipPin.git_blob,zipPin);
 for(const e of index.entries){
  const p=members.members[e.path],f=fileManifest.files[p.carrier_path];
  ck("directory_pin:"+e.path,e.bytes===p.bytes&&e.compressed_bytes===p.compressed_bytes&&e.method===p.compression&&e.crc32===p.crc32&&e.bytes<=67108864,{bytes:e.bytes,crc32:e.crc32,compression:e.method});
  ck("carrier_file_pin:"+e.path,!!f&&f.bytes===p.bytes&&f.sha256===p.sha256&&f.git_blob===p.git_blob,p.carrier_path);
 }
 const records=[],texts={},batches=[];const paths=index.entries.map(x=>x.path);
 for(let i=0;i<paths.length;i+=32){
  const group=paths.slice(i,i+32),out=verifyMemberBatch(zip,index,members,inflateRaw,U,group);
  ck("disjoint_member_batch:"+i,out.results.length===group.length&&out.results.every((r,j)=>r.path===group[j]&&r.verified===true),group.length);
  records.push(...out.results);Object.assign(texts,out.texts);
  batches.push({index:batches.length,first:i,count:group.length,paths:group,status:"PASS"});
  if(onBatch)onBatch({checks:checks.slice(),records:records.slice(),texts:{...texts},batches:batches.slice(),archive:zipPin,index});
 }
 ck("all_members_verified_once",records.length===204&&new Set(records.map(x=>x.path)).size===204,records.length);
 return {schema:"p196-classifier-original-archive-intake-v1",status:"PASS",checks,checks_passed:checks.length,checks_failed:0,archive:zipPin,index,records,texts,batches,member_crc_sha_git_verified_count:records.length,old_archive_validators_invoked:0};
}
