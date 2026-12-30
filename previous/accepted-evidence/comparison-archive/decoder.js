return function(H, codec, fromBase64, fromUTF8, completeLog, selection, maxExpanded=268435456) {
 const need=(v,c)=>{if(!v)throw Error(c);}, same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 need(typeof completeLog==="string" && H.utf8(completeLog).length<=39845888,"LOG_LIMIT");
 need(Number.isInteger(maxExpanded)&&maxExpanded>0&&maxExpanded<=2228224000,"EXPANSION_BOUND");
 const chunks=[], manifests=[];
 for(const line of completeLog.split("\n")){
  for(const [prefix,list] of [["P196_SOURCE_REPORT_CHUNK ",chunks],["P196_SOURCE_REPORT_MANIFEST ",manifests]]){
   const at=line.indexOf(prefix); if(at<0)continue;
   const tail=line.slice(at+prefix.length).trim(); if(!tail.startsWith("{"))continue;
   list.push(JSON.parse(tail));
  }
 }
 need(manifests.length===1,"ONE_COMPLETE_MANIFEST");
 const m=manifests[0];
 need(m.schema==="p196.main51.source-comparison.publication.v1.log"&&m.complete===true
      &&m.encoding==="base64"&&m.raw_chunk_bytes===18432&&m.archive.bytes<=23068672,
      "MANIFEST_DOMAIN");
 need(chunks.length===m.chunks.length&&chunks.length===Math.ceil(m.archive.bytes/18432)
      &&chunks.length<=1252,"CHUNK_COUNT");
 const gzip=new Uint8Array(m.archive.bytes);let offset=0;
 for(let i=0;i<chunks.length;i++){
  const c=chunks[i], declared=m.chunks[i];
  need(c.index===i&&c.offset===offset&&typeof c.data==="string"
       &&/^[A-Za-z0-9+/]*={0,2}$/.test(c.data),"CHUNK_ORDER_OR_ENCODING");
  const raw=fromBase64(c.data), encoded=H.utf8(c.data);
  need(raw.length>0&&raw.length<=18432&&same(H.identity(raw),c.raw)
       &&same(H.identity(encoded),c.base64),"CHUNK_IDENTITIES");
  need(declared.index===i&&declared.offset===offset&&same(declared.raw,c.raw)
       &&same(declared.base64,c.base64),"MANIFEST_CHUNK_JOIN");
  need(offset+raw.length<=gzip.length,"CHUNK_OVERFLOW");gzip.set(raw,offset);offset+=raw.length;
 }
 need(offset===gzip.length&&same(H.identity(gzip),m.archive),"WHOLE_GZIP_IDENTITY");
 const u32=(a,p)=>(a[p]|a[p+1]<<8|a[p+2]<<16|a[p+3]<<24)>>>0;
 need(gzip.length>=18&&gzip[0]===31&&gzip[1]===139&&gzip[2]===8
      &&gzip[3]===0&&u32(gzip,4)===0,"EXACT_GZIP_HEADER");
 const expected=u32(gzip,gzip.length-4);
 need(expected<=maxExpanded&&expected%512===0,"TAR_EXPANSION_BOUND");
 const tar=codec.inflate(gzip.subarray(10,gzip.length-8),expected,maxExpanded);
 need(codec.crc32(tar)===u32(gzip,gzip.length-8),"GZIP_CRC");
 const ascii=(a,p,n)=>{let s="";for(let i=p;i<p+n;i++){need(a[i]<128,"TAR_ASCII");s+=String.fromCharCode(a[i]);}return s;};
 const octal=(h,p,n)=>{const s=ascii(h,p,n).replace(/\0.*$/,"").trim();need(/^[0-7]*$/.test(s),"TAR_OCTAL");return s?parseInt(s,8):0;};
 const zero=a=>{for(const b of a)if(b!==0)return false;return true;};
 const allowed=new Set(["started.json","result.json",
  ...["owned-fixtures","source-comparison","finite-source-export"].flatMap(x=>[".started.json",".result.json",".stdout",".stderr"].map(y=>"phases/"+x+y)),
  ...selection.comparison_outputs.map(x=>"comparison/"+x),
  ...selection.finite_outputs.map(x=>"finite-inputs/"+x)]);
 const files=[], byPath={}, fileIds={};let p=0,total=0,terminated=false;
 while(p+512<=tar.length){
  const h=tar.subarray(p,p+512);
  if(zero(h)){need(p+1024<=tar.length&&zero(tar.subarray(p)),"TAR_END_PADDING");terminated=true;break;}
  const stored=octal(h,148,8);let sum=0;for(let j=0;j<512;j++)sum+=j>=148&&j<156?32:h[j];
  need(sum===stored&&ascii(h,257,6)==="ustar\0"&&ascii(h,263,2)==="00","TAR_HEADER");
  const path=ascii(h,0,100).replace(/\0.*$/,"");
  need(allowed.has(path)&&!Object.hasOwn(byPath,path)&&zero(h.subarray(345,500))
       &&zero(h.subarray(157,257))&&(h[156]===0||h[156]===48),"TAR_MEMBER_TYPE_PATH");
  need(octal(h,100,8)===384&&octal(h,108,8)===0&&octal(h,116,8)===0
       &&octal(h,136,12)===0,"TAR_MEMBER_METADATA");
  const size=octal(h,124,12), cap=path.startsWith("comparison/")||path.startsWith("finite-inputs/")?536870912:16777216;
  need(size<=cap&&p+512+size<=tar.length,"TAR_MEMBER_LENGTH");
  const data=tar.subarray(p+512,p+512+size), id=H.identity(data);total+=size;
  need(total<=2227175424,"TAR_TOTAL");
  let text=null, utf8=true;try{text=fromUTF8(data);}catch(_){utf8=false;}
  byPath[path]={identity:id,complete_utf8:text,complete_bytes: utf8?null:data};
  fileIds[path]=id;files.push({path,identity:id,encoding:utf8?"utf8":"bytes"});
  const next=p+512+Math.ceil(size/512)*512;
  need(zero(tar.subarray(p+512+size,next)),"TAR_MEMBER_PADDING");p=next;
 }
 need(terminated&&Object.hasOwn(byPath,"started.json")&&Object.hasOwn(byPath,"result.json"),"TAR_COMPLETENESS");
 const result=JSON.parse(byPath["result.json"].complete_utf8);
 need(result.schema==="p196.main51.source-comparison.ci.v1"&&result.native_execution===false
      &&result.native_verification_credit===null&&result.driver_cli_invoked===false,"RESULT_SCOPE");
 for(const domain of ["comparison","finite_inputs"]){
  const phase=result[domain];
  if(phase?.files)for(const r of phase.files)need(same(fileIds[r.path],r.identity),"RESULT_FILE_JOIN");
 }
 const catalog=byPath["comparison/output-catalog.json"];
 if(catalog){
  const c=JSON.parse(catalog.complete_utf8);
  need(c.schema==="p196.source-comparison-output-catalog.v1"&&c.catalog_self_identity_excluded===true,"COMPARISON_CATALOG");
  let sum=0;
  for(const r of c.complete_records){
   need(same(fileIds["comparison/"+r.path],r),"COMPARISON_CATALOG_MEMBER");sum+=r.bytes;
  }
  need(sum===c.total_prior_bytes,"COMPARISON_CATALOG_TOTAL");
 }
 return {schema:"p196.main51.whole-log-reconstruction.v1",complete:true,
   whole_log_identity:H.pin(completeLog),gzip_identity:H.identity(gzip),
   tar_identity:H.identity(tar),member_count:files.length,member_bytes:total,
   files,by_path:byPath,result,execution_status:result.status,source_only:true,native_acceptance:null};
};