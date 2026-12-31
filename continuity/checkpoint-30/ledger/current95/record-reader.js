return function(H,C,tools,store,load){const eq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob,need=(v,c)=>{if(!v)throw Error(c);};
 return async function read(path,cap=33554432){const cached=load("ledger95:decoded:"+path);if(cached)return cached;
  const catalog=JSON.parse(load("ledger95:actual:catalog").body),matches=catalog.files.filter(x=>x.path===path);need(matches.length===1,"EXACT_CATALOG_PATH");const row=matches[0];
  need(row.compression==="gzip"&&row.whole_inverse_verified===true&&row.identity.bytes<=cap&&row.compressed_identity.bytes<=33554432&&row.parts.length>0&&row.parts.length<=64,"BOUNDED_ORIGINAL_FILE");
  const chunks=[],providers=[];let offset=0;
  for(const part of row.parts){need(/^files\/[0-9]{4}\/[0-9]{4}\.gzpart$/.test(part.path)&&part.offset===offset&&part.identity.bytes>0&&part.identity.bytes<=8388608,"ORDERED_GZIP_PART");
   const key="ledger95:base64-provider:"+part.path;let r=load(key);if(!r){r=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",path:part.path,ref:"0289482ae874067b9452401994a72fef15d8447c",encoding:"base64"});store(key,r);}
   need(!r.isError&&r.structuredContent?.encoding==="base64"&&r.structuredContent.sha===part.identity.git_blob,"EXACT_BINARY_PROVIDER");const body=C.base64(r.structuredContent.content);need(eq(H.identity(body),part.identity),"WHOLE_GZIP_PART");
   chunks.push(body);providers.push({path:part.path,identity:part.identity,provider_sha:r.structuredContent.sha});offset+=body.length;
  }
  need(offset===row.compressed_identity.bytes,"COMPLETE_COMPRESSED_LENGTH");const bytes=new Uint8Array(offset);let at=0;for(const chunk of chunks){bytes.set(chunk,at);at+=chunk.length;}need(eq(H.identity(bytes),row.compressed_identity),"WHOLE_COMPRESSED_IDENTITY");
  const original=C.gunzip(bytes,row.identity.bytes,cap);need(eq(H.identity(original),row.identity),"WHOLE_ORIGINAL_IDENTITY");const body=C.utf8(original);need(eq(H.pin(body),row.identity),"EXACT_UTF8_ROUNDTRIP");
  const result={body,identity:row.identity,compressed_identity:row.compressed_identity,part_providers:providers,CRC_checked:true,ordinary_Git_only:true,original_Actions_requests:0};store("ledger95:decoded:"+path,result);return result;
 };};