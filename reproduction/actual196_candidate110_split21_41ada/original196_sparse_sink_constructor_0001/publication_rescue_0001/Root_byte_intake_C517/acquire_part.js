async function acquireExactBinaryPart(r,context){
 const H=eval(load("rootHashModuleCode")+";({sha256Bytes,sha1Bytes,utf8Bytes,describe})"),decode=eval("("+load("rootStrictBase64BytesFn")+")");
 const key=context.key+":part:"+r.git_blob,old=load(key+"Verified");
 if(old){if(old.bytes!==r.bytes||old.sha256!==r.sha256||old.git_blob!==r.git_blob)throw Error("Cached part identity conflict");return old;}
 let bytes,source;const cache=load("rootVerifiedRawGit:"+r.git_blob);
 if(cache&&typeof load(cache.raw_key)==="string"){bytes=H.utf8Bytes(load(cache.raw_key));source="EXACT_PREVIOUSLY_VERIFIED_UTF8_RAW";}
 else{if(load(key+"Attempted"))throw Error("Part GET already closed "+r.git_blob);store(key+"Attempted",true);
  const request={repository_full_name:"taco-jpg/p196-algorithm",ref:context.commit,path:context.prefix+"/"+r.path,encoding:"base64"};store(key+"Request",request);
  const t=await tools.mcp__codex_apps__github_fetch_file(request);store(key+"Tool",t);
  if(t.isError)throw Error("Part provider error "+r.git_blob);
  const x=t.structuredContent;if(!x||x.encoding!=="base64"||x.git_lfs_pointer===true||x.sha!==r.git_blob||typeof x.content!=="string")throw Error("Part provider contract");
  store(key+"Base64",x.content);bytes=decode(x.content);source="IMMUTABLE_FILE_BASE64";
 }
 if(bytes.length!==r.bytes)throw Error("Part length");
 const d={bytes:bytes.length,sha256:H.sha256Bytes(bytes).sha256,git_blob:H.sha1Bytes(H.utf8Bytes("blob "+bytes.length+"\0").concat(bytes))};
 if(d.sha256!==r.sha256||d.git_blob!==r.git_blob)throw Error("Part identity");
 const result={path:r.path,...d,status:"PASS_EXACT_OPAQUE_PART_BYTES",source,raw_storage_key:source==="IMMUTABLE_FILE_BASE64"?key+"Base64":cache.raw_key,raw_encoding:source==="IMMUTABLE_FILE_BASE64"?"base64":"utf8"};
 store(key+"Verified",result);
 if(source==="IMMUTABLE_FILE_BASE64")store(key+"Tool",{status:"EXACT_PROVIDER_BASE64_BODY_PRESERVED_SEPARATELY",request:load(key+"Request"),raw_storage_key:key+"Base64",encoding:"base64",git_blob:r.git_blob,bytes:r.bytes,isError:false});
 return result;
}
