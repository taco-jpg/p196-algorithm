function readNative67Cloud(path){
 const hs=load("native67_cloud_headers").filter(x=>x.path===path);if(hs.length!==1)throw Error("unique emitted path "+path);const h=hs[0],cs=[...(load("native67_cloud_chunks")[path]||[])].sort((a,b)=>a.index-b.index);
 if(cs.length!==h.parts||cs.some((x,i)=>x.index!==i))throw Error("chunk extent "+path);
 const R=new Function(load("native66_recovery_decoder_raw")+";return{recoveryBase64,recoveryHashState};")(),D=new Function(load("native67_cloud_codec_raw")+";return{inflateP196Zlib,decodeP196Utf8,encodeP196Base64};")(),H=new Function(load("hash_helpers")+";return{utf8};")();
 const z=R.recoveryBase64(cs.map(x=>x.data).join(""));if(z.length!==h.zlib_bytes||R.recoveryHashState("sha256").update(z).digest()!==h.zlib_sha256)throw Error("compressed identity "+path);
 const bytes=D.inflateP196Zlib(z,h.bytes),pin={git_blob:R.recoveryHashState("sha1").update(H.utf8("blob "+bytes.length+"\0")).update(bytes).digest(),bytes:bytes.length,sha256:R.recoveryHashState("sha256").update(bytes).digest()};
 if(pin.git_blob!==h.git_blob||pin.bytes!==h.bytes||pin.sha256!==h.sha256)throw Error("uncompressed identity "+path);
 return{path,pin,header:h,bytes,text:()=>D.decodeP196Utf8(bytes),base64:()=>D.encodeP196Base64(bytes)};
}