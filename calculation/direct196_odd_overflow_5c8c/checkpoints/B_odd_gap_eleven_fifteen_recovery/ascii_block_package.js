function encodeAsciiBlocks(name,text,codec,integrity){
 const files={},blocks=[],span=262144;
 for(let offset=0;offset<text.length;offset+=span){
  const raw=text.slice(offset,offset+span),encoded=codec.encodeLzw16(raw);
  if(codec.decodeLzw16(encoded)!==raw)throw Error("block codec roundtrip");
  const block={offset,bytes:raw.length,sha256:integrity.sha256(raw),git_blob:integrity.git(raw),parts:[]};
  for(let at=0,n=1;at<encoded.length;at+=60000,n++){
   const path=name+".blocks/"+String(blocks.length).padStart(4,"0")+"_"+String(n).padStart(2,"0")+".txt",body=encoded.slice(at,at+60000)+"\n";
   files[path]=body;block.parts.push({path,bytes:body.length,sha256:integrity.sha256(body),git_blob:integrity.git(body)});
  }
  blocks.push(block);
 }
 const manifest={schema:"p196.ascii-lzw-blocks.v1",logical_path:name,encoding:"Independent262144-character ASCII blocks; LZW16 reset65535; concatenate part text after removing exactly one appended LF.",bytes:text.length,sha256:integrity.sha256(text),git_blob:integrity.git(text),blocks};
 files[name+".assembly.json"]=JSON.stringify(manifest,null,2)+"\n";return{files,manifest};
}
function decodeAsciiBlocks(manifest,read,codec,integrity){
 const chunks=[];let offset=0;for(const b of manifest.blocks){if(b.offset!==offset)throw Error("block offset");const code=b.parts.map(p=>{const s=read(p.path);if(s.length!==p.bytes||integrity.sha256(s)!==p.sha256||integrity.git(s)!==p.git_blob||!s.endsWith("\n"))throw Error("physical block");return s.slice(0,-1);}).join(""),raw=codec.decodeLzw16(code);
 if(raw.length!==b.bytes||integrity.sha256(raw)!==b.sha256||integrity.git(raw)!==b.git_blob)throw Error("logical block");chunks.push(raw);offset+=raw.length;}
 const text=chunks.join("");if(text.length!==manifest.bytes||integrity.sha256(text)!==manifest.sha256||integrity.git(text)!==manifest.git_blob)throw Error("whole logical payload");return text;
}
