function verifySavedBinary(response,H){
 const s=response.structuredContent;
 if(s.encoding!=="base64"||s.sha!=="5eaea55f800bba4ebc3738790a33155368232f0e")throw Error("Saved Git binary identity differs");
 const text=s.content.replace(/\r?\n/g,""),alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 if(text.length%4)throw Error("Base64 length");
 const padding=text.endsWith("==")?2:text.endsWith("=")?1:0;
 const bytes=new Uint8Array(text.length/4*3-padding);let at=0;
 for(let i=0;i<text.length;i+=4){const a=alpha.indexOf(text[i]),b=alpha.indexOf(text[i+1]),c=alpha.indexOf(text[i+2]),d=alpha.indexOf(text[i+3]);
  if(a<0||b<0)throw Error("Base64 alphabet");
  bytes[at++]=(a<<2)|(b>>>4);
  if(text[i+2]==="="){if(i+4!==text.length||text[i+3]!=="="||(b&15))throw Error("Base64 padding");}
  else {if(c<0)throw Error("Base64 alphabet");bytes[at++]=((b&15)<<4)|(c>>>2);
   if(text[i+3]==="="){if(i+4!==text.length||(c&3))throw Error("Base64 padding");}
   else {if(d<0)throw Error("Base64 alphabet");bytes[at++]=((c&3)<<6)|d;}}
 }
 if(at!==bytes.length)throw Error("Base64 decoded length");
 const header=H.utf8("blob "+bytes.length+"\0"),git=new Uint8Array(header.length+bytes.length);git.set(header);git.set(bytes,header.length);
 let crc=0xffffffff;for(const b of bytes){crc^=b;for(let k=0;k<8;k++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}
 const result={bytes:bytes.length,sha256:H.sha256bytes(bytes),git_blob_sha1:H.sha1bytes(git),crc32:((crc^0xffffffff)>>>0).toString(16).padStart(8,"0")};
 if(result.bytes!==4250688||result.sha256!=="c47a336a3830adea8467aa8e8289b799528b65226e0f6f0389e329176115f2e8"||result.git_blob_sha1!==s.sha||result.crc32!=="7ab56278")throw Error("Saved binary bytes differ");
 return {schema:1,status:"PASS_SAVED_GIT_BINARY_DATA_READ",...result,saved_git_ref:"67c90f7541ced8015e1b7f919cd4e6daee675be9",saved_git_path:"research/checkpoints/f86-fourteen-plateau-repaired-native-20261225/selected_custody/selected_originals/r64-eight17-twelve-fourteen-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenTwelveSupport.olean",transport:"Saved Git file base64; only transport line wrapping removed; full decoded identity verified.",original_endpoint_requests:0};
}
