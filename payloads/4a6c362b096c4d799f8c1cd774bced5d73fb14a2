function assembleA0Original5971DataSourceInput(manifest,parts,U) {
"use strict";
if(manifest.schema!=="p196-a0-original5971-data-source-recovery-manifest-v1"||!Array.isArray(parts)||parts.length!==manifest.part_count||manifest.parts.length!==parts.length)throw Error("Wrong complete source parts");
const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
let body="",offset=0;
for(let i=0;i<parts.length;i++){
 const p=manifest.parts[i],text=typeof parts[i]==="string"?parts[i]:parts[i].body;
 if(p.index!==i||p.offset!==offset||typeof text!=="string")throw Error("Wrong ordered source segment");
 const bytes=U.utf8Encode(text,1048576),record=U.rawIdentity(bytes);
 if(!eq(record,p.record))throw Error("Wrong source segment identity");
 body+=text;offset+=record.bytes;
}
const record=U.rawIdentity(U.utf8Encode(body,33554432));
if(offset!==manifest.whole.bytes||!eq(record,manifest.whole))throw Error("Wrong whole source input identity");
return {body,record,value:JSON.parse(body)};
}
