function assembleA0Original5971IndependentSourceInput(M,parts,U) {
"use strict";
const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
const equal=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
if(M.schema!=="p196-a0-original5971-independent-source-input-recovery-v1"||!equal(id(M.author_source_manifest.body),M.author_source_manifest.record)||!equal(id(M.independent_supplement.body),M.independent_supplement.record))throw Error("Wrong independent source recovery");
const A=JSON.parse(M.author_source_manifest.body);
if(!Array.isArray(parts)||parts.length!==A.part_count||A.parts.length!==parts.length)throw Error("Wrong complete source parts");
let body="",offset=0;
for(let i=0;i<parts.length;i++){
 const text=typeof parts[i]==="string"?parts[i]:parts[i].body,p=A.parts[i],record=id(text);
 if(p.index!==i||p.offset!==offset||!equal(record,p.record))throw Error("Wrong source part");
 body+=text;offset+=record.bytes;
}
if(offset!==A.whole.bytes||!equal(id(body),A.whole))throw Error("Wrong whole authored source input");
const value={schema:M.assembled_schema,author_source_input:{record:A.whole,body},independent_supplement:M.independent_supplement};
const raw=JSON.stringify(value,null,2)+"\n",record=id(raw);
if(!equal(record,M.whole))throw Error("Wrong whole independent source input");
return {body:raw,record,value};
}
