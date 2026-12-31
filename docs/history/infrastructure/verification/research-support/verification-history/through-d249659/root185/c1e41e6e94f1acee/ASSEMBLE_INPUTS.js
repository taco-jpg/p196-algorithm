"use strict";
if(typeof B.hash_helper!=="string")throw Error("Missing exact checksum helper");
const H=new Function(B.hash_helper)(),same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
if(!same(H.pin(B.hash_helper),M.hash_helper))throw Error("Checksum helper identity mismatch");
const files={};
for(const[k,pin]of Object.entries(M.files)){const body=B[k];if(typeof body!=="string"||!same(H.pin(body),pin))throw Error("Exact input mismatch: "+k);files[k]={body,pin};}
return {schema:M.input_schema,hash_helper:B.hash_helper,files,review_scope:M.review_scope};