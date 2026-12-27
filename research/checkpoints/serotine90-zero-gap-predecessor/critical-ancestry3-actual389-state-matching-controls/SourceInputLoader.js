function assembleAncestry389MatchingControlsSource(M,parts,U){
"use strict";
const req=(x,m)=>{if(!x)throw Error(m);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
req(M.schema==="p196-ancestry3-actual389-matching-control-source-input-manifest-v1","Wrong source manifest");
req(Array.isArray(parts)&&parts.length===M.parts.length&&parts.length===8,"Eight complete source parts required");
for(let j=0;j<parts.length;j++){req(M.parts[j].ordinal===j+1,"Part order");req(typeof parts[j]==="string"&&eq(id(parts[j]),M.parts[j].record),"Exact part "+(j+1));}
const body=parts.join("");req(eq(id(body),M.whole),"Exact complete source input");
const input=JSON.parse(body);
req(eq(id(JSON.stringify(input.controls_inverse.value,null,2)+"\n"),M.complete_inverse),"Exact complete inverse");
return input;
}
