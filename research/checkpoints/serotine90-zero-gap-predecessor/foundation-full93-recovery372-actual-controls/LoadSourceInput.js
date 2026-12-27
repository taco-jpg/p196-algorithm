function assembleRecovery372ActualControlSourceInput(manifest,parts,U){
"use strict";
if(!manifest||manifest.schema!=="p196-foundation-full93-recovery372-controls-source-input-manifest-v1")throw Error("Wrong source manifest");
if(!Array.isArray(parts)||parts.length!==8||manifest.parts.length!==8)throw Error("All eight complete input parts required");
let offset=0,raw="";
for(let i=0;i<8;i++){
 const row=manifest.parts[i],part=parts[i];
 if(row.index!==i+1||row.offset!==offset||typeof part.body!=="string")throw Error("Wrong input part order or offset");
 const rec=U.rawIdentity(U.utf8Encode(part.body,33554432));
 U.assertIdentity(rec,row.record,"Complete source input part "+(i+1));
 if(part.record)U.assertIdentity(rec,part.record,"Supplied source part identity");
 if(rec.bytes>900000)throw Error("Source input part exceeds fixed cap");
 raw+=part.body;offset+=rec.bytes;
}
const record=U.rawIdentity(U.utf8Encode(raw,33554432));
U.assertIdentity(record,manifest.assembled_record,"Whole assembled source input");
if(offset!==record.bytes||manifest.concatenation!=="Exact ordered raw UTF-8 parts with no separator")throw Error("Wrong assembly boundary");
return{body:raw,record,value:JSON.parse(raw)};
}
