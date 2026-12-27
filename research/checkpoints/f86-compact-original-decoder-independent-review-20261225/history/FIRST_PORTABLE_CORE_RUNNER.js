"use strict";
function runIndependentDeflateCore(C,H,B) {
 const rows=[],observations=[];
 for(const f of B.valid){try{const d=C.gunzipCompactBounded(f.gzip,f.raw.length);rows.push({name:f.name,pass:d.bytes.length===f.raw.length&&d.bytes.every((x,i)=>x===f.raw[i]),blocks:d.blocks,raw_bytes:d.bytes.length,gzip_bytes:f.gzip.length,raw_sha256:H.sha256bytes(d.bytes),max_distance:d.max_distance,max_length:d.max_length});}catch(e){rows.push({name:f.name,pass:false,error:String(e)});}}
 for(const f of B.invalid){let error=null;try{C.gunzipCompactBounded(f.gzip,f.expectedBytes);}catch(e){error=String(e);}rows.push({name:f.name,pass:error!==null,error});}
 for(const f of B.observation){try{const d=C.gunzipCompactBounded(f.gzip,f.expectedBytes);observations.push({name:f.name,accepted:true,raw_exact:d.bytes.length===f.raw.length&&d.bytes.every((x,i)=>x===f.raw[i]),gzip_hex:Array.from(f.gzip,x=>x.toString(16).padStart(2,"0")).join(""),bytes:d.bytes.length});}catch(e){observations.push({name:f.name,accepted:false,error:String(e)});}}
 return {rows,observations};
}
