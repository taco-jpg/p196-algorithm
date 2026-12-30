function parseOriginalPublicData06(joblog,H,inflate){
const checks=[],ok=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error(id)},prefix="P196_EXISTING_PUBLIC_LOG_DATA_V1 ";
const rows=[];for(const line of joblog.split("\n")){const at=line.indexOf(prefix);if(at<0)continue;const raw=line.slice(at+prefix.length).replace(/\r$/,"");ok("bounded data record "+rows.length,H.utf8(raw).length<=65536);rows.push(JSON.parse(raw))}
const meta=rows[0],end=rows.at(-1);ok("single complete current transport",meta?.kind==="META"&&end?.kind==="DONE"&&rows.filter(x=>x.kind==="META").length===1&&rows.filter(x=>x.kind==="DONE").length===1);
ok("fixed original artifact scope",meta.scope==="272repair02-public-log"&&meta.artifact_id===18241469966&&end.scope===meta.scope&&end.bundle_id===meta.bundle_id);
ok("data only zero new proof and write calls",end.native_calls===0&&end.provider_calls===0&&end.git_writes===0&&end.component_admission===false);
ok("exact current document inventory",meta.documents.length===2&&meta.documents[0].path==="PUBLIC_EXPORT.zlib"&&meta.documents[1].path==="INVENTORY.json"&&end.document_count===2&&end.prior_records===rows.length-1);
const base64=(s)=>{if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Canonical base64 syntax");const c="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",pad=s.endsWith("==")?2:s.endsWith("=")?1:0;let n=s.length/4*3-pad,a=new Uint8Array(n),p=0;for(let i=0;i<s.length;i+=4){const x=c.indexOf(s[i]),y=c.indexOf(s[i+1]),z=s[i+2]==="="?0:c.indexOf(s[i+2]),w=s[i+3]==="="?0:c.indexOf(s[i+3]);if(i+4===s.length&&((pad===2&&(y&15))||(pad===1&&(z&3))))throw Error("Noncanonical padding bits");const v=(x<<18)|(y<<12)|(z<<6)|w;if(p<n)a[p++]=(v>>16)&255;if(p<n)a[p++]=(v>>8)&255;if(p<n)a[p++]=v&255;}return a};
const bytePin=a=>{const h=H.utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return{bytes:a.length,sha256:H.sha256bytes(a),git_blob_sha1:H.sha1bytes(b)}};
const ascii=a=>{let s="";for(let i=0;i<a.length;i+=8192){const v=a.subarray(i,i+8192);if(v.some(x=>x>127))throw Error("ASCII wire");s+=String.fromCharCode(...v)}return s};
const files=[];let cursor=1;for(const d of meta.documents){ok("document bound "+d.path,Number.isInteger(d.bytes)&&d.bytes>=0&&d.bytes<=(d.path==="PUBLIC_EXPORT.zlib"?3*1024**2:128*1024)&&d.parts===Math.ceil(d.bytes/32768));const a=new Uint8Array(d.bytes);let off=0;for(let i=0;i<d.parts;i++){const r=rows[cursor++];ok("ordered part "+d.path+" "+i,r?.kind==="PART"&&r.scope===meta.scope&&r.bundle_id===meta.bundle_id&&r.path===d.path&&r.index===i&&r.offset===off);const chunk=base64(r.base64),p=bytePin(chunk);ok("part full identity "+d.path+" "+i,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1&&off+chunk.length<=a.length&&chunk.length<=32768);a.set(chunk,off);off+=chunk.length;}
const p=bytePin(a);ok("whole document "+d.path,off===a.length&&p.bytes===d.bytes&&p.sha256===d.sha256&&p.git_blob_sha1===d.git_blob_sha1);files.push({path:d.path,pin:p,raw:a})}
ok("no unconsumed data records",cursor===rows.length-1);
const invFile=files[1],inventoryText=ascii(invFile.raw),inventory=JSON.parse(inventoryText);
ok("inventory binds bundle",invFile.pin.sha256===meta.bundle_id);
ok("exact original immutable spec",H.canon(inventory.spec)===H.canon(load("root_successdata06_spec")["272repair02-public-log"]));
ok("current data not admission",inventory.native_calls===0&&inventory.provider_calls===0&&inventory.git_writes===0&&inventory.component_admission===false&&inventory.current_data_time_is_separate===true);
ok("codec and complete compressed identity",inventory.codec==="zlib-deflate"&&H.canon(inventory.compressed_public_export)===H.canon(files[0].pin));
ok("original wire extent bound",Number.isInteger(inventory.original_public_export.bytes)&&inventory.original_public_export.bytes<=16*1024**2&&inventory.original_public_export.bytes>0);
const wire=inflate(files[0].raw,inventory.original_public_export.bytes),pin=bytePin(wire);
ok("entire original public wire exact",H.canon(pin)===H.canon(inventory.original_public_export));
const text=ascii(wire),original=eval("("+load("root_public_export_parser_code")+")")(text,H);
ok("complete native manifest matches recovered inventory",H.canon(original.manifest)===H.canon(inventory.original_public_manifest)&&original.manifest_sha256===inventory.original_public_bundle_id);
return{status:"PASS_COMPLETE_ORIGINAL_PUBLIC_EXPORT_RECOVERY",checks,inventory,inventoryText,original,publicWire:text,compressedBase64Parts:rows.filter(x=>x.kind==="PART"&&x.path==="PUBLIC_EXPORT.zlib").map(x=>({base64:x.base64,bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1})),compressedPin:files[0].pin,originalPublicPin:pin};
}