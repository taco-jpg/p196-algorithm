return function bindingCodecModel(H){
"use strict";
const need=(x,c)=>{if(!x)throw Error(c);},cmp=(a,b)=>{let i=0,j=0;while(i<a.length&&j<b.length){const x=a.codePointAt(i),y=b.codePointAt(j);if(x!==y)return x-y;i+=x>65535?2:1;j+=y>65535?2:1;}return(a.length-i)-(b.length-j);};
function encoded(v,newline=true){function emit(x){if(x===null)return"null";if(typeof x==="string")return JSON.stringify(x).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));if(typeof x==="boolean")return x?"true":"false";if(typeof x==="number"){need(Number.isFinite(x),"NONFINITE");return JSON.stringify(x);}if(Array.isArray(x))return"["+x.map(emit).join(",")+"]";need(x&&typeof x==="object","JSON_TYPE");return"{"+Object.keys(x).sort(cmp).map(k=>emit(k)+":"+emit(x[k])).join(",")+"}";}return emit(v)+(newline?"\n":"");}
const eq=(a,b)=>encoded(a)===encoded(b),pinEq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const keys=(v,names)=>v&&typeof v==="object"&&!Array.isArray(v)&&eq(Object.keys(v).sort(),names.slice().sort());
const maps=["tracked_inventory","native_inputs","mathematical_inputs","source_modules_sha256"],meta=["tracked_fingerprint_sha256","mathematical_fingerprint_sha256","native_fingerprint_sha256","registry_sha256","toolchain","counts"];
function safe(s,d=false){return typeof s==="string"&&((d&&s==="")||(s.length>0&&!s.startsWith("/")&&!/[\0\r\n\\]/.test(s)&&s.split("/").every(p=>p!==""&&p!=="."&&p!=="..")));}
function validTuple(v){return keys(v,["mode","blob","bytes","sha256"])&&["100644","100755","120000"].includes(v.mode)&&Number.isSafeInteger(v.bytes)&&v.bytes>=0&&v.bytes<=128*1024*1024&&typeof v.blob==="string"&&/^[0-9a-f]{40}$/.test(v.blob)&&typeof v.sha256==="string"&&/^[0-9a-f]{64}$/.test(v.sha256);}
function expand(w){
 need(keys(w,["schema","binding_metadata","source_metadata","directories","tracked_rows","native_indices","mathematical_indices","module_indices","expanded_identity"])&&w.schema==="p196.full.lossless-complete-binding.v1","WIRE_DOMAIN");
 need(keys(w.source_metadata,meta)&&w.binding_metadata&&typeof w.binding_metadata==="object"&&!Array.isArray(w.binding_metadata)&&!Object.hasOwn(w.binding_metadata,"source"),"METADATA_DOMAIN");
 const dirs=w.directories,rows=w.tracked_rows;
 need(Array.isArray(dirs)&&dirs.length>0&&dirs.length<=131072&&dirs.every(d=>safe(d,true))&&eq(dirs,[...new Set(dirs)].sort(cmp)),"DIRECTORY_DOMAIN");
 need(Array.isArray(rows)&&rows.length>0&&rows.length<=131072,"TRACKED_ROW_DOMAIN");
 const tracked=Object.create(null),names=[],used=new Set();
 for(const r of rows){
 need(Array.isArray(r)&&r.length===6&&Number.isInteger(r[0])&&r[0]>=0&&r[0]<dirs.length&&typeof r[1]==="string"&&r[1].length>0&&!r[1].includes("/"),"TRACKED_ROW");
 const path=dirs[r[0]]?dirs[r[0]]+"/"+r[1]:r[1],v={mode:r[2],blob:r[3],bytes:r[4],sha256:r[5]};
 need(safe(path)&&!Object.hasOwn(tracked,path)&&validTuple(v),"TRACKED_TUPLE");tracked[path]=v;names.push(path);used.add(r[0]);}
 need(eq(names,names.slice().sort(cmp))&&used.size===dirs.length,"PATH_ORDER_AND_DIRECTORY_USE");
 function idx(field,max,ordered=true){const v=w[field];need(Array.isArray(v)&&v.length>0&&v.length<=max&&v.every(i=>Number.isInteger(i)&&i>=0&&i<names.length)&&new Set(v).size===v.length&&(!ordered||eq(v,v.slice().sort((a,b)=>a-b))),"INDICES_"+field);return v;}
 const ni=idx("native_indices",16384),mi=idx("mathematical_indices",16384),ui=idx("module_indices",8192,false),ns=new Set(ni),ms=new Set(mi);
 need(mi.every(i=>ns.has(i))&&ui.every(i=>ms.has(i)),"SELECTED_SUBSETS");
 const native=Object.create(null),math=Object.create(null),modules=Object.create(null);
 for(const i of ni)native[names[i]]={...tracked[names[i]]};for(const i of mi)math[names[i]]=tracked[names[i]].blob;
 for(const i of ui){const p=names[i];need(p.startsWith("lean/P196/")&&p.endsWith(".lean"),"MODULE_PATH");const m=p.slice(5,-5).replaceAll("/",".");need(!Object.hasOwn(modules,m),"DUPLICATE_MODULE");modules[m]=tracked[p].sha256;}
 need(eq(Object.keys(modules),Object.keys(modules).sort(cmp)),"MODULE_ORDER");
 return {...w.binding_metadata,source:{...w.source_metadata,tracked_inventory:tracked,native_inputs:native,mathematical_inputs:math,source_modules_sha256:modules}};
}
function compact(b){
 need(b&&typeof b==="object"&&keys(b.source,[...meta,...maps]),"SOURCE_DOMAIN");
 const s=b.source,t=s.tracked_inventory,n=s.native_inputs,m=s.mathematical_inputs,u=s.source_modules_sha256;
 need(maps.every(k=>s[k]&&typeof s[k]==="object"&&!Array.isArray(s[k])),"COMPLETE_MAPS");
 const names=Object.keys(t).sort(cmp);
 need(names.length>0&&names.length<=131072&&Object.keys(n).length>0&&Object.keys(n).length<=16384&&Object.keys(m).length>0&&Object.keys(m).length<=16384&&Object.keys(u).length>0&&Object.keys(u).length<=8192,"MAP_BOUNDS");
 need(names.every(p=>safe(p)&&validTuple(t[p])),"TRACKED_MAP");
 const dirs=[...new Set(names.map(p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):""))].sort(cmp),di=new Map(dirs.map((p,i)=>[p,i])),ix=new Map(names.map((p,i)=>[p,i]));
 const rows=names.map(p=>{const slash=p.lastIndexOf("/"),d=slash<0?"":p.slice(0,slash),leaf=p.slice(slash+1),v=t[p];return[di.get(d),leaf,v.mode,v.blob,v.bytes,v.sha256];});
 need(Object.entries(n).every(([p,v])=>Object.hasOwn(t,p)&&eq(v,t[p])),"NATIVE_EXACT_SUBSET");
 need(Object.entries(m).every(([p,v])=>Object.hasOwn(n,p)&&v===n[p].blob),"MATH_EXACT_SUBSET");
 const ui=Object.keys(u).sort(cmp).map(module=>{const p="lean/"+module.replaceAll(".","/")+".lean";need(module.startsWith("P196.")&&Object.hasOwn(m,p)&&u[module]===t[p].sha256,"MODULE_EXACT_SOURCE");return ix.get(p);});
 const expanded=encoded(b);need(H.utf8(expanded).length<=64*1024*1024,"EXPANDED_BOUND");
 return {schema:"p196.full.lossless-complete-binding.v1",binding_metadata:Object.fromEntries(Object.entries(b).filter(([k])=>k!=="source")),source_metadata:Object.fromEntries(Object.entries(s).filter(([k])=>!maps.includes(k))),directories:dirs,tracked_rows:rows,native_indices:Object.keys(n).sort(cmp).map(p=>ix.get(p)),mathematical_indices:Object.keys(m).sort(cmp).map(p=>ix.get(p)),module_indices:ui,expanded_identity:H.pin(expanded)};
}
function decode(raw){need(typeof raw==="string"&&H.utf8(raw).length>0&&H.utf8(raw).length<=16*1024*1024,"WIRE_BOUND");const w=JSON.parse(raw);need(encoded(w)===raw,"CANONICAL_JSON_WIRE");const b=expand(w),expanded=encoded(b);need(H.utf8(expanded).length<=64*1024*1024&&pinEq(H.pin(expanded),w.expanded_identity),"EXPANDED_IDENTITY");need(encoded(compact(b))===raw,"COMPLETE_CODEC_INVERSE");return b;}
function encode(b){const raw=encoded(compact(b));need(H.utf8(raw).length<=16*1024*1024,"WIRE_BOUND");need(eq(expand(JSON.parse(raw)),b),"EXPANSION_INVERSE");return raw;}
return {encoded,eq,pinEq,expand,compact,decode,encode,fingerprint:v=>H.sha256(H.utf8(encoded(v,false)))};
};