"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=__dirname,index=JSON.parse(fs.readFileSync(path.join(root,"PARTS_INDEX.json"),"utf8"));
function pinBytes(b){return {git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex")};}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function pinFile(p){const size=fs.statSync(p).size,s1=crypto.createHash("sha1").update(Buffer.from("blob "+size+"\0")),s256=crypto.createHash("sha256"),fd=fs.openSync(p,"r"),buf=Buffer.alloc(65536);try{let n;while((n=fs.readSync(fd,buf,0,buf.length,null))>0){s1.update(buf.subarray(0,n));s256.update(buf.subarray(0,n));}}finally{fs.closeSync(fd);}return {git_blob:s1.digest("hex"),bytes:size,sha256:s256.digest("hex")};}
const original=path.join(root,"RESULT_DATA.json"),checks=[];
const fragments=index.parts.map(p=>{const local=path.join(root,"range_"+String(p.part).padStart(3,"0")+".txt"),b=fs.readFileSync(local);let fragment=b,writerLF=false;if(!same(pinBytes(fragment),p.pin)){if(b.length!==p.pin.bytes+1||b[b.length-1]!==10)throw Error("unexpected local part "+p.part);fragment=b.subarray(0,b.length-1);writerLF=true;}if(!same(pinBytes(fragment),p.pin))throw Error("part identity "+p.part);if(fragment.toString("utf8").split("\n").length!==p.returned_line_segments)throw Error("line count "+p.part);checks.push({part:p.part,fragment:p.pin,local_writer_added_terminal_lf:writerLF,exact:true});return {local,bytes:p.pin.bytes};});
let reused=false;
if(fs.existsSync(original)){if(!same(pinFile(original),index.source))throw Error("existing assembly mismatch");reused=true;}
else{const fd=fs.openSync(original,"wx");try{for(const p of fragments){const part=fs.readFileSync(p.local).subarray(0,p.bytes);fs.writeSync(fd,part);fs.writeSync(fd,Buffer.from("\n"));}fs.fsyncSync(fd);}finally{fs.closeSync(fd);}}
const actual=pinFile(original);if(!same(actual,index.source))throw Error("full assembly identity mismatch "+JSON.stringify(actual));
const data=JSON.parse(fs.readFileSync(original,"utf8")),sectionDir=path.join(root,"sections");fs.mkdirSync(sectionDir,{recursive:true});
const sections=[];
function save(name,field,kind,value,range){const text=JSON.stringify(value)+"\n",buf=Buffer.from(text),file=path.join(sectionDir,name);if(fs.existsSync(file)&&!fs.readFileSync(file).equals(buf))throw Error("existing section mismatch "+name);fs.writeFileSync(file,buf);sections.push({path:"sections/"+name,field,kind,...(range||{}),pin:pinBytes(buf)});}
const arrays=["records","dropped_future_choices","incoming_pairs","future_decisions","levels","forced_levels"];
const metadata=Object.fromEntries(Object.entries(data).filter(([k])=>!arrays.includes(k)));
save("metadata.json",null,"remaining_top_level_fields",metadata);
for(const field of arrays){
 const a=data[field];if(!Array.isArray(a))throw Error("expected section array "+field);
 let start=0,part=0;
 while(start<a.length){let end=start,bytes=3;while(end<a.length){const n=Buffer.byteLength(JSON.stringify(a[end]))+(end>start?1:0);if(end>start&&bytes+n>650000)break;bytes+=n;end++;}save(field+"_"+String(part).padStart(3,"0")+".json",field,"contiguous_array_slice",a.slice(start,end),{start,end,total:a.length});start=end;part++;}
 if(a.length===0)save(field+"_000.json",field,"contiguous_array_slice",[],{start:0,end:0,total:0});
}
const recovered={...metadata};
for(const field of arrays){const list=sections.filter(r=>r.field===field);let pos=0;recovered[field]=[];for(const r of list){if(r.start!==pos)throw Error("section continuity "+field);const a=JSON.parse(fs.readFileSync(path.join(root,r.path),"utf8"));recovered[field].push(...a);pos=r.end;}if(!same(recovered[field],data[field]))throw Error("section values mismatch "+field);}
if(Object.keys(recovered).length!==Object.keys(data).length||Object.keys(data).some(k=>!same(recovered[k],data[k])))throw Error("field projection mismatch");
const receipt={schema:"p196-two-column-host-streaming-recovery-v1",status:"PASS_FULL_ORIGINAL_BYTES_AND_ALL_SECTION_VALUES",source_commit:index.source_commit,source_path:index.source_path,expected:index.source,assembled:actual,part_index:pinFile(path.join(root,"PARTS_INDEX.json")),parts:checks,join:"one LF after each exact fragment",original_reused:reused,sections,section_value_equality:true,source_fields:Object.keys(data),counts:data.counts,qualification:"This program only hashes, concatenates, parses and serializes saved data. It never loads or calls a transition/query/model program. Exact original identity is checked before JSON section extraction.",execution:{query:0,model:0,transition:0,native:0,original_acquisition:0}};
const t=JSON.stringify(receipt,null,2)+"\n";fs.writeFileSync(path.join(root,"RECOVERY_RECEIPT.json"),t);
console.log(JSON.stringify({receipt:pinBytes(Buffer.from(t)),assembled:actual,sections:sections.map(r=>({path:r.path,pin:r.pin,field:r.field,start:r.start,end:r.end})),counts:data.counts}));
