function makeBoundedSixWidthUpperZipReader(U,D){
 const MAX_ARCHIVE=64*1024*1024,MAX_MEMBER=64*1024*1024,MAX_TOTAL=256*1024*1024,MAX_MEMBERS=256,PART=2*1024*1024,HEADER=30+65535+65535;
 const SELECTED_OBJECTS={"actual-target-files/P196/Actual196NongrowthAdjacency/SixteenNineSmallFivePredecessorProfile.olean":{"bytes":4081912,"sha256":"4d6b5868704686a91f2a512eac029cfe1610e4bb6fc0a6bac543c97ccf147b99"},"actual-target-files/P196/Actual196NongrowthAdjacency/TenNineOneIncomingProfile.olean":{"bytes":1079712,"sha256":"254d1d3f4769598bf5d4503dddb6e0fb692e9359a66fc3e2b3dee1eede9acdf4"},"actual-target-files/P196/Actual196NongrowthAdjacency/FiveNineSmallIncomingProfile.olean":{"bytes":1362232,"sha256":"675e8b1c0e75d0f4ba30105ff8fa8e810dd238f762ef5b4a3f313db61915a0c6"},"actual-target-files/P196/Actual196NongrowthAdjacency/SevenSixElevenAffineIncomingProfile.olean":{"bytes":1467696,"sha256":"07190bf6519402e0e6d1057db5004d21b5d84d590b205b064dae08a3b3a2fcfe"},"actual-target-files/P196/Actual196NongrowthAdjacency/FiveNineUpperSmallIncomingProfile.olean":{"bytes":1561824,"sha256":"f641a94625c339ed243626d586ee60007dde50f6737b335b20f5afea28436529"},"actual-target-files/P196/Actual196NongrowthAdjacency/FourteenFourThreeSelectedPredecessor.olean":{"bytes":1879032,"sha256":"b3521fbcf2ef11121c3bae2222b474cd37889ff85fa6f27bf6dae22db7e6da96"}};
 const EXCEPTION_PATH="actual-target-files/P196/Actual196NongrowthAdjacency/SixteenNineSmallFivePredecessorProfile.olean",EXCEPTION={"bytes":4081912,"carrier_path":"members/actual-target-files/P196/Actual196NongrowthAdjacency/SixteenNineSmallFivePredecessorProfile.olean","compressed_bytes":1344332,"compression":8,"crc32":"0d75e5eb","git_blob":"47332c8dd7f7949d8a8c9019c00dbfc9c8a07075","sha256":"4d6b5868704686a91f2a512eac029cfe1610e4bb6fc0a6bac543c97ccf147b99"};
 const selectedLimit=(path,entry)=>path===EXCEPTION_PATH&&entry&&Object.keys(EXCEPTION).every(k=>entry[k]===EXCEPTION[k])?EXCEPTION.bytes:PART;
 const need=(p,c)=>{if(!p)throw Error(c);};
 const safe=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>x===""||x===".."||x===".")&&!/^[A-Za-z]:/.test(p);
 function begin(expected,map,selected){
  need(expected.bytes>0&&expected.bytes<=MAX_ARCHIVE,"ARCHIVE_BOUND");
  need(expected.bytes===10791069&&expected.sha256==="549551210c77f1e4ed280ddbc426806f1b892b6cc63d159cf9d6683b322d1910","FIXED_SIX_WIDTH_UPPER_ARCHIVE");
  need(map.member_count===Object.keys(map.members).length&&map.member_count<=MAX_MEMBERS,"MEMBER_COUNT");
  need(map.uncompressed_bytes<=MAX_TOTAL,"EXPANDED_BOUND");
  need(Object.keys(SELECTED_OBJECTS).length===6&&Object.entries(SELECTED_OBJECTS).every(([path,pin])=>selected.includes(path)&&pin.bytes<=selectedLimit(path,map.members[path])&&map.members[path]?.bytes===pin.bytes&&map.members[path]?.sha256===pin.sha256),"FIXED_SIX_WIDTH_UPPER_OBJECTS");
  need(selected.length===new Set(selected).size&&selected.every(p=>safe(p)&&map.members[p]&&map.members[p].bytes<=selectedLimit(p,map.members[p])&&Number.isSafeInteger(map.members[p].compressed_bytes)&&map.members[p].compressed_bytes>=0&&map.members[p].compressed_bytes<=PART),"SELECTED_BOUND");
  return {schema:"p196-bounded-original-zip-range-state-v1",expected,member_count:map.member_count,offset:0,tail:[],headers:{},cursor:{phase:"header",offset:0},verified_data_descriptors:[],selected:Object.fromEntries(selected.map(p=>[p,{expected:map.members[p],parts:[],received:0}])),central:null,finished:false};
 }
 function append(state,bytes,map){
  need(!state.finished&&bytes instanceof Uint8Array&&bytes.length>0&&bytes.length<=PART,"PART_BOUND_OR_STATE");
  const base=state.offset,tail=Uint8Array.from(state.tail),joined=new Uint8Array(tail.length+bytes.length);joined.set(tail);joined.set(bytes,tail.length);
  const start=base-tail.length,v=new DataView(joined.buffer),u16=p=>v.getUint16(p,true),u32=p=>v.getUint32(p,true);
  while(state.cursor.phase!=="central"){
   const cursor=state.cursor;
   if(cursor.offset>=base+bytes.length)break;
   need(cursor.offset>=start,"OUTER_HEADER_RANGE_GAP");
   const i=cursor.offset-start;
   if(cursor.phase==="descriptor"){
    if(i+16>joined.length)break;
    const e=map.members[cursor.path],signature=u32(i)===0x08074b50,at=i+(signature?4:0);
    need(u32(at).toString(16).padStart(8,"0")===e.crc32&&u32(at+4)===e.compressed_bytes&&u32(at+8)===e.bytes,"DATA_DESCRIPTOR_BINDING");
    state.verified_data_descriptors.push({path:cursor.path,offset:cursor.offset,bytes:signature?16:12});
    state.cursor={phase:"header",offset:cursor.offset+(signature?16:12)};
    continue;
   }
   need(cursor.phase==="header","OUTER_CURSOR_PHASE");
   if(i+4>joined.length)break;
   if(u32(i)===0x02014b50){state.cursor={phase:"central",offset:cursor.offset};break;}
   if(i+30>joined.length)break;
   need(u32(i)===0x04034b50,"OUTER_LOCAL_HEADER_SIGNATURE");
   const flags=u16(i+6),method=u16(i+8),nl=u16(i+26),el=u16(i+28),end=i+30+nl+el;
   need(nl>0,"EMPTY_LOCAL_NAME");
   if(end>joined.length)break;
   const name=U.utf8decode(joined.subarray(i+30,i+30+nl)),expected=map.members[name];
   need(expected&&safe(name)&&!(flags&1)&&[0,8].includes(method)&&method===expected.compression,"LOCAL_HEADER_ENCODING");
   need(!state.headers[name],"DUPLICATE_OUTER_MEMBER");
   const entry={path:name,local_offset:cursor.offset,data_offset:start+end,flags,method,local_crc32:u32(i+14).toString(16).padStart(8,"0"),local_compressed_bytes:u32(i+18),local_bytes:u32(i+22)};
   if(!(flags&8))need(entry.local_crc32===expected.crc32&&entry.local_compressed_bytes===expected.compressed_bytes&&entry.local_bytes===expected.bytes,"LOCAL_HEADER_COMPLETE_VALUES");
   state.headers[name]=entry;need(Object.keys(state.headers).length<=MAX_MEMBERS,"HEADER_COUNT_BOUND");
   state.cursor={phase:flags&8?"descriptor":"header",offset:entry.data_offset+expected.compressed_bytes,path:name};
  }
  for(const [path,s]of Object.entries(state.selected)){
   const h=state.headers[path];if(!h)continue;
   const next=h.data_offset+s.received,end=h.data_offset+s.expected.compressed_bytes;
   if(next>=end||next>=base+bytes.length)continue;
   need(next>=start,"SELECTED_COMPRESSED_GAP");
   const stop=Math.min(end,base+bytes.length);
   need(stop>=next,"SELECTED_EXTENT");
   const part=joined.slice(next-start,stop-start);
   s.parts.push(Array.from(part));s.received+=part.length;
   need(s.received<=s.expected.compressed_bytes,"SELECTED_OVERREAD");
  }
  state.offset+=bytes.length;need(state.offset<=state.expected.bytes,"ARCHIVE_OVERREAD");
  if(state.offset===state.expected.bytes){
   const d=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength),r16=p=>d.getUint16(p,true),r32=p=>d.getUint32(p,true);
   let end=-1;for(let i=bytes.length-22;i>=Math.max(0,bytes.length-65557);i--)if(r32(i)===0x06054b50&&i+22+r16(i+20)===bytes.length){end=i;break;}
   need(end>=0&&!r16(end+4)&&!r16(end+6)&&r16(end+8)===r16(end+10),"END_RECORD");
   const count=r16(end+10),size=r32(end+12),central=r32(end+16),absoluteEnd=base+end;
   need(count===state.member_count&&count<65535&&size!==0xffffffff&&central!==0xffffffff&&central+size===absoluteEnd,"CENTRAL_EXTENT");
   need(central>=base,"CENTRAL_DIRECTORY_NOT_IN_FINAL_BOUNDED_PART");
   need(state.cursor.phase==="central"&&state.cursor.offset===central,"OUTER_CENTRAL_JOIN");
   const entries=[],seen=new Set();let at=central-base,total=0;
   for(let i=0;i<count;i++){
    need(at+46<=end&&r32(at)===0x02014b50,"CENTRAL_HEADER");
    const flags=r16(at+8),method=r16(at+10),crc32=r32(at+16).toString(16).padStart(8,"0"),compressed_bytes=r32(at+20),length=r32(at+24),nl=r16(at+28),el=r16(at+30),cl=r16(at+32),disk=r16(at+34),attrs=r32(at+38),local_offset=r32(at+42);
    need(at+46+nl+el+cl<=end,"CENTRAL_NAME_EXTENT");
    const path=U.utf8decode(bytes.subarray(at+46,at+46+nl)),type=(attrs>>>16)&0o170000;
    need(safe(path)&&!seen.has(path)&&!(flags&1)&&!disk&&[0,8].includes(method)&&[0,0o100000].includes(type),"CENTRAL_SAFE_MEMBER");
    const expected=map.members[path],h=state.headers[path];
    need(expected&&h,"CENTRAL_MEMBER_OR_LOCAL_HEADER_MISSING");
    need(length<=MAX_MEMBER&&length===expected.bytes&&compressed_bytes===expected.compressed_bytes&&crc32===expected.crc32&&method===expected.compression,"CENTRAL_MEMBER_BINDING");
    need(local_offset===h.local_offset&&flags===h.flags&&method===h.method&&h.data_offset+compressed_bytes<=central,"CENTRAL_LOCAL_JOIN");
    entries.push({path,bytes:length,compressed_bytes,crc32,method,flags,local_offset,data_offset:h.data_offset});
    total+=length;need(total<=MAX_TOTAL,"TOTAL_EXPANDED_BOUND");seen.add(path);at+=46+nl+el+cl;
   }
   need(at===end&&total===map.uncompressed_bytes&&seen.size===Object.keys(map.members).length,"COMPLETE_DIRECTORY");
   const ordered=entries.slice().sort((a,b)=>a.local_offset-b.local_offset);
   need(ordered[0].local_offset===0,"FIRST_LOCAL_HEADER");
   for(let i=1;i<ordered.length;i++)need(ordered[i].local_offset>=ordered[i-1].data_offset+ordered[i-1].compressed_bytes,"OVERLAPPING_ZIP_MEMBERS");
   state.central={format:"ORIGINAL_GITHUB_ZIP",bytes:state.expected.bytes,count,uncompressed_bytes:total,central_offset:central,central_bytes:size,end_offset:absoluteEnd,entries};
  }
  state.tail=Array.from(bytes.subarray(Math.max(0,bytes.length-HEADER)));
  return {offset:state.offset,local_headers:Object.keys(state.headers).length,selected_compressed_bytes:Object.values(state.selected).reduce((n,s)=>n+s.received,0),central_complete:state.central!==null};
 }
 function finish(state){
  need(!state.finished&&state.offset===state.expected.bytes&&state.central,"INCOMPLETE_ZIP_STREAM");
  for(const [path,s]of Object.entries(state.selected))need(s.received===s.expected.compressed_bytes,"INCOMPLETE_SELECTED_MEMBER "+path);
  state.finished=true;state.tail=[];return state.central;
 }
 function inflateSelected(state,path,Pako){
  need(state.finished&&state.selected[path],"SELECTED_STATE");
  const s=state.selected[path],e=s.expected,compressed=new Uint8Array(s.received);let at=0;
  for(const p of s.parts){compressed.set(p,at);at+=p.length;}
  need(at===e.compressed_bytes&&e.bytes<=selectedLimit(path,e),"SELECTED_INPUT_BOUND");
  const sha=D.create("sha256"),git=D.gitCreate(e.bytes);let crc=0xffffffff,count=0,parts=[];
  const onData=part=>{count+=part.length;need(count<=e.bytes,"SELECTED_INFLATE_BOUND");D.update(sha,part);D.update(git,part);crc=D.crcUpdate(crc,part);parts.push(part.slice());};
  if(e.compression===0)onData(compressed);
  else{const inflator=new Pako.Inflate({raw:true,chunkSize:65536});inflator.onData=onData;inflator.push(compressed,true);need(!inflator.err&&inflator.ended,"SELECTED_DEFLATE");}
  need(count===e.bytes,"SELECTED_UNCOMPRESSED_SIZE");
  const actual={bytes:count,sha256:D.finish(sha),git_blob:D.finish(git),crc32:D.crcFinish(crc).toString(16).padStart(8,"0")};
  need(actual.sha256===e.sha256&&actual.git_blob===e.git_blob&&actual.crc32===e.crc32,"SELECTED_MEMBER_DIGEST");
  const bytes=new Uint8Array(count);at=0;for(const p of parts){bytes.set(p,at);at+=p.length;}
  return {path,...actual,bytes_data:bytes};
 }
 return {begin,append,finish,inflateSelected};
}
