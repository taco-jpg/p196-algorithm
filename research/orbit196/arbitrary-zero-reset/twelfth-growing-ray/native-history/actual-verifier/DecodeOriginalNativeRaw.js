/* Exact ORIGINAL18_NATIVE_RAW byte recovery only; no provider or native actions. */
function decodeOriginal18NativeRaw(log, U, options = {}) {
  const need = (p, s) => { if (!p) throw new Error("Original18NativeRaw: " + s); };
  const caps = {logBytes:33554432,fileBytes:8388608,totalBytes:25165824,
    files:512,transfers:1024,chunks:8192,chunkBytes:65536,lineChars:1048576,summaries:128};
  need(typeof log === "string", "log text required");
  const logBytes = U.utf8Encode(log, caps.logBytes), logRecord = U.rawIdentity(logBytes);
  need(options.expectedLog, "independently saved whole-log identity required");
  U.assertIdentity(logRecord, options.expectedLog, "whole saved console");
  const record = x => {
    need(x && typeof x === "object" && !Array.isArray(x), "byte record required");
    const g=x.git_blob === undefined ? x.computed_git_blob : x.git_blob;
    need(Number.isSafeInteger(x.bytes) && x.bytes>=0 && x.bytes<=caps.fileBytes,
      "file byte bound");
    need(typeof x.sha256==="string" && /^[0-9a-f]{64}$/.test(x.sha256) &&
      typeof g==="string" && /^[0-9a-f]{40}$/.test(g), "hash shape");
    if(x.git_blob!==undefined && x.computed_git_blob!==undefined)
      need(x.git_blob===x.computed_git_blob,"conflicting Git fields");
    return {bytes:x.bytes,computed_git_blob:g,sha256:x.sha256};
  };
  const eq=(a,b)=>a.bytes===b.bytes && a.sha256===b.sha256 &&
    a.computed_git_blob===b.computed_git_blob;
  const path = x => {
    need(typeof x==="string" && x.length>0 && x.length<=1024 && !/[\\\x00-\x1f]/.test(x) &&
      !x.startsWith("/") && !x.split("/").some(p=>!p||p==="."||p===".."), "unsafe member");
    return x;
  };
  const parse = raw => U.parseLosslessJSON(raw).value;
  const transfers=new Map(), members=new Map(), missing=new Set(), summaries=[], errors=[];
  let decodedBytes=0, chunkCount=0, beginCount=0, completeCount=0;
  const header = row => {
    need(row.schema==="p196-original18-native-raw-export-file-v1" &&
      row.raw_bytes_not_reserialized===true,"file schema/raw flag");
    need(typeof row.transfer==="string" && /^[0-9]{4,10}$/.test(row.transfer),"transfer identifier");
    const member=path(row.member), r=record(row.record);
    need(Number.isSafeInteger(row.chunk_bytes) && row.chunk_bytes>0 &&
      row.chunk_bytes<=caps.chunkBytes,"chunk width bound");
    if(options.expectedChunkBytes!==undefined)
      need(row.chunk_bytes===options.expectedChunkBytes,"selected producer chunk width");
    need(Number.isSafeInteger(row.chunks) &&
      row.chunks===Math.ceil(r.bytes/row.chunk_bytes),"complete chunk count");
    return {transfer:row.transfer,member,record:r,width:row.chunk_bytes,count:row.chunks};
  };
  const sameHeader=(a,b)=>a.transfer===b.transfer && a.member===b.member &&
    eq(a.record,b.record) && a.width===b.width && a.count===b.count;
  const lines=log.split("\n");
  for(let n=0;n<lines.length;n++){
    let line=lines[n].replace(/\r$/,"").replace(/^[ \t]*(?:\uFEFF[ \t]*)?/,"");
    line=line.replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]+/,"");
    const match=/^(ORIGINAL18_[A-Z0-9_]+) ([\s\S]*)$/.exec(line);
    if(!match)continue;
    const [_,tag,raw]=match; let row=null, state=null;
    try {
      need(raw.length<=caps.lineChars,"export line bound");
      row=parse(raw);
      if(tag==="ORIGINAL18_NATIVE_RAW_BEGIN"){
        const h=header(row);need(!transfers.has(h.transfer),"duplicate transfer begin");
        need(transfers.size<caps.transfers,"transfer bound");
        if(members.has(h.member))need(eq(members.get(h.member),h.record),"member identity changed");
        else {need(members.size<caps.files,"member bound");members.set(h.member,h.record);}
        transfers.set(h.transfer,{header:h,parts:[],next:0,offset:0,complete:false,bad:false,begin_line:n+1});
        beginCount++;
      } else if(tag==="ORIGINAL18_NATIVE_RAW_CHUNK"){
        need(row.schema==="p196-original18-native-raw-export-chunk-v1","chunk schema");
        state=transfers.get(row.transfer);need(state && !state.complete && !state.bad,"chunk has no live begin");
        const h=state.header;
        need(path(row.member)===h.member && eq(record(row.file_record),h.record),"chunk file binding");
        need(Number.isSafeInteger(row.number) && row.number===state.next && row.number<h.count &&
          Number.isSafeInteger(row.offset) && row.offset===state.offset,"chunk sequence/gap/duplicate");
        need(typeof row.base64==="string","base64 text");
        const b=U.decodeCanonicalBase64(row.base64), cr=record(row.chunk_record);
        need(b.length===Math.min(h.width,h.record.bytes-state.offset) && b.length>0,"chunk exact size");
        U.assertIdentity(U.rawIdentity(b),cr,"raw chunk");
        decodedBytes+=b.length;chunkCount++;
        need(decodedBytes<=caps.totalBytes && chunkCount<=caps.chunks,"aggregate export bound");
        state.parts.push(b);state.next++;state.offset+=b.length;
      } else if(tag==="ORIGINAL18_NATIVE_RAW_COMPLETE"){
        const h=header(row);state=transfers.get(h.transfer);
        need(state && !state.complete && !state.bad && sameHeader(h,state.header),"complete header mismatch");
        need(state.next===h.count && state.offset===h.record.bytes,"incomplete transfer");
        const b=new Uint8Array(h.record.bytes);let offset=0;
        for(const part of state.parts){b.set(part,offset);offset+=part.length;}
        U.assertIdentity(U.rawIdentity(b),h.record,"whole original member");
        state.raw=b;state.complete=true;state.complete_line=n+1;completeCount++;missing.delete(h.member);
      } else if(tag==="ORIGINAL18_NATIVE_RAW_MISSING"){
        need(row.schema==="p196-original18-native-raw-missing-v1" &&
          row.record===null && row.raw_bytes_invented===false,"missing record");
        missing.add(path(row.member));
      } else {
        need(tag==="ORIGINAL18_NATIVE_RAW_SUMMARY" || !tag.startsWith("ORIGINAL18_NATIVE_RAW_"),
          "unknown native-raw protocol marker");
        need(summaries.length<caps.summaries,"summary bound");
        summaries.push({marker:tag,line:n+1,record:U.rawIdentity(U.utf8Encode(raw)),
          raw_utf8:raw,value:row});
      }
    } catch(error) {
      if(!state && row && typeof row.transfer==="string")state=transfers.get(row.transfer);
      if(state)state.bad=true;
      errors.push({line:n+1,marker:tag,member:row&&typeof row.member==="string"?row.member:null,
        message:String(error.message||error)});
    }
  }
  const complete=new Map(), incomplete=[];
  for(const state of transfers.values()){
    const h=state.header;
    if(!state.complete || state.bad){
      incomplete.push({member:h.member,transfer:h.transfer,record:h.record,
        received_chunks:state.next,expected_chunks:h.count,complete_marker:state.complete,rejected:state.bad});
      continue;
    }
    if(complete.has(h.member))need(eq(complete.get(h.member).record,h.record),"conflicting completed member");
    else complete.set(h.member,{member:h.member,record:h.record,transfer:h.transfer,
      begin_line:state.begin_line,complete_line:state.complete_line,
      base64:U.encodeCanonicalBase64(state.raw)});
  }
  const nativeSummaries=summaries.filter(x=>x.marker==="ORIGINAL18_NATIVE_RAW_SUMMARY");
  const summaryChecks=[];
  for(const item of nativeSummaries){
    const v=item.value;let good=true;const absent=[];
    try {
      need(v.schema==="p196-original18-native-raw-export-summary-v1","summary schema");
      need(v.files && typeof v.files==="object" && !Array.isArray(v.files),"summary files");
      const names=Object.keys(v.files);
      need(Number.isSafeInteger(v.file_count) && v.file_count===names.length && names.length<=caps.files,
        "summary file count");
      for(const name of names){
        path(name);const r=record(v.files[name]), got=complete.get(name);
        if(!got)absent.push(name);else need(eq(got.record,r),"summary/file identity mismatch");
      }
      need(Array.isArray(v.missing_expected_files) &&
        v.missing_expected_files.every(x=>typeof x==="string"),"summary missing list");
      v.missing_expected_files.forEach(path);
      need(v.all_expected_attempt_files_present===(v.missing_expected_files.length===0),
        "summary missing flag");
      need(v.native_acceptance_claimed_by_exporter===false,"exporter acceptance claim");
    } catch(error){good=false;errors.push({line:item.line,marker:item.marker,message:String(error.message||error)});}
    summaryChecks.push({line:item.line,valid:good,unrecovered_completed_members:absent});
  }
  const files=[...complete.values()].sort((a,b)=>a.member.localeCompare(b.member));
  if(options.expectedFiles!==undefined)need(files.length===options.expectedFiles,"selected complete file count");
  const unresolved=[...missing].filter(x=>!complete.has(x)).sort();
  return {
    schema:"p196-original18-native-raw-decoder-result-v1",
    status:errors.length||incomplete.length||unresolved.length||
      summaryChecks.some(x=>!x.valid||x.unrecovered_completed_members.length)?
      "PARTIAL_OR_REJECTED_EXPORT":"COMPLETE_HASH_JOINED_EXPORTED_MEMBERS",
    original_log:logRecord,files,file_count:files.length,
    raw_bytes:files.reduce((n,f)=>n+f.record.bytes,0),
    begin_records:beginCount,chunk_records:chunkCount,complete_records:completeCount,
    empty_members:files.filter(f=>f.record.bytes===0).map(f=>f.member),
    incomplete_transfers:incomplete,missing_members:unresolved,errors,
    summary_checks:summaryChecks,
    summaries:summaries.map(({value,...x})=>x),
    continuation_acceptance_exported:complete.has("continuation-acceptance.json"),
    authentication:"Exact saved console and complete per-chunk/per-file byte joins; no artifact binding or native acceptance is inferred.",
    native_acceptance:false,provider_requests:0,archive_requests:0,native_actions:0
  };
}
