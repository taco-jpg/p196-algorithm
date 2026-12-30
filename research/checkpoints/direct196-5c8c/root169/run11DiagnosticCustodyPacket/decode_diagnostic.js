/* Exact original-artifact relay decoder; no network, filesystem, native or ref actions.
 * Producer: c023fa300f37f65f45fce18524389130e6742769. Narrow run11 identity/count/order successor; original decoder b74c0dce retained.
 * Pure byte/JSON/base64/single-gzip utilities retained from decoder a6882e63.
 * Pako 2.1.0 inflate: 587fbdd52115bb7d7215e0aeab5398280a4b1fdd,
 * nodeca/pako, MIT AND Zlib; notices retained in the tooling packet.
 * Checksum helper: 7d7b238906d71611d127b26f82e32e94647fed9b.
 * Job identity is supplied by the authenticated caller; it is not embedded in frames.
 */
function makeOriginalArtifactRelayDecoder(H, pako) {
  "use strict";
  const need = (x, m) => { if (!x) throw new Error( "TERMINAL_ORIGINAL_RELAY: " + m); };
  need(H && ["utf8", "sha256", "sha1", "pin"].every(k => typeof H[k] === "function"),
       "checksum helper interface");
  need(pako && typeof pako.Inflate === "function", "pako Inflate interface");
  const MiB = 1024 * 1024, CHUNK = 32768;
  const B64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const table = new Int16Array(128); table.fill(-1);
  for (let i = 0; i < 64; i++) table[B64.charCodeAt(i)] = i;
  const plain = x => x !== null && typeof x === "object" && !Array.isArray(x);
  const exactKeys = (x, keys, label) => {
    need(plain(x), label + " object");
    const got = Object.keys(x).sort(), wanted = keys.slice().sort();
    need(got.length === wanted.length && got.every((k, i) => k === wanted[i]),
         label + " fields");
  };
  const nat = (x, cap, label) => {
    need(Number.isSafeInteger(x) && x >= 0 && x <= cap, label + " bounded natural");
    return x;
  };
  const ascii = s => {
    need(typeof s === "string", "ASCII string");
    const b = new Uint8Array(s.length);
    for (let i = 0; i < s.length; i++) {
      const c = s.charCodeAt(i); need(c < 128, "non-ASCII byte"); b[i] = c;
    }
    return b;
  };
  function asciiText(bytes) {
    const chunks = [];
    for (let i = 0; i < bytes.length; i += 16384) {
      const part = bytes.subarray(i, Math.min(i + 16384, bytes.length));
      for (let j = 0; j < part.length; j++) need(part[j] < 128, "non-ASCII producer JSON");
      chunks.push(String.fromCharCode.apply(null, part));
    }
    return chunks.join("");
  }
  function identity(bytes) {
    need(bytes instanceof Uint8Array, "identity byte array");
    const prefix = ascii("blob " + bytes.length + "\0");
    const git = new Uint8Array(prefix.length + bytes.length);
    git.set(prefix); git.set(bytes, prefix.length);
    return {bytes: bytes.length, sha256: H.sha256(bytes), git_blob: H.sha1(git)};
  }
  function pinShape(p, cap, label) {
    exactKeys(p, ["bytes", "sha256", "git_blob"], label);
    nat(p.bytes, cap, label + " bytes");
    need(typeof p.sha256 === "string" && /^[0-9a-f]{64}$/.test(p.sha256),
         label + " SHA256");
    need(typeof p.git_blob === "string" && /^[0-9a-f]{40}$/.test(p.git_blob),
         label + " Git blob");
  }
  function equalPin(a, b, label) {
    need(a.bytes === b.bytes && a.sha256 === b.sha256 && a.git_blob === b.git_blob,
         label + " identity mismatch");
  }
  function fromBase64(s, expectedBytes) {
    need(typeof s === "string" && s.length % 4 === 0, "base64 length");
    const pad = s.endsWith("==") ? 2 : s.endsWith("=") ? 1 : 0;
    const size = s.length / 4 * 3 - pad;
    need(size === expectedBytes && s.length === 4 * Math.ceil(size / 3),
         "base64 declared byte count");
    const out = new Uint8Array(size); let j = 0;
    for (let i = 0; i < s.length; i += 4) {
      const values = [];
      for (let k = 0; k < 4; k++) {
        const c = s.charCodeAt(i + k);
        if (c === 61) {
          need(i + k >= s.length - pad && k >= 2, "base64 padding position");
          values.push(0);
        } else {
          need(c < 128 && table[c] >= 0 && i + k < s.length - pad,
               "base64 alphabet");
          values.push(table[c]);
        }
      }
      const [a, b, c, d] = values;
      if (i + 4 === s.length) {
        need(pad !== 2 || (b & 15) === 0, "base64 two-padding bits");
        need(pad !== 1 || (c & 3) === 0, "base64 one-padding bits");
      }
      if (j < size) out[j++] = (a << 2) | (b >> 4);
      if (j < size) out[j++] = ((b & 15) << 4) | (c >> 2);
      if (j < size) out[j++] = ((c & 3) << 6) | d;
    }
    need(j === size, "base64 decoded length");
    return out;
  }
  /* JSON.parse alone silently accepts duplicate keys. This scanner rejects them,
     including escaped aliases, before constructing null-prototype objects. */
  function uniqueJSON(text, label) {
    need(typeof text === "string", label + " JSON text");
    let i = 0, nodes = 0;
    const ws = () => { while (i < text.length && /[\x20\t\r\n]/.test(text[i])) i++; };
    function string() {
      need(text[i] === '"', label + " JSON string");
      const start = i++;
      while (i < text.length) {
        const c = text.charCodeAt(i++);
        if (c === 34) return JSON.parse(text.slice(start, i));
        need(c >= 32, label + " JSON control byte");
        if (c === 92) {
          need(i < text.length, label + " JSON escape");
          const e = text[i++];
          if (e === "u") {
            need(/^[0-9a-fA-F]{4}$/.test(text.slice(i, i + 4)), label + " Unicode escape");
            i += 4;
          } else need('"\\/bfnrt'.includes(e), label + " JSON escape kind");
        }
      }
      throw new Error(label + ": unterminated JSON string");
    }
    function value(depth) {
      need(depth <= 32 && ++nodes <= 200000, label + " JSON structural bound");
      ws(); const c = text[i];
      if (c === '"') return string();
      if (c === "{") {
        i++; ws(); const out = Object.create(null);
        if (text[i] === "}") { i++; return out; }
        for (;;) {
          ws(); const key = string();
          need(!Object.hasOwn(out, key), label + " repeated JSON key");
          ws(); need(text[i++] === ":", label + " JSON colon");
          out[key] = value(depth + 1); ws();
          const end = text[i++]; if (end === "}") return out;
          need(end === ",", label + " JSON object separator");
        }
      }
      if (c === "[") {
        i++; ws(); const out = [];
        if (text[i] === "]") { i++; return out; }
        for (;;) {
          out.push(value(depth + 1)); ws();
          const end = text[i++]; if (end === "]") return out;
          need(end === ",", label + " JSON array separator");
        }
      }
      for (const [word, val] of [["true", true], ["false", false], ["null", null]]) {
        if (text.slice(i, i + word.length) === word) { i += word.length; return val; }
      }
      const m = /^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/.exec(text.slice(i));
      need(!!m, label + " JSON value");
      i += m[0].length; const n = Number(m[0]);
      need(Number.isFinite(n), label + " finite JSON number"); return n;
    }
    const out = value(0); ws(); need(i === text.length, label + " trailing JSON");
    return out;
  }
  function safePath(path) {
    need(typeof path === "string" && path.length > 0 && path.length <= 4096 &&
         !/[\x00-\x1f\x7f]/.test(path) && !path.includes("\\") && !path.startsWith("/"),
         "safe relative path");
    need(path.split("/").every(p => p !== "" && p !== "." && p !== ".."),
         "canonical relative path");
    for (let i = 0; i < path.length; i++) {
      const c = path.charCodeAt(i);
      if (c >= 0xd800 && c <= 0xdbff) {
        const d = path.charCodeAt(++i);
        need(d >= 0xdc00 && d <= 0xdfff, "unpaired path surrogate");
      } else need(c < 0xdc00 || c > 0xdfff, "unpaired path surrogate");
    }
    return path;
  }
  const crcTable = new Uint32Array(256);
  for (let i = 0; i < 256; i++) {
    let c = i; for (let j = 0; j < 8; j++) c = (c >>> 1) ^ (c & 1 ? 0xedb88320 : 0);
    crcTable[i] = c >>> 0;
  }
  function crc32(bytes) {
    let c = 0xffffffff;
    for (let i = 0; i < bytes.length; i++) c = (c >>> 8) ^ crcTable[(c ^ bytes[i]) & 255];
    return (c ^ 0xffffffff) >>> 0;
  }
  const u32le = (b, p) => (b[p] | (b[p+1] << 8) | (b[p+2] << 16) | (b[p+3] << 24)) >>> 0;
  function producerGunzip(gzip, rawBytes) {
    need(gzip.length >= 20 && gzip[0] === 31 && gzip[1] === 139 &&
         gzip[2] === 8 && gzip[3] === 0, "single producer gzip header");
    need(u32le(gzip, 4) === 0 && gzip[8] === 0, "mtime0/level6 gzip header");
    const trailer = gzip.length - 8;
    need(u32le(gzip, trailer + 4) === rawBytes, "gzip ISIZE");
    const compressed = gzip.subarray(10, trailer), raw = new Uint8Array(rawBytes);
    let offset = 0, endStatus = null;
    const inflater = new pako.Inflate({raw: true, chunkSize: 32768});
    inflater.onData = chunk => {
      need(chunk instanceof Uint8Array && offset + chunk.length <= rawBytes,
           "gzip output exceeds declared raw length");
      raw.set(chunk, offset); offset += chunk.length;
    };
    inflater.onEnd = status => {
      endStatus = status; inflater.err = status; inflater.msg = inflater.strm.msg;
    };
    need(inflater.push(compressed, true) && inflater.ended && endStatus === 0 &&
         inflater.err === 0, "complete raw DEFLATE stream");
    need(inflater.strm.total_in === compressed.length && inflater.strm.avail_in === 0 &&
         inflater.strm.total_out === rawBytes && offset === rawBytes,
         "DEFLATE exact input/output; no concatenated member or trailing bytes");
    need(crc32(raw) === u32le(gzip, trailer), "gzip CRC32");
    return raw;
  }
  const POLICY_PIN={bytes:15963,sha256:"293ba58637290ea87ebc75a2e0e2845364224d11106b84b0ce7ddf5167fcde6c",git_blob:"38aaa4c6b6956c6c9106152d9d419e7915cff682"};
  const HARD={raw_chunk_bytes:2*MiB,shard_json_bytes:4*MiB,shard_count:64,all_shard_bytes:192*MiB,per_job_log_bytes:8*MiB,selected_bytes:100*MiB,zip_member_bytes:64*MiB};
  const PREFIX="TERMINAL_ORIGINAL_RELAY_";
  const digest=x=>typeof x==="string"&&/^[0-9a-f]{64}$/.test(x);
  const gitid=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
  const numericId=(x,label)=>need(typeof x==="string"&&/^[1-9][0-9]{0,19}$/.test(x),label+" decimal ID");
  const pickPin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  function same(a,b){
    if(a===b)return true;
    if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));
    if(!plain(a)||!plain(b))return false;
    const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();
    return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&same(a[k],b[k]));
  }
  function policyAndExpectation(policyText,E,synthetic){
    need(typeof policyText==="string"&&policyText.length<=MiB,"bounded independently supplied policy");
    pinShape(E.policy,MiB,"external policy");
    equalPin(H.pin(policyText),E.policy,"external policy");
    if(!synthetic)equalPin(E.policy,POLICY_PIN,"fixed original39 policy");
    else need(E.synthetic_only===true,"explicit synthetic fixture scope");
    const P=uniqueJSON(policyText,"policy");
    need(P.schema==="p196.terminal.original-generated-relay.policy.v1"&&P.repository==="taco-jpg/p196-algorithm","policy schema/repository");
    need(plain(P.original)&&plain(P.limits)&&Array.isArray(P.selected_members),"policy shape");
    for(const [k,v] of Object.entries(HARD))need(P.limits[k]===v,"fixed policy bound "+k);
    need(P.member_count===39&&P.selected_members.length===39&&P.generated_count===6,"fixed39 member scope");
    if(!synthetic)need(P.generated_bytes===58696569&&P.original.run_id===52826040458&&P.original.artifact_id===18271648914&&P.original.artifact_bytes===59531396&&P.original.artifact_sha256==="7097a6cd3118dc3270ce9b446b9ff90ce75e686fe75d70c79bf3a840f298e06e"&&P.original.result_pin.git_blob==="b97c9d1ec82a8463c7728d2d8a2a4f75bff24e8d","fixed original failed-run custody");
    numericId(E.relay_run_id,"relay run");need(E.relay_run_attempt==="1"&&gitid(E.relay_commit),"actual relay attempt/head");
    pinShape(E.bundle_manifest,MiB,"external bundle manifest");
    pinShape(E.activation_manifest,MiB,"external activation manifest");
    need(Array.isArray(E.jobs)&&E.jobs.length>0&&E.jobs.length<=HARD.shard_count,"bounded independently supplied export jobs");
    const jobs=new Map(),indices=new Set();
    for(const j of E.jobs){
      numericId(j.job_id,"job");nat(j.shard_index,HARD.shard_count-1,"expected shard");
      need(!jobs.has(j.job_id)&&!indices.has(j.shard_index),"unique expected job/shard");
      if(j.log_pin!==undefined)pinShape(j.log_pin,HARD.per_job_log_bytes,"external log");
      jobs.set(j.job_id,j);indices.add(j.shard_index);
    }
    const members=new Map(),folded=new Set();let bytes=0,generated=0,generatedBytes=0,logs=0;
    for(const r of P.selected_members){
      safePath(r.path);need(!members.has(r.path)&&!folded.has(r.path.toLowerCase()),"unique selected path");
      pinShape(pickPin(r),HARD.zip_member_bytes,"selected member");
      bytes+=r.bytes;need(bytes<=HARD.selected_bytes,"selected raw total");
      if(r.role==="actual_generated_file"){
        safePath(r.target_path);need(r.mode==="100644"&&r.path==="generated/"+r.target_path,"generated path/mode");
        generated++;generatedBytes+=r.bytes;
      }else if(r.role==="original_command_log"){
        need(r.path.startsWith("logs/")&&r.path.endsWith(".log"),"command log scope");logs++;
      }else need(r.role==="original_controller_result"&&r.path==="RESULT.json","result member scope");
      members.set(r.path,r);folded.add(r.path.toLowerCase());
    }
    need(generated===6&&generatedBytes===P.generated_bytes&&logs===32&&members.has("RESULT.json"),"complete39 roles");
    equalPin(pickPin(members.get("RESULT.json")),P.original.result_pin,"original result pin");
    return {P,jobs,members,totalBytes:bytes,synthetic};
  }
  function manifestCheck(text,E,C){
    need(typeof text==="string"&&ascii(text).length===E.bundle_manifest.bytes,"manifest exact byte length");
    equalPin(H.pin(text),E.bundle_manifest,"whole bundle manifest");
    const M=uniqueJSON(text,"bundle manifest");
    exactKeys(M,["schema","status","original","policy","relay_run_id","relay_run_attempt","relay_commit","activation","members","shards","totals","zip_inventory","native_actions","provider_actions","ref_mutations","original_regeneration","unselected_members_exported"],"bundle manifest");
    need(M.schema==="p196.terminal.original-generated-relay.bundle.v1"&&M.status==="EXACT_ORIGINAL_BYTES_DERIVED_NO_NATIVE","bundle schema/status");
    need(same(M.original,C.P.original)&&same(M.policy,E.policy)&&M.relay_run_id===E.relay_run_id&&M.relay_run_attempt===E.relay_run_attempt&&M.relay_commit===E.relay_commit&&same(M.activation,E.activation_manifest),"complete original/current bundle provenance");
    need(M.native_actions===0&&M.provider_actions===0&&M.ref_mutations===0&&M.original_regeneration===false&&M.unselected_members_exported===false,"custody-only bundle");
    need(Array.isArray(M.members)&&M.members.length===39&&Array.isArray(M.shards)&&M.shards.length>0&&M.shards.length<=HARD.shard_count,"bounded complete bundle");
    const seen=new Set();let chunks=0;
    for(const r of M.members){
      exactKeys(r,["path","role","chunks","target_path","mode","bytes","sha256","git_blob"],"bundle member");
      need(C.members.has(r.path)&&!seen.has(r.path),"unique allowed bundle member");seen.add(r.path);
      const p=C.members.get(r.path);equalPin(pickPin(r),pickPin(p),"bundle member "+r.path);
      need(r.role===p.role&&r.target_path===(p.target_path??null)&&r.mode===(p.mode??null),"bundle role/path/mode");
      need(r.chunks===Math.max(1,Math.ceil(r.bytes/HARD.raw_chunk_bytes)),"exact member chunk geometry");chunks+=r.chunks;
    }
    need(M.members.every((r,i)=>i===0||Number(M.members[i-1].path.startsWith("generated/"))<Number(r.path.startsWith("generated/"))||(M.members[i-1].path.startsWith("generated/")===r.path.startsWith("generated/")&&M.members[i-1].path<r.path)),"producer diagnostic-first sorted member order");
    let shardBytes=0,shardChunks=0;
    for(let i=0;i<M.shards.length;i++){
      const r=M.shards[i];exactKeys(r,["index","path","chunks","bytes","sha256","git_blob"],"shard inventory");
      need(r.index===i&&r.path==="shards/"+String(i).padStart(3,"0")+".json","contiguous shard identity");
      pinShape(pickPin(r),HARD.shard_json_bytes,"shard pin");nat(r.chunks,chunks,"shard chunks");need(r.chunks>0,"nonempty shard");
      shardBytes+=r.bytes;shardChunks+=r.chunks;
    }
    need(shardBytes<=HARD.all_shard_bytes&&shardChunks===chunks,"complete shard totals");
    exactKeys(M.totals,["selected_raw_bytes","shard_bytes","chunks"],"bundle totals");
    need(M.totals.selected_raw_bytes===C.totalBytes&&M.totals.shard_bytes===shardBytes&&M.totals.chunks===chunks,"exact total agreement");
    need(E.jobs.length===M.shards.length&&E.jobs.every(j=>j.shard_index<M.shards.length),"external complete job/shard map");
    pinShape(M.zip_inventory,MiB,"recorded ZIP inventory");
    return M;
  }
  function parseJob(log,E,C){
    need(plain(log)&&typeof log.text==="string","job log envelope");
    numericId(log.job_id,"observed job");const expected=C.jobs.get(log.job_id);
    need(!!expected&&log.shard_index===expected.shard_index,"external job/shard identity");
    need(log.text.length<=HARD.per_job_log_bytes,"bounded log characters");
    const logPin=H.pin(log.text);need(logPin.bytes<=HARD.per_job_log_bytes,"bounded log UTF8 bytes");
    const lines=log.text.split(/\r?\n/),frames=[],chunks=[],begins=[],ends=[],manifests=[],results=[];
    let truncated=false;
    for(let i=0;i<lines.length;i++){
      const original=lines[i];let line=original;
      const stamp=/^(?:\uFEFF)?\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.[0-9]{1,9})?Z /.exec(line);
      if(stamp)line=line.slice(stamp[0].length);
      if(!line.startsWith(PREFIX))continue;
      need(line.length<=Math.ceil(4*MiB/3)+2048,"bounded frame line");
      const pos=line.indexOf(" ");need(pos>0,"frame delimiter");
      const kind=line.slice(0,pos),payload=line.slice(pos+1);
      frames.push({line:i+1,text:original});
      const terminal=i===lines.length-1&&!log.text.endsWith("\n");
      const jsonFrame=[PREFIX+"BEGIN",PREFIX+"CHUNK",PREFIX+"RESULT"].includes(kind);
      if(terminal&&jsonFrame){
        try{JSON.parse(payload);}catch{truncated=true;break;}
      }
      if(terminal&&kind===PREFIX+"MANIFEST"&&payload.length<4*Math.ceil(E.bundle_manifest.bytes/3)){
        truncated=true;break;
      }
      if(terminal&&kind===PREFIX+"END"&&/^[0-9a-f]{0,63}$/.test(payload)){
        truncated=true;break;
      }
      {
        if(kind===PREFIX+"MANIFEST"){
          need(manifests.length===0&&log.shard_index===0,"unique manifest in shard0");
          const raw=fromBase64(payload,E.bundle_manifest.bytes);
          equalPin(identity(raw),E.bundle_manifest,"emitted manifest");
          manifests.push({line:i,text:asciiText(raw)});
        }else if(kind===PREFIX+"BEGIN"){
          need(begins.length===0,"unique BEGIN");
          const h=uniqueJSON(payload,"BEGIN");
          exactKeys(h,["schema","source_run","source_artifact","source_zip_sha256","policy","relay_run_id","relay_commit","bundle_manifest","shard","parts","wire_bytes","wire_sha256","native_actions"],"BEGIN");
          need(h.schema==="p196.terminal.original-relay-log.v1"&&h.source_run===C.P.original.run_id&&h.source_artifact===C.P.original.artifact_id&&h.source_zip_sha256===C.P.original.artifact_sha256,"BEGIN original provenance");
          need(same(h.policy,E.policy)&&h.relay_run_id===E.relay_run_id&&h.relay_commit===E.relay_commit&&same(h.bundle_manifest,E.bundle_manifest)&&h.native_actions===0,"BEGIN current provenance");
          exactKeys(h.shard,["index","path","chunks","bytes","sha256","git_blob"],"BEGIN shard");
          need(h.shard.index===log.shard_index&&h.shard.path==="shards/"+String(log.shard_index).padStart(3,"0")+".json","BEGIN shard index/path");
          pinShape(pickPin(h.shard),HARD.shard_json_bytes,"BEGIN shard pin");
          nat(h.shard.chunks,256,"BEGIN shard chunk count");need(h.shard.chunks>0,"nonempty selected shard");
          nat(h.parts,256,"wire parts");nat(h.wire_bytes,Math.ceil(HARD.shard_json_bytes/3)*4,"wire byte count");
          need(h.parts>0&&h.parts===Math.ceil(h.wire_bytes/CHUNK)&&h.wire_bytes===4*Math.ceil(h.shard.bytes/3)&&digest(h.wire_sha256),"wire geometry/hash");
          begins.push({line:i,value:h});
        }else if(kind===PREFIX+"CHUNK"){
          need(payload.length<=CHUNK+512,"bounded CHUNK JSON");
          const c=uniqueJSON(payload,"CHUNK");exactKeys(c,["index","sha256","data"],"CHUNK");
          nat(c.index,255,"wire chunk index");
          need(chunks.length===0||c.index>chunks[chunks.length-1].value.index,"ordered unique wire chunk indices");
          need(typeof c.data==="string"&&c.data.length>0&&c.data.length<=CHUNK&&digest(c.sha256)&&H.sha256(ascii(c.data))===c.sha256,"wire chunk SHA/length");
          chunks.push({line:i,value:c});
        }else if(kind===PREFIX+"END"){
          need(ends.length===0&&digest(payload),"unique END");
          ends.push({line:i,value:payload});
        }else if(kind===PREFIX+"RESULT"){
          need(results.length===0,"unique relay RESULT");
          const r=uniqueJSON(payload,"relay result");
          need(r.schema==="p196.terminal.original-generated-relay.result.v1"&&r.relay_run_id===E.relay_run_id&&r.relay_commit===E.relay_commit&&r.native_actions===0&&r.provider_actions===0&&r.ref_mutations===0,"relay result scope");
          need(r.status==="EXACT_SHARD_EXPORTED"||r.status==="FAILED_RELAY_PRESERVED","relay result status");
          if(r.status==="EXACT_SHARD_EXPORTED")need(r.index===log.shard_index&&same(r.bundle_manifest,E.bundle_manifest),"relay result shard binding");
          results.push({line:i,value:r});
        }else need(false,"unknown relay frame");
      }
    }
    need(begins.length<=1&&ends.length<=1&&manifests.length<=1&&results.length<=1,"unique framing");
    let incomplete=truncated||begins.length!==1||ends.length!==1;
    let wire=null,header=begins[0]?.value??null;
    if(header){
      need(manifests.every(x=>x.line<begins[0].line),"manifest precedes BEGIN");
      need(chunks.every(x=>x.line>begins[0].line),"CHUNK after BEGIN");
      if(ends.length)need(ends[0].line>begins[0].line&&chunks.every(x=>x.line<ends[0].line),"CHUNK before END");
      need(chunks.length<=header.parts,"no excess wire chunks");
      for(const c of chunks)need(c.value.data.length===Math.min(CHUNK,header.wire_bytes-c.value.index*CHUNK),"exact indexed wire chunk length");
      if(chunks.length!==header.parts||chunks.some((c,i)=>c.value.index!==i))incomplete=true;
      if(!incomplete){
        wire=chunks.map(c=>c.value.data).join("");
        need(wire.length===header.wire_bytes&&H.sha256(ascii(wire))===header.wire_sha256&&ends[0].value===header.wire_sha256,"whole wire and END hash");
        if(expected.log_pin)equalPin(logPin,expected.log_pin,"independent complete log");
      }
    }
    if(results.length&&ends.length&&results[0].value.status==="EXACT_SHARD_EXPORTED"){
      need(results[0].line>ends[0].line,"success RESULT follows END");
      if(header)need(same(results[0].value.shard,header.shard),"RESULT/header selected shard");
    }
    return {job_id:log.job_id,index:log.shard_index,log_pin:logPin,header,wire,manifest_text:manifests[0]?.text??null,incomplete,partial_frames:frames,producer_result:results[0]?.value??null};
  }
  function originalResultCheck(files,C){
    const raw=files.get("RESULT.json");need(raw instanceof Uint8Array,"complete original RESULT");
    const result=uniqueJSON(asciiText(raw),"original RESULT");
    need(result.status==="FAILED_MAINTENANCE"&&result.run_id===String(C.P.original.run_id)&&result.commit===C.P.original.head_sha&&result.native_actions===0&&result.failure==="Required maintenance command failed: checkpoints-write","original failed result scope");
    need(Array.isArray(result.commands)&&Array.isArray(result.generated_changes),"original result inventories");
    const expected=new Map([["RESULT.json",pickPin(C.members.get("RESULT.json"))]]);
    for(const c of result.commands){
      need(plain(c.log)&&c.log.path.startsWith("logs/")&&c.log.path.endsWith(".log")&&!expected.has(c.log.path),"original log inventory");
      expected.set(c.log.path,pickPin(c.log));
    }
    for(const r of result.generated_changes){
      need(!r.deleted&&r.mode==="100644","original generated disposition");
      const p="generated/"+safePath(r.path);need(!expected.has(p),"unique generated inventory");
      expected.set(p,pickPin(r));
    }
    need(expected.size===39&&[...expected].every(([p,pin])=>C.members.has(p)&&same(pin,pickPin(C.members.get(p)))),"whole original39 inventory/pins");
  }

  function decodeBound(logs,E,policyText,synthetic){
    need(plain(E),"independently supplied expectations");
    const C=policyAndExpectation(policyText,E,synthetic);
    need(Array.isArray(logs)&&logs.length<=HARD.shard_count,"bounded supplied job logs");
    const parsed=[],seenJobs=new Set(),seenShards=new Set();let inputBytes=0;
    for(const log of logs){
      need(!seenJobs.has(log.job_id)&&!seenShards.has(log.shard_index),"one full log per expected job/shard");
      seenJobs.add(log.job_id);seenShards.add(log.shard_index);
      const p=parseJob(log,E,C);parsed.push(p);inputBytes+=p.log_pin.bytes;
    }
    need(inputBytes<=HARD.shard_count*HARD.per_job_log_bytes,"aggregate job log bound");
    const manifests=parsed.filter(p=>p.manifest_text!==null);
    need(manifests.length<=1,"one global bundle manifest frame");
    const M=manifests.length?manifestCheck(manifests[0].manifest_text,E,C):null;
    if(M)for(const p of parsed)if(p.header)need(same(p.header.shard,M.shards[p.index]),"header equals independent complete shard inventory");
    const missing=E.jobs.filter(j=>!seenJobs.has(j.job_id)).map(j=>j.shard_index).sort((a,b)=>a-b);
    const partial=parsed.filter(p=>p.incomplete).map(p=>p.index).sort((a,b)=>a-b);
    if(M===null||missing.length||partial.length){
      return {
        status:"INCOMPLETE",synthetic_only:synthetic,files:null,
        expected_bundle_manifest:E.bundle_manifest,
        missing_manifest:M===null,missing_shards:missing,partial_shards:partial,
        retained_job_frames:parsed.map(p=>({
          job_id:p.job_id,shard_index:p.index,log_pin:p.log_pin,
          incomplete:p.incomplete,frames:p.partial_frames,
          producer_result:p.producer_result
        })),
        qualification:"No member bytes are returned until every pinned shard and whole member is verified."
      };
    }
    parsed.sort((a,b)=>a.index-b.index);
    need(parsed.length===M.shards.length&&parsed.every((p,i)=>p.index===i),"complete unique shard coverage");
    const expectedChunks=[];
    for(const m of M.members)for(let i=0;i<m.chunks;i++)expectedChunks.push({path:m.path,index:i});
    const files=new Map(),counts=new Map();
    for(const m of M.members){files.set(m.path,new Uint8Array(m.bytes));counts.set(m.path,0);}
    let cursor=0,rawTotal=0,shardTotal=0;
    const verifiedShards=[];
    for(const p of parsed){
      const sr=M.shards[p.index];
      const raw=fromBase64(p.wire,sr.bytes);
      equalPin(identity(raw),pickPin(sr),"complete decoded shard "+p.index);
      shardTotal+=raw.length;
      const s=uniqueJSON(asciiText(raw),"shard "+p.index);
      exactKeys(s,["schema","source_run","source_artifact","source_zip_sha256","policy","chunks"],"shard");
      need(s.schema==="p196.terminal.original-member-chunks.v1"&&s.source_run===C.P.original.run_id&&s.source_artifact===C.P.original.artifact_id&&s.source_zip_sha256===C.P.original.artifact_sha256&&same(s.policy,E.policy),"shard source/policy binding");
      need(Array.isArray(s.chunks)&&s.chunks.length===sr.chunks,"exact shard chunk count");

      for(const c of s.chunks){
        exactKeys(c,["path","index","count","offset","original_member","raw_chunk","gzip_chunk","data"],"member chunk");
        safePath(c.path);need(C.members.has(c.path),"only frozen39 member paths");
        const member=C.members.get(c.path),expected=expectedChunks[cursor];
        need(!!expected&&c.path===expected.path&&c.index===expected.index,"complete producer member/chunk order without duplicate/gap");
        const count=Math.max(1,Math.ceil(member.bytes/HARD.raw_chunk_bytes));
        nat(c.index,count-1,"member chunk index");
        need(c.count===count&&c.offset===c.index*HARD.raw_chunk_bytes,"exact member count/offset");
        pinShape(c.original_member,HARD.zip_member_bytes,"original member pin");
        equalPin(c.original_member,pickPin(member),"chunk whole member");
        pinShape(c.raw_chunk,HARD.raw_chunk_bytes,"raw chunk pin");
        need(c.raw_chunk.bytes===Math.min(HARD.raw_chunk_bytes,member.bytes-c.offset),"exact raw chunk length");
        pinShape(c.gzip_chunk,3*MiB,"gzip chunk pin");
        need(c.gzip_chunk.bytes>=20,"minimum producer gzip size");
        const compressed=fromBase64(c.data,c.gzip_chunk.bytes);
        equalPin(identity(compressed),c.gzip_chunk,"whole gzip chunk");
        const piece=producerGunzip(compressed,c.raw_chunk.bytes);
        equalPin(identity(piece),c.raw_chunk,"whole uncompressed chunk");
        files.get(c.path).set(piece,c.offset);
        counts.set(c.path,counts.get(c.path)+1);
        rawTotal+=piece.length;cursor++;
      }
      verifiedShards.push({index:p.index,pin:pickPin(sr),job_id:p.job_id,log_pin:p.log_pin,producer_result:p.producer_result});
    }
    need(cursor===expectedChunks.length&&rawTotal===M.totals.selected_raw_bytes&&shardTotal===M.totals.shard_bytes,"complete verified byte/chunk totals");
    for(const m of M.members){
      need(counts.get(m.path)===m.chunks,"every member has all chunks");
      equalPin(identity(files.get(m.path)),pickPin(m),"whole reconstructed original member "+m.path);
    }
    originalResultCheck(files,C);
    return {
      status:synthetic?"SYNTHETIC_TEST_ONLY":"EXACT_ORIGINAL_MEMBERS",
      synthetic_only:synthetic,
      original:C.P.original,relay_run_id:E.relay_run_id,relay_run_attempt:E.relay_run_attempt,
      relay_commit:E.relay_commit,policy:E.policy,bundle_manifest:E.bundle_manifest,
      activation_manifest:E.activation_manifest,
      verified_shards:verifiedShards,totals:M.totals,
      files:M.members.map(m=>({
        path:m.path,role:m.role,target_path:m.target_path,mode:m.mode,
        pin:pickPin(m),data:files.get(m.path)
      })),
      qualification:"Exact selected member bytes only. Job identity comes from the authenticated caller; no original ZIP revalidation, run success, native acceptance, regeneration, publication or ref action is inferred."
    };
  }

  function decodeFirstShardDiagnostic(log,E,policyText){
    const C=policyAndExpectation(policyText,E,false),p=parseJob(log,E,C);
    need(p.index===0&&!p.incomplete&&p.manifest_text!==null,"complete original first shard required");
    const M=manifestCheck(p.manifest_text,E,C),sr=M.shards[0];
    need(same(p.header.shard,sr),"first shard equals complete manifest");
    const raw=fromBase64(p.wire,sr.bytes);equalPin(identity(raw),pickPin(sr),"complete first shard");
    const s=uniqueJSON(asciiText(raw),"first shard");
    exactKeys(s,["schema","source_run","source_artifact","source_zip_sha256","policy","chunks"],"first shard");
    need(s.schema==="p196.terminal.original-member-chunks.v1"&&s.source_run===C.P.original.run_id&&s.source_artifact===C.P.original.artifact_id&&s.source_zip_sha256===C.P.original.artifact_sha256&&same(s.policy,E.policy),"first shard original binding");
    need(Array.isArray(s.chunks)&&s.chunks.length===sr.chunks,"first shard exact chunk count");
    const sequence=[];for(const m of M.members)for(let i=0;i<m.chunks;i++)sequence.push({path:m.path,index:i});
    const wanted=["RESULT.json","logs/checkpoints-write.log"],files=new Map(),counts=new Map();
    for(const path of wanted){need(C.members.has(path),"exact diagnostic selected");files.set(path,new Uint8Array(C.members.get(path).bytes));counts.set(path,0);}
    for(let i=0;i<s.chunks.length;i++){
      const c=s.chunks[i],entry=sequence[i];
      exactKeys(c,["path","index","count","offset","original_member","raw_chunk","gzip_chunk","data"],"first shard chunk");
      need(!!entry&&c.path===entry.path&&c.index===entry.index,"first shard complete producer sequence");
      safePath(c.path);need(C.members.has(c.path),"only frozen selected members");
      const m=C.members.get(c.path),n=Math.max(1,Math.ceil(m.bytes/HARD.raw_chunk_bytes));
      need(c.count===n&&c.offset===c.index*HARD.raw_chunk_bytes,"exact first-shard chunk geometry");
      pinShape(c.original_member,HARD.zip_member_bytes,"first-shard member pin");equalPin(c.original_member,pickPin(m),"first-shard member");
      pinShape(c.raw_chunk,HARD.raw_chunk_bytes,"first-shard raw chunk");
      need(c.raw_chunk.bytes===Math.min(HARD.raw_chunk_bytes,m.bytes-c.offset),"exact raw chunk size");
      pinShape(c.gzip_chunk,3*MiB,"first-shard gzip pin");
      if(!files.has(c.path))continue;
      const compressed=fromBase64(c.data,c.gzip_chunk.bytes);equalPin(identity(compressed),c.gzip_chunk,"whole diagnostic gzip");
      const piece=producerGunzip(compressed,c.raw_chunk.bytes);equalPin(identity(piece),c.raw_chunk,"whole diagnostic raw chunk");
      files.get(c.path).set(piece,c.offset);counts.set(c.path,counts.get(c.path)+1);
    }
    for(const path of wanted){const m=C.members.get(path);need(counts.get(path)===Math.max(1,Math.ceil(m.bytes/HARD.raw_chunk_bytes)),"every diagnostic chunk present");equalPin(identity(files.get(path)),pickPin(m),"whole original diagnostic member");}
    originalResultCheck(files,C);
    return {schema:"p196.run12.original-first-shard-diagnostic.v1",status:"EXACT_TWO_ORIGINAL_DIAGNOSTIC_MEMBERS",full39_custody:false,original:C.P.original,relay_run_id:E.relay_run_id,relay_commit:E.relay_commit,policy:E.policy,activation_manifest:E.activation_manifest,bundle_manifest:E.bundle_manifest,manifest_text:p.manifest_text,verified_shard:sr,job_id:p.job_id,log_pin:p.log_pin,files:wanted.map(path=>({path,pin:pickPin(C.members.get(path)),data:files.get(path)})),qualification:"Only the complete original RESULT and checkpoints-write log are reconstructed and whole-hash verified here. All39 original-member custody remains pending; no original maintenance success or native acceptance is inferred."};
  }

  return Object.freeze({
    decodeFirstShardDiagnostic,
    decode:(logs,expected,policyText)=>decodeBound(logs,expected,policyText,false),
    decodeSynthetic:(logs,expected,policyText)=>decodeBound(logs,expected,policyText,true)
  });
}
return makeOriginalArtifactRelayDecoder;
