function parseOriginalReceiptFrames(rawLog, sha256) {
 const clean=rawLog.split("\n").map(line=>line.replace(/^\uFEFF?(?:\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z) /,"")).join("\n");
 const lines=clean.split("\n"),pins=new Map(),frames={};
 for(const line of lines){const m=/^RECEIPT_SHA256 ([a-f0-9]{64}) (.+)$/.exec(line);if(m){if(pins.has(m[2])&&pins.get(m[2])!==m[1])throw Error("Conflicting receipt digest "+m[2]);pins.set(m[2],m[1]);}}
 for(let i=0;i<lines.length;i++){const begin=/^BEGIN_FULL_RECEIPT (.+)$/.exec(lines[i]);if(!begin)continue;const path=begin[1];if(frames[path])throw Error("Duplicate receipt frame "+path);let j=i+1;for(;j<lines.length&&lines[j]!=="END_FULL_RECEIPT "+path;j++);if(j===lines.length)throw Error("Incomplete receipt frame "+path);const body=lines.slice(i+1,j).join("\n"),want=pins.get(path);if(!want)throw Error("Receipt digest missing "+path);const candidates=[body,body+"\n"];const exact=candidates.filter(s=>sha256(s)===want);if(exact.length!==1)throw Error("No exact original receipt bytes "+path);const raw=exact[0];frames[path]={path,raw,data:JSON.parse(raw),sha256:sha256(raw),expected_sha256:want,exact:true};i=j;}
 if(Object.keys(frames).length!==pins.size)throw Error("Unframed declared receipt");
 return {clean,receipts:frames};
}
