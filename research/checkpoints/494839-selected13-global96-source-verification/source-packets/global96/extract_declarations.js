function declarations(src){
 const re=/^(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|inductive|structure)\s+([A-Za-z0-9_'.]+)/gm;
 const ms=[...src.matchAll(re)];
 return ms.map((m,i)=>{
 let raw=src.slice(m.index,ms[i+1]?.index??src.length);
 const stops=[raw.indexOf("\n#print "),raw.indexOf("\nend "),raw.indexOf("\n/--"),raw.indexOf("\n/-!")].filter(x=>x>=0);
 if(stops.length)raw=raw.slice(0,Math.min(...stops));raw=raw.trimEnd();
 const proofAt=(m[1]==="theorem"||m[1]==="lemma")?raw.search(/:=\s*by\b/):-1; const k=proofAt>=0?proofAt:raw.indexOf(":=");
 return {name:m[2],kind:m[1],full:raw,type:k<0?raw:raw.slice(0,k).trimEnd(),body:k<0?null:raw.slice(k+2).trim(),full_pin:H.pin(raw),type_pin:H.pin(k<0?raw:raw.slice(0,k).trimEnd()),body_pin:k<0?null:H.pin(raw.slice(k+2).trim())};
 });
}
