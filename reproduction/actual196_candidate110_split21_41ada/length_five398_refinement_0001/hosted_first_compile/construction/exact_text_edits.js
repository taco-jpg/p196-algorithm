function exactEdits(source, edits, H) {
 let raw=source; const operations=[];
 for(const e of edits){ const n=raw.split(e.from).length-1;if(n!==(e.count??1))throw Error(e.label+": expected "+(e.count??1)+", found "+n);
 const before=H.pinText(raw),parts=raw.split(e.from),offsets=[];let next=parts[0];for(let i=1;i<parts.length;i++){offsets.push(next.length);next+=e.to+parts[i];}
 let inverse=next;for(let i=offsets.length-1;i>=0;i--)inverse=inverse.slice(0,offsets[i])+e.from+inverse.slice(offsets[i]+e.to.length);if(inverse!==raw)throw Error("inverse "+e.label);
 raw=next;operations.push({...e,count:n,result_offsets:offsets,before,after:H.pinText(raw),inverse_exact:true});}
 return {raw,pin:H.pinText(raw),before:H.pinText(source),operations,operation_count:operations.length,substitutions:operations.reduce((n,o)=>n+o.count,0)};
}
return exactEdits;