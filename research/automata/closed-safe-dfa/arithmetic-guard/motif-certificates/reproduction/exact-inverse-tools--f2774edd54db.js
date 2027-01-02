function exactTextDerivative(before,changes,schema,H){
 let after=before;const edits=[];
 for(const c of changes){let cursor=0,count=0;for(;;){const at=after.indexOf(c.before,cursor);if(at<0)break;count++;if(c.once&&count>1)throw Error("Nonunique "+c.label);edits.push({label:c.label+(c.once?"":" #"+count),at_utf16:at,before:c.before,after:c.after});after=after.slice(0,at)+c.after+after.slice(at+c.before.length);cursor=at+c.after.length;}if(count===0)throw Error("Missing "+c.label);}
 let f=before;for(const e of edits){if(f.slice(e.at_utf16,e.at_utf16+e.before.length)!==e.before)throw Error("Forward span");f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
 let r=after;for(const e of [...edits].reverse()){if(r.slice(e.at_utf16,e.at_utf16+e.after.length)!==e.after)throw Error("Reverse span");r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}
 if(f!==after||r!==before)throw Error("Complete text inverse");
 return{source:after,inverse:{schema,before:H.textPin(before),after:H.textPin(after),before_utf8:before,after_utf8:after,ordered_edits:edits,forward_exact:true,inverse_exact:true}};
}
function exactJSONDerivative(before,after,schema,H){
 const b=JSON.parse(before),a=JSON.parse(after);if(JSON.stringify(Object.keys(b))!==JSON.stringify(Object.keys(a)))throw Error("Top-level key order differs");
 const spans=s=>{const ms=[...s.matchAll(/^  "((?:[^"\\]|\\.)+)":/gm)];return Object.fromEntries(ms.map((m,i)=>[JSON.parse('"'+m[1]+'"'),s.slice(m.index,i+1<ms.length?ms[i+1].index:s.lastIndexOf("\n}")+1)]));};
 const bs=spans(before),as=spans(after),changes=Object.keys(b).filter(k=>bs[k]!==as[k]).map(k=>({label:"Complete top-level field "+k,before:bs[k],after:as[k],once:true}));
 const d=exactTextDerivative(before,changes,schema,H);if(d.source!==after)throw Error("Exact JSON reconstruction");return d.inverse;
}
