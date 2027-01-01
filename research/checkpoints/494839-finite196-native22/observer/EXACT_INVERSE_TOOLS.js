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
 const spans=s=>{const ms=[...s.matchAll(/^  "((?:[^"\\]|\\.)+)":/gm)];return Object.fromEntries(ms.map((m,i)=>[JSON.parse('"'+m[1]+'"'),{at:m.index,text:s.slice(m.index,i+1<ms.length?ms[i+1].index:s.lastIndexOf("\n}")+1)}]));};
 const bs=spans(before),as=spans(after),edits=[];let f=before,shift=0;
 for(const key of Object.keys(b)){const x=bs[key],y=as[key];if(!x||!y)throw Error("Missing exact top-level field "+key);if(x.text===y.text)continue;
  const at=x.at+shift;if(f.slice(at,at+x.text.length)!==x.text)throw Error("Forward field position "+key);
  edits.push({label:"Complete top-level field "+key,at_utf16:at,before:x.text,after:y.text});f=f.slice(0,at)+y.text+f.slice(at+x.text.length);shift+=y.text.length-x.text.length;
 }
 if(f!==after)throw Error("Exact complete JSON forward");
 let r=after;for(const e of [...edits].reverse()){if(r.slice(e.at_utf16,e.at_utf16+e.after.length)!==e.after)throw Error("Reverse field position");r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}
 if(r!==before)throw Error("Exact complete JSON reverse");
 return{schema,before:H.textPin(before),after:H.textPin(after),before_utf8:before,after_utf8:after,ordered_edits:edits,forward_exact:true,inverse_exact:true};
}