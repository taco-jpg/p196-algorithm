function fields(text){
 if(!text.startsWith("{\n")||!text.endsWith("}\n"))throw Error("JSON layout");
 const matches=[...text.matchAll(/^  "([^"\\]+)":/gm)],out={};
 for(let i=0;i<matches.length;i++){const start=matches[i].index,end=i+1<matches.length?matches[i+1].index:text.length-2;let s=text.slice(start,end);if(s.endsWith(",\n"))s=s.slice(0,-2)+"\n";out[matches[i][1]]=s;}
 return {order:matches.map(x=>x[1]),fields:out};
}
function assemble(parts,order){return "{\n"+order.map((k,i)=>{const s=parts[k];if(typeof s!=="string"||!s.endsWith("\n"))throw Error("field "+k);return s.slice(0,-1)+(i+1<order.length?",":"")+"\n";}).join("")+"}\n";}
function inverseRecord(name,before,after,beforePin,afterPin){
 const b=fields(before),a=fields(after);
 if(assemble(b.fields,b.order)!==before||assemble(a.fields,a.order)!==after)throw Error("lossless field parse "+name);
 const edits=[];for(const k of new Set([...b.order,...a.order]))if(b.fields[k]!==a.fields[k])edits.push({field:k,before:b.fields[k]??null,after:a.fields[k]??null});
 const forward={...b.fields};for(const e of edits){if(e.after===null)delete forward[e.field];else forward[e.field]=e.after;}
 if(assemble(forward,a.order)!==after)throw Error("forward "+name);
 const reverse={...a.fields};for(const e of edits){if(e.before===null)delete reverse[e.field];else reverse[e.field]=e.before;}
 if(assemble(reverse,b.order)!==before)throw Error("reverse "+name);
 return {schema:"P196_NATIVE63_EXACT_ORDERED_FIELD_INVERSE_V1",name,parent:beforePin,current:afterPin,parent_order:b.order,current_order:a.order,changed_fields:edits,unchanged_fields:b.order.filter(k=>b.fields[k]===a.fields[k]),forward_and_reverse_whole_bytes_exact:true,source_or_control_execution:false};
}