function invertGuard14Data(rows,H){
const records=[],checks=[];for(const row of rows){
const b=JSON.parse(row.before_text),a=JSON.parse(row.after_text),ops=[];
for(const key of new Set([...Object.keys(b),...Object.keys(a)])){const hb=Object.hasOwn(b,key),ha=Object.hasOwn(a,key);if(hb!==ha||!H.equal(b[key],a[key]))ops.push({key,before_exists:hb,after_exists:ha,...(hb?{before:b[key]}:{}),...(ha?{after:a[key]}:{})});}
function apply(start,direction,order){const v=JSON.parse(JSON.stringify(start));for(const o of ops){const exists=o[direction+"_exists"];if(exists)v[o.key]=o[direction];else delete v[o.key];}return JSON.stringify(Object.fromEntries(order.map(k=>[k,v[k]])),null,2)+"\n";}
const forward=apply(b,"after",Object.keys(a)),reverse=apply(a,"before",Object.keys(b));
checks.push({name:row.name+" complete forward",pass:forward===row.after_text},{name:row.name+" complete reverse",pass:reverse===row.before_text},{name:row.name+" before hash",pass:H.equal(H.textPin(row.before_text),row.before)},{name:row.name+" after hash",pass:H.equal(H.textPin(row.after_text),row.after)});
records.push({name:row.name,before:row.before,after:row.after,before_key_order:Object.keys(b),after_key_order:Object.keys(a),operations:ops});
}
return{schema:"P196_ORIGINAL_GUARD14_WHOLE_DATA_INVERSE_V1",status:"EXACT_FORWARD_AND_REVERSE_OVER_FULL_AUTHENTICATED_JSON",serialization:"JSON.stringify(object, null, 2) followed by LF; complete top-level key orders retained",records,comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,source_changes:0,source_execution:0,provider_replay:0};
}
