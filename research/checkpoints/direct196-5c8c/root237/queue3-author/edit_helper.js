return function edit(base, changes, H){
 let body=base;const records=[];
 for(const c of changes){const before=c.before,after=c.after,count=body.split(before).length-1;if(!before||count!==(c.count??1))throw Error("Exact edit count: "+c.label+" got "+count);const positions=[];let at=0;while((at=body.indexOf(before,at))>=0){positions.push(at);at+=before.length;}records.push({label:c.label,before,after,count,positions});body=body.split(before).join(after);}
 let inverse=body;for(const r of [...records].reverse()){for(const at of r.positions.map((p,i)=>p+i*(r.after.length-r.before.length)).reverse()){if(inverse.slice(at,at+r.after.length)!==r.after)throw Error("Inverse mismatch "+r.label);inverse=inverse.slice(0,at)+r.before+inverse.slice(at+r.after.length);}}
 if(inverse!==base)throw Error("Whole inverse mismatch");return{body,pin:H.pin(body),original:H.pin(base),edits:records,inverse_exact:true};
};