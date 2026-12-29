
const canonical=v=>JSON.stringify((function f(x){if(Array.isArray(x))return x.map(f);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,f(x[k])]));return x})(v),null,2)+"\n";
function pair(path,before,after){
 if(!/^[\x00-\x7f]*$/.test(before+after))throw Error("pair ASCII boundary");
 const a=before.match(/[^\n]*\n|[^\n]+$/g)||[],b=after.match(/[^\n]*\n|[^\n]+$/g)||[];
 const w=b.length+1,dp=new Uint32Array((a.length+1)*w);
 for(let i=a.length-1;i>=0;i--)for(let j=b.length-1;j>=0;j--)dp[i*w+j]=a[i]===b[j]?1+dp[(i+1)*w+j+1]:Math.max(dp[(i+1)*w+j],dp[i*w+j+1]);
 let i=0,j=0,ao=0,bo=0,pending=null;const spans=[];
 const flush=()=>{if(pending){spans.push({...pending,removed_bytes:pending.removed_utf8.length,inserted_bytes:pending.inserted_utf8.length});pending=null;}};
 while(i<a.length||j<b.length){
  if(i<a.length&&j<b.length&&a[i]===b[j]){flush();ao+=a[i++].length;bo+=b[j++].length;continue;}
  if(!pending)pending={before_offset_utf8:ao,after_offset_utf8:bo,removed_utf8:"",inserted_utf8:""};
  if(i<a.length&&(j===b.length||dp[(i+1)*w+j]>=dp[i*w+j+1])){pending.removed_utf8+=a[i];ao+=a[i++].length;}
  else{pending.inserted_utf8+=b[j];bo+=b[j++].length;}
 }
 flush();
 const apply=(s,inverse)=>{for(const z of spans.slice().reverse()){const at=inverse?z.after_offset_utf8:z.before_offset_utf8,old=inverse?z.inserted_utf8:z.removed_utf8,neo=inverse?z.removed_utf8:z.inserted_utf8;if(s.slice(at,at+old.length)!==old)throw Error("span mismatch "+path);s=s.slice(0,at)+neo+s.slice(at+old.length);}return s;};
 if(apply(before,false)!==after||apply(after,true)!==before)throw Error("inverse "+path);
 return{path,before:{identity:H.pin(before),complete_utf8:before},after:{identity:H.pin(after),complete_utf8:after},forward:{apply_order:"descending before_offset_utf8",spans},inverse:{apply_order:"descending before_offset_utf8",spans:spans.map(s=>({before_offset_utf8:s.after_offset_utf8,after_offset_utf8:s.before_offset_utf8,removed_utf8:s.inserted_utf8,inserted_utf8:s.removed_utf8,removed_bytes:s.inserted_bytes,inserted_bytes:s.removed_bytes}))},span_count:spans.length,whole_forward_exact:true,whole_inverse_exact:true};
}
return{canonical,pair};
