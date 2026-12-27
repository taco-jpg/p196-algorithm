function lineDelta(before,after,H){
 const a=before.match(/[^\n]*\n|[^\n]+$/g)||[],b=after.match(/[^\n]*\n|[^\n]+$/g)||[];
 const m=a.length,n=b.length,d=Array.from({length:m+1},()=>new Uint32Array(n+1));
 for(let i=m-1;i>=0;i--)for(let j=n-1;j>=0;j--)d[i][j]=a[i]===b[j]?d[i+1][j+1]+1:Math.max(d[i+1][j],d[i][j+1]);
 let i=0,j=0,ai=0,bj=0,cur=null;const edits=[];
 const flush=()=>{if(cur){edits.push(cur);cur=null;}};
 while(i<m||j<n){
  if(i<m&&j<n&&a[i]===b[j]){flush();ai+=a[i++].length;bj+=b[j++].length;continue;}
  if(!cur)cur={before_offset:ai,after_offset:bj,before:"",after:""};
  if(j<n&&(i===m||d[i][j+1]>=d[i+1][j])){cur.after+=b[j];bj+=b[j++].length;}
  else{cur.before+=a[i];ai+=a[i++].length;}
 }
 flush();let forward=before,inverse=after;
 for(const e of [...edits].reverse()){if(forward.slice(e.before_offset,e.before_offset+e.before.length)!==e.before)throw Error("forward interval");forward=forward.slice(0,e.before_offset)+e.after+forward.slice(e.before_offset+e.before.length);if(inverse.slice(e.after_offset,e.after_offset+e.after.length)!==e.after)throw Error("inverse interval");inverse=inverse.slice(0,e.after_offset)+e.before+inverse.slice(e.after_offset+e.after.length);}
 if(forward!==after||inverse!==before)throw Error("full source inverse");
 return {schema:"p196-copy342-complete-source-positional-delta/v1",before:H.id(before),after:H.id(after),offset_units:"JavaScript UTF16 code units; each complete text additionally bound as UTF8 bytes",edits,whole_forward_exact:true,whole_inverse_exact:true};
}
