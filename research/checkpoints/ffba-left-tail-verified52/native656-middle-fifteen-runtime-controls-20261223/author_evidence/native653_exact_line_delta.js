function exactLineDelta(before,after){
 const a=before.split("\n"),b=after.split("\n"),w=b.length+1,dp=new Uint32Array((a.length+1)*w);
 for(let i=a.length-1;i>=0;i--)for(let j=b.length-1;j>=0;j--)dp[i*w+j]=a[i]===b[j]?dp[(i+1)*w+j+1]+1:Math.max(dp[(i+1)*w+j],dp[i*w+j+1]);
 const hunks=[];let i=0,j=0,h=null;
 const flush=()=>{if(h){hunks.push(h);h=null;}};
 while(i<a.length||j<b.length){
  if(i<a.length&&j<b.length&&a[i]===b[j]){flush();i++;j++;continue;}
  if(!h)h={old_start:i,new_start:j,before:[],after:[]};
  if(j>=b.length||(i<a.length&&dp[(i+1)*w+j]>=dp[i*w+j+1]))h.before.push(a[i++]);else h.after.push(b[j++]);
 }
 flush();
 function apply(source,inverse){const ls=source.split("\n");for(const x of [...hunks].reverse()){const at=inverse?x.new_start:x.old_start,old=inverse?x.after:x.before,now=inverse?x.before:x.after;if(JSON.stringify(ls.slice(at,at+old.length))!==JSON.stringify(old))throw Error("Exact hunk source differs");ls.splice(at,old.length,...now);}return ls.join("\n");}
 if(apply(before,false)!==after||apply(after,true)!==before)throw Error("Full forward/inverse mismatch");
 return{coordinate_system:"ZERO_BASED_SPLIT_NEWLINE_ARRAY_WITH_FINAL_EMPTY_LINE_PRESERVED",hunks,full_forward_exact:true,full_inverse_exact:true};
}
