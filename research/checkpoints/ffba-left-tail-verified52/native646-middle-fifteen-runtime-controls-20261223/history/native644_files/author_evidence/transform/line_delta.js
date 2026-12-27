((before,after) => {
 const H=eval(load("H_code")),A=before.match(/[^\n]*\n|[^\n]+$/g)||[],B=after.match(/[^\n]*\n|[^\n]+$/g)||[],n=A.length,m=B.length;
 if(n*m>5000000)throw Error("Use full-file inverse bank for large metadata");
 const dp=Array.from({length:n+1},()=>new Uint16Array(m+1));
 for(let i=n-1;i>=0;i--)for(let j=m-1;j>=0;j--)dp[i][j]=A[i]===B[j]?1+dp[i+1][j+1]:Math.max(dp[i+1][j],dp[i][j+1]);
 let i=0,k=0,oa=0,nb=0,active=null;const edits=[];
 const flush=()=>{if(active){edits.push(active);active=null;}};
 while(i<n||k<m){
   if(i<n&&k<m&&A[i]===B[k]){flush();oa+=A[i].length;nb+=B[k].length;i++;k++;continue;}
   if(!active)active={offset:oa,after_offset:nb,old:"",new:""};
   if(k<m&&(i===n||dp[i][k+1]>=dp[i+1][k])){active.new+=B[k];nb+=B[k].length;k++;}
   else{active.old+=A[i];oa+=A[i].length;i++;}
 }
 flush();let forward=before,inverse=after;
 for(const e of edits.slice().reverse()){if(forward.slice(e.offset,e.offset+e.old.length)!==e.old)throw Error("forward site");forward=forward.slice(0,e.offset)+e.new+forward.slice(e.offset+e.old.length);}
 for(const e of edits.slice().reverse()){if(inverse.slice(e.after_offset,e.after_offset+e.new.length)!==e.new)throw Error("inverse site");inverse=inverse.slice(0,e.after_offset)+e.old+inverse.slice(e.after_offset+e.new.length);}
 if(forward!==after||inverse!==before)throw Error("whole inverse");
 return {before:H.id(before),after:H.id(after),edits,whole_forward_exact:true,whole_inverse_exact:true};
})
