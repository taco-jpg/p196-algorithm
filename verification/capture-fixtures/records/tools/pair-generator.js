return function(H,before,after,label){
 const lines=s=>s.match(/[^\n]*\n|[^\n]+$/g)||[];
 const a=lines(before),b=lines(after),n=a.length,m=b.length;
 if(n>4000||m>4000)throw Error("bounded line correspondence");
 const dp=Array.from({length:n+1},()=>new Uint16Array(m+1));
 for(let i=n-1;i>=0;i--)for(let j=m-1;j>=0;j--)dp[i][j]=a[i]===b[j]?dp[i+1][j+1]+1:Math.max(dp[i+1][j],dp[i][j+1]);
 let i=0,j=0,oldPos=0,newPos=0,pending=null;const spans=[];
 const flush=()=>{if(pending){spans.push(pending);pending=null;}};
 while(i<n||j<m){
  if(i<n&&j<m&&a[i]===b[j]){flush();oldPos+=a[i++].length;newPos+=b[j++].length;continue;}
  if(!pending)pending={before_offset_utf16:oldPos,after_offset_utf16:newPos,remove_utf8:"",insert_utf8:""};
  if(i<n&&(j===m||dp[i+1][j]>=dp[i][j+1])){pending.remove_utf8+=a[i];oldPos+=a[i++].length;}
  else {pending.insert_utf8+=b[j];newPos+=b[j++].length;}
 }
 flush();
 function apply(text,reverse){
  for(let k=spans.length-1;k>=0;k--){
   const s=spans[k],at=reverse?s.after_offset_utf16:s.before_offset_utf16;
   const rem=reverse?s.insert_utf8:s.remove_utf8,ins=reverse?s.remove_utf8:s.insert_utf8;
   if(text.slice(at,at+rem.length)!==rem)throw Error("whole correspondence before-image");
   text=text.slice(0,at)+ins+text.slice(at+rem.length);
  }
  return text;
 }
 if(apply(before,false)!==after||apply(after,true)!==before)throw Error("whole inverse mismatch");
 return {label,scope:"Distinct isolated fixture controller extraction; the predecessor production source is not mutated.",
 offset_unit:"UTF16 code units in complete_utf8; each span also retains exact UTF8 text",
 before:{identity:H.pin(before),complete_utf8:before},after:{identity:H.pin(after),complete_utf8:after},
 forward_spans:spans,inverse_spans:spans.map(s=>({before_offset_utf16:s.after_offset_utf16,after_offset_utf16:s.before_offset_utf16,remove_utf8:s.insert_utf8,insert_utf8:s.remove_utf8})),
 checks:{forward_whole_equal:true,inverse_whole_equal:true,spans_each_direction:spans.length}};
};