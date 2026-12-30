function makeLineInverse(before,after,H){
const A=before.match(/[^\n]*\n|[^\n]+$/g)||[],B=after.match(/[^\n]*\n|[^\n]+$/g)||[],w=B.length+1,dp=new Uint32Array((A.length+1)*w);
for(let i=A.length-1;i>=0;i--)for(let j=B.length-1;j>=0;j--)dp[i*w+j]=A[i]===B[j]?dp[(i+1)*w+j+1]+1:Math.max(dp[(i+1)*w+j],dp[i*w+j+1]);
const ac=[0],bc=[0];for(const x of A)ac.push(ac.at(-1)+x.length);for(const x of B)bc.push(bc.at(-1)+x.length);
let i=0,j=0,start=null;const edits=[];
function flush(){if(start){const oldText=A.slice(start.i,i).join(""),newText=B.slice(start.j,j).join("");edits.push({before_start:ac[start.i],before_end:ac[i],after_start:bc[start.j],after_end:bc[j],before_start_byte:H.utf8(before.slice(0,ac[start.i])).length,after_start_byte:H.utf8(after.slice(0,bc[start.j])).length,before:oldText,after:newText});start=null;}}
while(i<A.length||j<B.length){
 if(i<A.length&&j<B.length&&A[i]===B[j]){flush();i++;j++;}
 else{if(!start)start={i,j};if(i<A.length&&(j===B.length||dp[(i+1)*w+j]>=dp[i*w+j+1]))i++;else j++;}
}flush();
let f=before,b=after;
for(const e of [...edits].reverse()){if(f.slice(e.before_start,e.before_end)!==e.before)throw Error("forward source slice");f=f.slice(0,e.before_start)+e.after+f.slice(e.before_end);if(b.slice(e.after_start,e.after_end)!==e.after)throw Error("reverse source slice");b=b.slice(0,e.after_start)+e.before+b.slice(e.after_end);}
if(f!==after||b!==before)throw Error("whole source inverse");
return {schema:"p196.source.complete_line_inverse.v1",before:H.pin(before),after:H.pin(after),operations:edits,forward_exact:true,inverse_exact:true,method:"LINE_LCS_TEXT_ONLY_NO_SUBJECT_EVALUATION"};
}
