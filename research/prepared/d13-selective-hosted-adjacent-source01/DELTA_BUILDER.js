function lineDelta(before,after,H){
const A=before.match(/[^\n]*\n|[^\n]+$/g)||[],B=after.match(/[^\n]*\n|[^\n]+$/g)||[],dp=Array.from({length:A.length+1},()=>new Uint16Array(B.length+1));
for(let a=A.length-1;a>=0;a--)for(let b=B.length-1;b>=0;b--)dp[a][b]=A[a]===B[b]?1+dp[a+1][b+1]:Math.max(dp[a+1][b],dp[a][b+1]);
let a=0,b=0,op=0,np=0;const edits=[];
while(a<A.length||b<B.length){if(a<A.length&&b<B.length&&A[a]===B[b]){op+=A[a++].length;np+=B[b++].length;continue;}const x=op,y=np;let old="",fresh="";while(a<A.length||b<B.length){if(a<A.length&&b<B.length&&A[a]===B[b])break;if(b<B.length&&(a===A.length||dp[a][b+1]>=dp[a+1][b])){fresh+=B[b];np+=B[b++].length;}else{old+=A[a];op+=A[a++].length;}}edits.push({before_position:x,after_position:y,before:old,after:fresh});}
let f=before,r=after;
for(const e of [...edits].reverse()){if(f.slice(e.before_position,e.before_position+e.before.length)!==e.before)throw Error("forward region");f=f.slice(0,e.before_position)+e.after+f.slice(e.before_position+e.before.length);}
for(const e of [...edits].reverse()){if(r.slice(e.after_position,e.after_position+e.after.length)!==e.after)throw Error("inverse region");r=r.slice(0,e.after_position)+e.before+r.slice(e.after_position+e.after.length);}
if(f!==after||r!==before)throw Error("whole delta");
return{schema:"p196.selective-adjacent-recovered-line-delta.v1",baseline:H.pinText(before),current:H.pinText(after),edits,whole_forward_inverse_exact:true,qualification:"New documentary delta from complete saved source texts; the prior shortened locator produced a preserved invalid-argument response. Source bytes are unchanged.",helper_invocations:0,original_calls:0};
}
