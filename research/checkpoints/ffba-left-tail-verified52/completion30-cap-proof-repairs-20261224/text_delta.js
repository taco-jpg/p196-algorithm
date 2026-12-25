
function makeTextDelta(aText,bText,name){
 const a=aText.split("\n"),b=bText.split("\n");if(a.pop()!==""||b.pop()!=="")throw Error("Expected terminal newline");
 const n=a.length,m=b.length,w=m+1,d=new Uint32Array((n+1)*(m+1));
 for(let i=n-1;i>=0;i--)for(let j=m-1;j>=0;j--)d[i*w+j]=a[i]===b[j]?d[(i+1)*w+j+1]+1:Math.max(d[(i+1)*w+j],d[i*w+j+1]);
 const ops=[];let i=0,j=0;
 while(i<n||j<m){
  if(i<n&&j<m&&a[i]===b[j]){ops.push({tag:" ",line:a[i],old:i+1,new:j+1});i++;j++;}
  else if(j<m&&(i===n||d[i*w+j+1]>=d[(i+1)*w+j])){ops.push({tag:"+",line:b[j],old:i+1,new:j+1});j++;}
  else{ops.push({tag:"-",line:a[i],old:i+1,new:j+1});i++;}
 }
 if(ops.filter(o=>o.tag!=="-").map(o=>o.line).join("\n")+"\n"!==bText||ops.filter(o=>o.tag!=="+").map(o=>o.line).join("\n")+"\n"!==aText)throw Error("Delta mismatch");
 const groups=[];
 for(let k=0;k<ops.length;k++)if(ops[k].tag!==" "){
  const lo=Math.max(0,k-3),hi=Math.min(ops.length,k+4),last=groups[groups.length-1];
  if(last&&lo<=last[1])last[1]=Math.max(last[1],hi);else groups.push([lo,hi]);
 }
 let diff="--- a/"+name+"\n+++ b/"+name+"\n";
 for(const [lo,hi]of groups){
  const h=ops.slice(lo,hi),oc=h.filter(o=>o.tag!=="+").length,nc=h.filter(o=>o.tag!=="-").length;
  diff+="@@ -"+(h[0].old-(oc===0?1:0))+","+oc+" +"+(h[0].new-(nc===0?1:0))+","+nc+" @@\n";
  for(const o of h)diff+=o.tag+o.line+"\n";
 }
 return {diff,operations:ops,forward_exact:true,inverse_exact:true};
}
