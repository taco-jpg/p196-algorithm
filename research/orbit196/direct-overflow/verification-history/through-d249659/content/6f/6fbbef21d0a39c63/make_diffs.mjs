function unified(before,after,oldName,newName){
 const a=before.split("\n"),b=after.split("\n");if(a.at(-1)==="")a.pop();if(b.at(-1)==="")b.pop();
 const n=a.length,m=b.length,dp=Array.from({length:n+1},()=>new Uint32Array(m+1));
 for(let i=n-1;i>=0;i--)for(let j=m-1;j>=0;j--)dp[i][j]=a[i]===b[j]?dp[i+1][j+1]+1:Math.max(dp[i+1][j],dp[i][j+1]);
 let i=0,j=0;const ops=[];while(i<n||j<m){if(i<n&&j<m&&a[i]===b[j]){ops.push({k:" ",v:a[i++]});j++;}else if(j<m&&(i===n||dp[i][j+1]>dp[i+1][j]))ops.push({k:"+",v:b[j++]});else ops.push({k:"-",v:a[i++]});}
 const changed=ops.flatMap((x,k)=>x.k===" "?[]:[k]),ranges=[];
 for(const x of changed){const start=Math.max(0,x-3),end=Math.min(ops.length,x+4);if(ranges.length&&start<=ranges.at(-1)[1])ranges.at(-1)[1]=Math.max(ranges.at(-1)[1],end);else ranges.push([start,end]);}
 const oldPos=[1],newPos=[1];for(const o of ops){oldPos.push(oldPos.at(-1)+(o.k==="+"?0:1));newPos.push(newPos.at(-1)+(o.k==="-"?0:1));}
 let out="--- "+oldName+"\n+++ "+newName+"\n";
 for(const [lo,hi]of ranges){const oldCount=oldPos[hi]-oldPos[lo],newCount=newPos[hi]-newPos[lo];out+="@@ -"+oldPos[lo]+","+oldCount+" +"+newPos[lo]+","+newCount+" @@\n"+ops.slice(lo,hi).map(x=>x.k+x.v+"\n").join("");}
 return out;
}
return unified(I.before,I.after,I.oldName,I.newName);