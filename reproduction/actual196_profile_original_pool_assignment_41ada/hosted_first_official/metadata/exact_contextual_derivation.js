function exactContextualDerivation(before,after) {
 const a=before.match(/[^\n]*\n|[^\n]+$/g)||[],b=after.match(/[^\n]*\n|[^\n]+$/g)||[];
 const n=a.length,m=b.length;
 if(n>2000||m>2000)throw Error("Bounded source line inventory");
 const dp=Array.from({length:n+1},()=>new Uint16Array(m+1));
 for(let i=n-1;i>=0;i--)for(let j=m-1;j>=0;j--)dp[i][j]=a[i]===b[j]?dp[i+1][j+1]+1:Math.max(dp[i+1][j],dp[i][j+1]);
 const h=[];let i=0,j=0,current=null;
 while(i<n||j<m){
  if(i<n&&j<m&&a[i]===b[j]){if(current){current.a1=i;current.b1=j;h.push(current);current=null;}i++;j++;}
  else {if(!current)current={a0:i,b0:j};if(i<n&&(j===m||dp[i+1][j]>=dp[i][j+1]))i++;else j++;}
 }
 if(current){current.a1=i;current.b1=j;h.push(current);}
 function expand(x){
  if(x.a0>0&&x.b0>0&&a[x.a0-1]===b[x.b0-1]){x.a0--;x.b0--;}
  if(x.a1<n&&x.b1<m&&a[x.a1]===b[x.b1]){x.a1++;x.b1++;}
 }
 h.forEach(expand);
 let rounds=0;
 while(true){
  if(++rounds>n+m+4)throw Error("Context merge bound");
  let changed=false;
  for(let k=0;k<h.length-1;k++)if(h[k].a1>=h[k+1].a0||h[k].b1>=h[k+1].b0){h[k].a1=h[k+1].a1;h[k].b1=h[k+1].b1;h.splice(k+1,1);changed=true;k--;}
  for(const x of h){const u=a.slice(x.a0,x.a1).join(""),v=b.slice(x.b0,x.b1).join("");if(!u||!v||before.split(u).length!==2||after.split(v).length!==2){const old=JSON.stringify(x);expand(x);if(JSON.stringify(x)===old)throw Error("Unique literal context unavailable");changed=true;}}
  if(!changed)break;
 }
 const ops=h.map(x=>({before:a.slice(x.a0,x.a1).join(""),after:b.slice(x.b0,x.b1).join(""),occurrences:1}));
 let forward=before;for(const op of ops){if(forward.split(op.before).length!==2)throw Error("Forward exact context");forward=forward.replace(op.before,op.after);}if(forward!==after)throw Error("Forward equality");
 let inverse=after;for(const op of ops.slice().reverse()){if(inverse.split(op.after).length!==2)throw Error("Inverse exact context");inverse=inverse.replace(op.after,op.before);}if(inverse!==before)throw Error("Inverse equality");
 return ops;
}
