function sourceDiff(before, after) {
 if(before===after)return [];
 const a=before.match(/[^\n]*\n|[^\n]+$/g)||[],b=after.match(/[^\n]*\n|[^\n]+$/g)||[];
 const n=a.length,m=b.length,dp=new Uint16Array((n+1)*(m+1));
 if(n>6000||m>6000)throw Error("bounded source diff");
 for(let i=n-1;i>=0;i--)for(let j=m-1;j>=0;j--)
  dp[i*(m+1)+j]=a[i]===b[j]?dp[(i+1)*(m+1)+j+1]+1:Math.max(dp[(i+1)*(m+1)+j],dp[i*(m+1)+j+1]);
 let i=0,j=0,bo=0,ao=0,h=null,out=[];
 function flush(){if(h){out.push(h);h=null;}}
 while(i<n||j<m){
  if(i<n&&j<m&&a[i]===b[j]){flush();bo+=a[i].length;ao+=b[j].length;i++;j++;}
  else{if(!h)h={before_utf16_offset:bo,after_utf16_offset:ao,old_text:"",new_text:""};
   if(j<m&&(i===n||dp[i*(m+1)+j+1]>=dp[(i+1)*(m+1)+j])){h.new_text+=b[j];ao+=b[j].length;j++;}
   else{h.old_text+=a[i];bo+=a[i].length;i++;}}
 }
 flush();return out;
}
