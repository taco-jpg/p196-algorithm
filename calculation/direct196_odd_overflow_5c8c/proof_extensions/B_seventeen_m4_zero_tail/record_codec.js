function compactProductRecordCodec() {
 const A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 function prefix(a,b){let n=0;while(n<a.length&&n<b.length&&a[n]===b[n])n++;return A[n]+b.slice(n);}
 function expand(a,b,width){const n=A.indexOf(b[0]);if(n<0||n>a.length)throw Error("BAD_PREFIX");const s=a.slice(0,n)+b.slice(1);if(s.length!==width)throw Error("BAD_WIDTH");return s;}
 return {
  encode(records){let s="",x="",out="";for(const rec of records){const a=rec.split("|");if(a.length!==3)throw Error("BAD_RECORD");out+=a[0]+"|"+prefix(s,a[1])+"|"+prefix(x,a[2])+"\n";s=a[1];x=a[2];}return out;},
  decode(text,width){if(text&&!text.endsWith("\n"))throw Error("INCOMPLETE");let s="",x="";return text?text.slice(0,-1).split("\n").map(line=>{const a=line.split("|");if(a.length!==3||!(/^[0-9a-z]+$/.test(a[0])))throw Error("BAD_RECORD");s=expand(s,a[1],width);x=expand(x,a[2],width);if(Array.from(s).some(c=>A.indexOf(c)<0||A.indexOf(c)>43)||Array.from(x).some(c=>A.indexOf(c)<0||A.indexOf(c)>18))throw Error("BAD_CODE");return a[0]+"|"+s+"|"+x;}):[];}
 };
}
