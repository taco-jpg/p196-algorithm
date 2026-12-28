function exactTextInverse(before,after) {
 const a=before.match(/.*(?:\n|$)/g).filter(Boolean),b=after.match(/.*(?:\n|$)/g).filter(Boolean);
 const n=a.length,m=b.length,rows=Array.from({length:n+1},()=>new Uint16Array(m+1));
 for(let x=n-1;x>=0;x--)for(let y=m-1;y>=0;y--)rows[x][y]=a[x]===b[y]?1+rows[x+1][y+1]:Math.max(rows[x+1][y],rows[x][y+1]);
 let x=0,y=0,ap=0,bp=0,pending=null;const groups=[];
 const flush=()=>{if(!pending)return;let l=0;while(l<pending.before.length&&l<pending.after.length&&pending.before[l]===pending.after[l])l++;let r=0;while(r<pending.before.length-l&&r<pending.after.length-l&&pending.before[pending.before.length-1-r]===pending.after[pending.after.length-1-r])r++;groups.push({before_start_utf16:pending.as+l,before_end_utf16:pending.as+pending.before.length-r,after_start_utf16:pending.bs+l,after_end_utf16:pending.bs+pending.after.length-r,before:pending.before.slice(l,pending.before.length-r),after:pending.after.slice(l,pending.after.length-r)});pending=null;};
 while(x<n||y<m){if(x<n&&y<m&&a[x]===b[y]){flush();ap+=a[x++].length;bp+=b[y++].length;}else{if(!pending)pending={as:ap,bs:bp,before:"",after:""};if(y<m&&(x===n||rows[x][y+1]>rows[x+1][y])){pending.after+=b[y];bp+=b[y++].length;}else{pending.before+=a[x];ap+=a[x++].length;}}}flush();
 const apply=(s,reverse=false)=>{for(const g of [...groups].reverse()){const start=g[reverse?"after_start_utf16":"before_start_utf16"],end=g[reverse?"after_end_utf16":"before_end_utf16"],old=g[reverse?"after":"before"],neu=g[reverse?"before":"after"];if(s.slice(start,end)!==old)throw Error("inverse old bytes mismatch");s=s.slice(0,start)+neu+s.slice(end);}return s;};
 if(apply(before)!==after||apply(after,true)!==before)throw Error("Complete inverse failed");
 return groups.map((g,index)=>({index,...g}));
}
