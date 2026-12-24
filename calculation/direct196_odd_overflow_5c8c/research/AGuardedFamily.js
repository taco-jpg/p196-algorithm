function familyProbe(r){
 const half=[16,9,13,...Array.from({length:r},()=>[5,4]).flat(),5],word=[...half,18,...[...half].reverse()];
 const s="857"+"32".repeat(r)+"39"+"2".repeat(2*r+1)+"648";let n=BigInt(s);
 const rows=[];const rev=x=>BigInt(String(x).split("").reverse().join(""));
 function pair(x){const ds=String(x).split("").reverse().map(Number);return ds.map((d,i)=>d+ds[ds.length-1-i]);}
 for(let t=0;t<=5;t++){rows.push({t,n:String(n),mod99:Number(n%99n),palindrome:n===rev(n),pairWord:pair(n)});n+=rev(n);}
 const target=[7,7,4,...Array(2*r+1).fill(9),14,14,...Array(2*r+1).fill(9),4,7,7];
 return {r,width:word.length,m:4*r+5,word,target,rows,sourceMatch:JSON.stringify(word)===JSON.stringify(rows[0].pairWord),targetMatch:JSON.stringify(target)===JSON.stringify(rows[1].pairWord)};
}
