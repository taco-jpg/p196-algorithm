function realizeCoefficientWordWithZeroMod11(word){
 const digits=Array(word.length).fill(0);
 for(let j=0;j<Math.floor(word.length/2);j++){digits[j]=Math.min(9,word[j]);digits[word.length-1-j]=word[j]-digits[j];}
 if(word.length%2){const m=Math.floor(word.length/2);if(word[m]%2)throw Error("odd center");digits[m]=word[m]/2;}
 const number=ds=>BigInt(ds.slice().reverse().join(""));
 if(!digits[digits.length-1])throw Error("noncanonical initial representative");
 for(let j=0;j<Math.floor(word.length/2);j++){
  const k=word.length-1-j;
  for(let a=Math.max(0,word[j]-9);a<=Math.min(9,word[j]);a++){
   const ds=digits.slice();ds[j]=a;ds[k]=word[j]-a;
   if(ds[ds.length-1]&&number(ds)%11n===0n)return{seed:number(ds).toString(),digits:ds,modified_pair:j};
  }
 }
 throw Error("no zero-mod11 representative among single-pair changes");
}