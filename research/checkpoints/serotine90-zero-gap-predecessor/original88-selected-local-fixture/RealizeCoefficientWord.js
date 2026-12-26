function realizeCoefficientWord(word){
 const digits=Array(word.length).fill(0);
 for(let j=0;j<Math.floor(word.length/2);j++){digits[j]=Math.min(9,word[j]);digits[word.length-1-j]=word[j]-digits[j];}
 if(word.length%2){const m=Math.floor(word.length/2);if(word[m]%2)throw Error("odd center");digits[m]=word[m]/2;}
 if(!digits[digits.length-1])throw Error("noncanonical representative");
 return digits.slice().reverse().join("");
}