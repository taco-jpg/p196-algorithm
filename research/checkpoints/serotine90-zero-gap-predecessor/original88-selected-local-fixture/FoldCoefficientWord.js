function foldCoefficientWord(word){
 const carry=[0],digits=[];
 for(let j=0;j<word.length;j++){digits.push((word[j]+carry[j])%10);carry.push(Math.floor((word[j]+carry[j])/10));}
 if(carry[word.length])digits.push(carry[word.length]);
 return{input:word,carry,digits,next:digits.map((x,j)=>x+digits[digits.length-1-j])};
}