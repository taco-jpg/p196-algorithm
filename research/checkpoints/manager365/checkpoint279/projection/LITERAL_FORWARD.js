return function(s,e){
 function low(s,a){return s.map(x=>{const d=(x+a)%10;a=Math.floor((x+a)/10);return d;});}
 function high(s,e){if(s.length===0)return [e,[]];const [a,...tail]=s;const [b,ds]=high(tail,e);return [Math.floor((a+b)/10),[(a+b)%10,...ds]];}
 const lo=low(s,0),hi=high(s,e),shift=hi[0]===0?hi[1]:[1,...hi[1]];
 return lo.map((x,i)=>x+shift[i]);
};