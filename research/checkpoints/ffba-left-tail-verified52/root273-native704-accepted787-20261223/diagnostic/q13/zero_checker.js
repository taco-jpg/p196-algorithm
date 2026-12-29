function terminalPrefixStrong(v,b){
 let i=0;const trace=[];
 while(i<v.length){
  const y=v[i],next=knownReverse(v,i+1);
  if(b>y+1||y>b+10){trace.push({i,b,y,case:"head-bound-failure"});return{possible:false,trace};}
  if(b<=y&&y<=b+9){trace.push({i,b,y,case:"normal"});b=y-b;i++;continue;}
  if(y===b+10&&i+1<v.length&&0<=v[i+1]&&v[i+1]<=8){trace.push({i,b,y,next:v[i+1],case:"excess-zero-or-low"});b=v[i+1]+1;i+=2;continue;}
  if(y===b+10&&next===1){trace.push({i,b,y,case:"excess-reverse-one"});return{possible:false,trace};}
  if(b>0&&y+1===b&&next===0){trace.push({i,b,y,case:"deficit-reverse-zero"});return{possible:false,trace};}
  trace.push({i,b,y,case:"unresolved-boundary"});return{possible:true,trace};
 }
 return{possible:true,trace};
}