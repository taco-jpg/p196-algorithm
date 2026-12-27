function checkFifteenPump(data){
 const checks=[];const check=(label,pass)=>{checks.push({label,pass:!!pass});if(!pass)throw Error(label);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("growth",eq(data.growth,[0,0,0,1,1,0,0,0,1,0,0,0,1,1,0]));
 check("initial",eq(data.prefix[0].before,data.growth.map(h=>h?9:0)));
 for(const name of["prefix","cycle","suffix"]){const list=data[name];for(let i=0;i<list.length;i++){
  const e=list[i];check(name+"/"+i+"/width",e.before.length===15&&e.after.length===15&&e.inputs.length===15);
  if(i)check(name+"/"+i+"/adjacency",eq(list[i-1].after,e.before));
  for(let j=0;j<15;j++){const c=e.before[j],n=e.after[j],x=e.inputs[j],h=data.growth[j],low=Math.floor(c%4/2),high=c%2,delay=Math.floor((c%64)/4)-1,b=n%2,y=j?e.inputs[j-1]:(name==="prefix"&&i<2?11:0);
   check(name+"/"+i+"/"+j+"/range",Number.isInteger(x)&&0<=x&&x<=18&&(c>=64||x>0));
   check(name+"/"+i+"/"+j+"/carry",Math.floor((x+b)/10)===high);
   check(name+"/"+i+"/"+j+"/emit",(x+low)%10+(h?Math.max(0,delay):(x+b)%10)===y);
   check(name+"/"+i+"/"+j+"/next",n===64+4*(h?(x+b)%10+1:0)+2*Math.floor((x+low)/10)+b);
  }
 }}
 check("prefix length",data.prefix.length===41);check("cycle length",data.cycle.length===32);check("suffix length",data.suffix.length===12);
 check("join prefix cycle",eq(data.prefix.at(-1).after,data.cycle[0].before));check("cycle closed",eq(data.cycle.at(-1).after,data.cycle[0].before));check("join cycle suffix",eq(data.cycle[0].before,data.suffix[0].before));
 let middle=[14,14];const terminal=data.suffix.at(-1).after,centres=[middle];
 for(let j=14;j>=0;j--){const code=terminal[j],high=code%2,delay=Math.floor(code%64/4)-1;let carry=Math.floor(code%4/2);const digits=[];for(const x of middle){digits.push((x+carry)%10);carry=Math.floor((x+carry)/10);}check("centre carry/"+j,carry===high);if(data.growth[j])digits.push(delay);middle=digits.map((x,i)=>x+digits[digits.length-1-i]);centres.push(middle);}
 check("centre seven",eq(middle,[11,11,11,0,11,11,11]));check("centre chain",eq(centres,data.centreChain));
 check("prefix triples",eq(data.prefixTriples,[[11,11,0]].concat(data.growth.map((_,j)=>data.prefix.slice(0,3).map(e=>e.inputs[j])))));
 check("zero count",data.prefix.length-2+data.suffix.length===51);
 return{status:"COMPUTATIONAL_LITERAL_REVIEW_NOT_NATIVE",pass:checks.length,fail:0,checks};
}
