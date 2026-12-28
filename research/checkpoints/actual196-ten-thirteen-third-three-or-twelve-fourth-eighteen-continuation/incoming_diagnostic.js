function incoming(prefix){
 let rows=[{columns:[],low:[0],high:[0]}];
 for(const y of prefix){const next=[];for(const r of rows){const i=r.columns.length,lo=r.low[i],hi=r.high[i];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b)next.push({columns:[...r.columns,x],low:[...r.low,a],high:[...r.high,b]});}rows=next;}
 const nongrowing=rows;rows=[];
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(prefix[0]+10*a===x+1&&1===Math.floor((x+b)/10))rows.push({columns:[x],low:[0,a],high:[1,b]});
 for(let i=1;i<prefix.length;i++){const next=[];for(const r of rows){const lo=r.low[i],hi=r.high[i],last=r.columns[i-1];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){const a=Math.floor((x+lo)/10);if(a<=1&&hi===Math.floor((x+b)/10)&&prefix[i]===(x+lo)%10+(last+hi)%10)next.push({columns:[...r.columns,x],low:[...r.low,a],high:[...r.high,b]});}}rows=next;}
 return {prefix,nongrowing,growing:rows};
}
module.exports={incoming};
