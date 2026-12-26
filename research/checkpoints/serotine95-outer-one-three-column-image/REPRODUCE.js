function forward(p){let c=0;const d=[];for(const x of p){const s=x+c;d.push(s%10);c=Math.floor(s/10);}if(c)d.push(c);return {growth:c,row:d.map((x,i)=>x+d[d.length-1-i])};}
function allowed(j,k){return j<=10&&k<=18&&(j!==0||k>=9)&&(j===0||(j<=k+2&&k<=j+9));}
function witnessParameters(j,k){return j===0?[9,k===9?9:k-10,0]:j===1?[0,k===10?9:k,k===10?18:0]:k===j-2?[j+8,9,0]:k<=j+7?[j+8,k+1-j,0]:k===j+8?[j+8,18,0]:[j-1,9,18];}
const examples=new Map();
for(let x=0;x<=18;x++)for(let y=0;y<=18;y++)for(const center of [0,18]){const row=[10,x,y,center,center,y,x,10],q=forward(row);if(q.row[0]!==1)throw Error("outer");const key=q.row[1]+","+q.row[2];if(!examples.has(key))examples.set(key,{row,result:q});}
const scalar=[];for(let x=0;x<=18;x++)for(let y=0;y<=18;y++)for(let d=0;d<=1;d++){const c=Math.floor((y+d)/10),b=Math.floor((x+c)/10),j=(x+1)%10+b,k=(y+Math.floor((x+1)/10))%10+(x+c)%10;scalar.push({x,y,b,c,d,j,k,pass:allowed(j,k)});}
const formula=[],mismatches=[];for(let j=0;j<=18;j++)for(let k=0;k<=18;k++){if(allowed(j,k)!==examples.has(j+","+k))mismatches.push({j,k});if(allowed(j,k)){const[x,y,c]=witnessParameters(j,k),row=[10,x,y,c,c,y,x,10],q=forward(row);formula.push({j,k,row,pass:q.growth===1&&q.row[0]===1&&q.row[1]===j&&q.row[2]===k&&row.every(v=>v>=0&&v<=18)});}}
if(mismatches.length||scalar.some(x=>!x.pass)||formula.some(x=>!x.pass))throw Error("failed");
console.log(JSON.stringify({pairs:examples.size,examples:[...examples],scalar,formula,mismatches}));
