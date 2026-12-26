function carryArray(row){let c=[0];for(const x of row)c.push(Math.floor((x+c.at(-1))/10));return c;}

function prefixStep(row,boundary,widthGrowth){const lower=carryArray(row),upper=Array(row.length+1).fill(0);upper[row.length]=boundary;for(let i=row.length-1;i>=0;i--)upper[i]=Math.floor((row[i]+upper[i+1])/10);if(upper[0]!==widthGrowth)return null;const out=row.map((x,i)=>(x+lower[i])%10+(widthGrowth?(i===0?1:(row[i-1]+upper[i])%10):(x+upper[i+1])%10));return{out,upper,lower};}
