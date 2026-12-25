// Fixed incoming-control arithmetic only. No inverse enumeration, compiler, theorem replay, network or filesystem access.
// Lean source: f6aeedf0be06279291d97d9414fe3cc28051467f
const numbers = ["18000300000000000820232799929999999999423947594","67575232500000000813232523132799999999424247675","125249475000000000536365046364599999999947505251","277755224999999996000005609999600000000522447772","555499450000000002999912110000299999999945005544"];
const expectedReachedColumns = [11,14,11,14,9,4,7,4,9,9,9,9,9,9,9,9,9,15,3,6,3,6,4,10,4,6,3,6,3,15,9,9,9,9,9,9,9,9,9,4,7,4,9,14,11,14,11];
function assert(ok,label){if(!ok)throw new Error(label);}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
const rows=numbers.map(decimal=>{
 const n=BigInt(decimal),digits=[...decimal].reverse().map(Number),width=digits.length;
 const columns=digits.map((d,i)=>d+digits[width-1-i]),carry=[0],output=[];
 for(const x of columns){const z=x+carry[carry.length-1];carry.push(Math.floor(z/10));output.push(z%10);}
 const terminal=carry[width],emitted=terminal===0?output:output.concat(terminal);
 const nextColumns=emitted.map((d,i)=>d+emitted[emitted.length-1-i]);
 const reverse=BigInt([...decimal].reverse().join(""));
 return {decimal,width,digits,columns,carry,output,terminal,emitted,nextColumns,reverse:reverse.toString(),nextValue:(n+reverse).toString(),mod9:Number(n%9n),mod11:Number(n%11n),mod99:Number(n%99n)};
});
for(let k=0;k<4;k++){
 assert(rows[k].nextValue===rows[k+1].decimal,"numeric edge"+k);
 assert(same(rows[k].emitted,rows[k+1].digits),"complete digit edge"+k);
 assert(same(rows[k].nextColumns,rows[k+1].columns),"complete column edge"+k);
}
assert(rows.every(r=>r.width>0&&r.digits[r.width-1]>0&&r.digits.every(x=>0<=x&&x<=9)),"canonical");
assert(same(rows.map(r=>r.width),[47,47,48,48,48]),"widths");
assert(same(rows.slice(0,4).map(r=>r.terminal),[0,1,0,0]),"NG/G/NG/NG");
assert(same(rows.map(r=>r.mod99),[22,44,88,77,55]),"mod99");
assert(same(rows.map(r=>r.mod9),[4,8,7,5,1]),"mod9");
assert(rows.every(r=>r.mod11===0),"all five divisible11");
assert(same(rows[1].columns,expectedReachedColumns),"exact imported seedColumns");
assert(same(rows[0].columns.slice(0,5),[5,17,5,7,4]),"parent prefix");
assert(same(rows[4].columns.slice(0,3),[9,9,10]),"final9910");
assert(rows[4].columns.slice(3,17).every(x=>x===9),"all nine3..16");
assert(rows[4].columns[17]===4,"marker17");
const result={schema:"p196.long-strip-incoming-independent-fixed-data.v1",status:"COMPUTATIONAL_ONLY_SOURCE_NATIVE_PENDING",source:"f6aeedf0be06279291d97d9414fe3cc28051467f",numbers,rows,native_execution:0,inverse_searches:0,orbit196_claimed:false};
result;
