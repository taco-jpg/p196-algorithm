export function runScalarControls() {
const ngSpecs=[
[10,0,0,[5,0,0]],[6,0,0,[3,0,0]],[9,0,0,[4,0,1]],[0,0,1,[10,1,0]],
[5,0,0,[2,0,1]],[3,0,1,[11,1,1]],[4,1,1,[11,1,1]],[10,1,1,[14,1,1]],
[2,0,0,[1,0,0]],[11,0,0,[5,0,1]],[11,0,1,[15,1,1]],[14,1,1,[16,1,1]],
[18,0,0,[9,0,0]],[0,0,0,[0,0,0]],[9,1,1,[14,1,0]],[0,1,0,null],
[4,1,0,[1,0,1]],[14,0,1,[17,1,0]],[1,1,0,[0,0,0]],[15,0,0,[7,0,1]],[18,0,1,null]
];
const ng=ngSpecs.map(([o,l,b,expect])=>{
const rows=[];for(let x=0;x<=18;x++)for(let u=0;u<=1;u++)for(let v=0;v<=1;v++)
if(u===Math.floor((x+l)/10)&&b===Math.floor((x+v)/10)&&o+10*(u+b)===2*x+l+v)rows.push([x,u,v]);
const expected=expect===null?[]:[expect];return {cell:[o,l,b],rows,expected,pass:JSON.stringify(rows)===JSON.stringify(expected)};
});
const growthSpecs=[
[6,9,0,1,1,[[16,1,1]]],[9,16,1,1,null,[[2,0,0],[11,1,1]]],
[18,16,1,1,null,[]],[3,14,1,1,null,[]],[11,11,1,1,null,[[18,1,1]]],
[11,18,1,1,null,[[2,0,0],[11,1,1]]],[14,18,1,1,null,[[5,0,0],[14,1,1]]],
[0,2,0,0,null,[]],[0,11,1,1,null,[]],[14,2,0,0,null,[]],
[14,11,1,1,null,[]],[1,5,0,0,null,[]],[1,14,1,1,null,[]],[15,9,0,1,1,[]]
];
const growth=growthSpecs.map(([o,p,l,pb,fixedB,expected])=>{
const raw=[];for(let x=0;x<=18;x++)for(let u=0;u<=1;u++)for(let b=0;b<=1;b++)for(let v=0;v<=1;v++)
if((fixedB===null||b===fixedB)&&u===Math.floor((x+l)/10)&&b===Math.floor((x+v)/10)&&o+10*(u+pb)===x+p+l+b)raw.push([x,u,b,v]);
const rows=Array.from(new Map(raw.map(r=>[r.slice(0,3).join(","),r.slice(0,3)])).values());
return {cell:[o,p,l,pb,fixedB],raw,rows,expected,pass:JSON.stringify(rows)===JSON.stringify(expected)};
});
const outer=[2,5,10].map(o=>{const rows=[];for(let x=0;x<=18;x++)for(let u=0;u<=1;u++)for(let b=0;b<=1;b++)
if(u===Math.floor(x/10)&&1===Math.floor((x+b)/10)&&o+10*u===x+1)rows.push([x,u,b]);
const expected=o===2?[[11,1,0],[11,1,1]]:o===5?[[14,1,0],[14,1,1]]:[[9,0,1]];
return{out:o,rows,expected,pass:JSON.stringify(rows)===JSON.stringify(expected)};});
return {status:"COMPUTATIONAL_ONLY",purpose:"Finite independent controls of the exact private arithmetic cells used in the10690 OOM repair and preventive Remaining13 refactor.",native_calls:0,ng,growth,outer,all_pass:[...ng,...growth,...outer].every(r=>r.pass)};

}
console.log(JSON.stringify(runScalarControls(), null, 2));
