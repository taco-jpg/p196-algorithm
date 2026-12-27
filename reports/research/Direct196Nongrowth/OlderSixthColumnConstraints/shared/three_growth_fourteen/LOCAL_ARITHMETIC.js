function checkThreeGrowthArithmetic(){
const rows=[];let E_candidates=0,A_candidates=0;
for(let e5=0;e5<=18;e5++)for(const eLow4 of [0,1])for(const eBack6 of [0,1]){
const eLow5=Math.floor((4+eLow4)/10),eBack5=Math.floor((e5+eBack6)/10);
const d5=(e5+eLow5)%10+(4+eBack5)%10;
if(d5!==14)continue;E_candidates++;
for(let a5=0;a5<=18;a5++)for(const aLow4 of [0,1])for(const aBack6 of [0,1]){
const aLow5=Math.floor((13+aLow4)/10),aBack5=Math.floor((a5+aBack6)/10);
if((a5+aLow5)%10+(13+aBack5)%10!==e5)continue;A_candidates++;
for(const f4 of [8,17])for(let f5=0;f5<=18;f5++)for(const fLow4 of [0,1])for(const fBack6 of [0,1]){
const fLow5=Math.floor((f4+fLow4)/10),fBack5=Math.floor((f5+fBack6)/10);
if((f5+fLow5)%10+(f4+fBack5)%10!==a5)continue;
if(!(e5===9&&a5===14&&(f5===6||f5===15)))throw Error("local counterexample");
rows.push({e5,eLow4,eBack6,eLow5,eBack5,d5,a5,aLow4,aBack6,aLow5,aBack5,f4,f5,fLow4,fBack6,fLow5,fBack5});
}}}
return {schema:"p196-three-growth-fourteen-local-arithmetic-v1",status:"PASS_SUPPLEMENTARY_LOCAL_ARITHMETIC_ONLY",E_candidates,A_candidates,cases:rows.length,F5:[...new Set(rows.map(r=>r.f5))].sort((a,b)=>a-b),A5:[...new Set(rows.map(r=>r.a5))],E5:[...new Set(rows.map(r=>r.e5))],rows,native:0,scope:"Necessary local carry arithmetic, no full-row or actual196 realization. The Lean proof uses equations, not this table."};
}
if(typeof module!=="undefined")module.exports={checkThreeGrowthArithmetic};
