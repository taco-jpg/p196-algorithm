function checkMiddleClosureArithmetic(){
const rows=[];
for(const hLow4 of [0,1])for(const gLow4 of [0,1])for(const fLow3 of [0,1])
for(const hBack6 of [0,1])for(const gBack6 of [0,1])for(const fBack6 of [0,1]){
const hLow5=Math.floor((6+hLow4)/10),gLow5=Math.floor((14+gLow4)/10),fLow4=Math.floor((5+fLow3)/10);
const G5=(18+hLow5)%10+(18+hBack6)%10;
const F5=(G5+gLow5)%10+(G5+gBack6)%10;
const fBack5=Math.floor((F5+fBack6)/10),fBack4=Math.floor((9+fBack5)/10);
const A4=(9+fLow4)%10+(5+fBack4)%10;
if(!(hLow5===0&&gLow5===1&&fLow4===0&&16<=G5&&G5<=17&&13<=F5&&F5<=16&&fBack5===1&&fBack4===1&&A4===15))throw Error("local arithmetic counterexample");
rows.push({inputs:{hLow4,gLow4,fLow3,hBack6,gBack6,fBack6},hLow5,gLow5,fLow4,G5,F5,fBack5,fBack4,A4});
}
return {schema:"middle-eighteen-forward-local-arithmetic-v1",status:"PASS_LOCAL_CARRY_SANITY_ONLY",cases:rows.length,G5:[...new Set(rows.map(r=>r.G5))],F5:[...new Set(rows.map(r=>r.F5))],A4:[...new Set(rows.map(r=>r.A4))],rows,scope:"Supplementary local arithmetic only; no Lean verification or full finite-row realization is claimed.",native:0};
}
if(typeof module!=="undefined")module.exports={checkMiddleClosureArithmetic};
