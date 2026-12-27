function(){
 const twelve=[];for(const d of [9,10,11])for(const p of [0,1])for(const t of [0,1]){
  const quotient=Math.floor((d+p)/10),x=d%10+(d+p)%10,e=Math.floor((x+t)/10),h=(x+1)%10+(16+e)%10;
  const premises=d<=11&&p<=1&&t<=1&&quotient===1;
  twelve.push({d,p,t,quotient,x,e,h,premises,conclusion:h<=10,conditional:!premises||h<=10});
 }
 const hc2=[];for(const a of [9,10])for(const w of [0,1]){
  const quotient=Math.floor((a+w)/10),c=(a+1)%10+(a+w)%10,premises=a<=10&&w<=1&&quotient===1;
  hc2.push({a,w,quotient,c,premises,conclusion:c<=2,conditional:!premises||c<=2});
 }
 return {schema:"p196-late-repeated-repair-closed-case-evidence/v1",twelve,hc2,twelve_consistent:twelve.filter(x=>x.premises).length,twelve_inconsistent:twelve.filter(x=>!x.premises).length,hc2_consistent:hc2.filter(x=>x.premises).length,hc2_inconsistent:hc2.filter(x=>!x.premises).length,counterexamples:[...twelve,...hc2].filter(x=>!x.conditional),scope:"Finite arithmetic diagnostic for the exact introduced branch covers only. No Lean/native execution or physical orbit claim."};
}
