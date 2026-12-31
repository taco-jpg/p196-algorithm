function checkNew27812Cells(){
const rows=[];for(let b=0;b<=1;b++)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++)for(let r=0;r<=1;r++){
if(12===(x+b)%10+(3+9*b+z)%10&&z===Math.floor((x+r)/10))rows.push({b,x,z,r});
}
const smallPhysical=[];for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)for(let k=0;k<=1;k++)if(12===(9+l)%10+(3+h)%10&&h===Math.floor((9+k)/10))smallPhysical.push({low3:l,far3:h,far4:k});
const fifth=[];for(let x=0;x<=18;x++)for(let far5=0;far5<=1;far5++){
const low5=Math.floor((x+1)/10),far4=Math.floor((x+far5)/10),out=(x+1)%10+(x+far5)%10;
if(far4===0&&out===4)fifth.push({x,low4:1,far4,low5,far5,out});
}
const checks=[
{id:"new-source-cases",pass:rows.length===5&&rows.every(a=>(a.x===9&&a.b===0&&a.z===0&&a.r===0)||(a.x===18&&a.z===1))},
{id:"rejected-b-zero-overclaim",pass:rows.some(a=>a.b===1&&a.x===18)},
{id:"actual-small-ports",pass:smallPhysical.length===1&&smallPhysical[0].low3===0&&smallPhysical[0].far3===0&&smallPhysical[0].far4===0},
{id:"same-ng-fifth",pass:fifth.length===1&&fifth[0].x===1&&fifth[0].low5===0&&fifth[0].far5===1}
];
return {schema:"p196-new-27812-local-cell-evidence-v1",scope:"Only the new isolated fourth12 source cell, actual small-case reflected port, and selected nongrowing fifth cell. No accepted inverse enumeration or orbit/graph computation.",rows,smallPhysical,fifth,checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,occurrence_claim:false,native_actions:0};
}