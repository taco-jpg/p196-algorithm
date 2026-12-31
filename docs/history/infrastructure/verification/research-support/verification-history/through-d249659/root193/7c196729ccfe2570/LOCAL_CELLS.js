const rows=[];
for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let x=0;x<=18;x++)for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let v=0;v<=2;v++){
 if(a+b!==1||l!==Math.floor((x+b)/10)||a!==Math.floor((x+h)/10)||v+10*(l+a)!==2*x+b+h)continue;
 const excludedBy=a===0&&x===0?"pending strict-small actual cut":a===1&&x>10?"pending actual514 fifth-sixth bound":null;
 rows.push({a,b,x,l,h,v,excludedBy});
}
const retained=rows.filter(r=>r.excludedBy===null);
const checks=[{name:"five local pre-cut cells",pass:rows.length===5},{name:"two retained cells",pass:retained.length===2},{name:"retained same51410 ports",pass:retained.every(r=>r.a===1&&r.b===0&&r.x===10&&r.l===1&&r.h===r.v&&r.v<=1)},{name:"both current zero and one remain",pass:JSON.stringify(retained.map(r=>r.v).sort())==="[0,1]"}];
return {scope:"New local cell diagnostic only; exclusions are conditional on the explicitly pending imported actual proofs.",rows,retained,checks,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,native_actions:0};
