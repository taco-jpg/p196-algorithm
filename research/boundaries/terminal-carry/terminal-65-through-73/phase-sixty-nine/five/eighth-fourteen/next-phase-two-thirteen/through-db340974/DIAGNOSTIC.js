
function fourteenDiagnostic(){
const div=(a,b)=>Math.floor(a/b);
const flow=(r,s,t,z,b,c,d)=>(r===9&&s===9&&b===1&&c===1&&t===2&&z===5+d)||(r===10&&s===0&&b===0&&t===2&&z===5+d)||(r===11&&s===2&&b===0&&t===4&&d===1&&z===10)||(r===11&&s===3&&b===1&&t===5&&d===0&&z===11);
const source=(z,y,p,b)=>((z===1||z===10)&&y===2&&p===4&&b===0)||((z===1||z===10)&&y===2&&p===5&&b===1)||((z===2||z===11)&&y===3&&p===6&&b===0)||((z===5||z===14)&&y===6&&p===13&&b===1)||((z===6||z===15)&&y===7&&p===14&&b===0)||((z===6||z===15)&&y===7&&p===15&&b===1);
const rows=[];
for(let mask=0;mask<1024;mask++){
 const [c,e,f,g,h,i,j,k,l,m]=Array.from({length:10},(_,n)=>(mask>>n)&1);
 const w72=2+c,t73=8+c,A73=div(t73+e,10),u74=1+A73,v75=3+A73,p74=(t73+1)%10+(t73+e)%10,z75=(p74+div(u74,10))%10+(u74+div(p74+f,10))%10,V75=div(z75+g,10),n76=8+A73;
 const x76=z75%10+(z75+g)%10,A76=div(x76+h,10),r77=n76%10+1+div(n76+A76,10),x77=(x76+div(n76,10))%10+(n76+div(x76+h,10))%10,B77=div(x77+i,10);
 const r78=r77%10+(r77+B77)%10,x78=(x77+div(r77,10))%10+(x77+i)%10,C78=div(x78+j,10),r79=(r78+1)%10+1+div(r78+C78,10),x79=(x78+div(r78+1,10))%10+(r78+div(x78+j,10))%10,D79=div(x79+k,10);
 const z0=(r79+1)%10+(r79+D79)%10,x0=(x79+div(r79+1,10))%10+(x79+k)%10,A0=div(x0+l,10),y1=z0%10+1+div(z0+A0,10),x1=(x0+div(z0,10))%10+(z0+div(x0+l,10))%10,A1=div(x1+m,10),p2=2*y1+A1;
 const incoming=(A73===0&&u74===1&&v75===3&&V75===1&&n76===8&&r77===9)||(A73===1&&u74===2&&v75===4&&V75===0&&n76===9&&r77===10+A76);
 const gates={incoming,flow:flow(r77,r78,r79,z0,B77,C78,D79),source:source(z0,y1,p2,A1)};
 if(Object.values(gates).every(Boolean)){
 const selected=c===0&&e===0&&g===1&&w72===2&&t73===8&&A73===0&&u74===1&&v75===3&&p74===17&&z75===9&&V75===1&&n76===8&&x76===9&&r77===9&&B77===1&&r78===9&&C78===1&&r79===2&&D79===0&&z0===5&&A0===1&&y1===6&&A1===1&&p2===13;
 rows.push({mask,bits:{c,e,f,g,h,i,j,k,l,m},values:{w72,t73,A73,u74,v75,p74,z75,V75,n76,x76,A76,r77,x77,B77,r78,x78,C78,r79,x79,D79,z0,x0,A0,y1,x1,A1,p2},selected});
 }
}
return{schema:"P196_FIVE_FOURTEEN_WRAP_DIAGNOSTIC_V1",status:"FINITE_JAVASCRIPT_EVIDENCE_NOT_LEAN",tested:1024,surviving:rows.length,counterexamples:rows.filter(r=>!r.selected),rows,qualification:"The same-coordinate incoming, Flow and SourcePort predicates are retained. This checks arithmetic candidates only; actual-profile attachment and Lean compilation remain necessary."};
}