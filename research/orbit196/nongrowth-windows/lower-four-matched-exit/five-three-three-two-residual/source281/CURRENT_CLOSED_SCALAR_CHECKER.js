function checkSource281ClosedScalars(){
 const rows=[];const add=(family,input,compatible,pass)=>rows.push({family,input,compatible,pass});
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
  let t=8+7+a,r=t%10+(t+b)%10,q=(r+1)%10+(r+c)%10;
  add("seven_rows",{a,b,c,t,r,q},true,1<=q&&q<=8&&(q!==2||t===15&&r===10&&a===0&&b===0&&c===1)&&(q!==3||t===15&&r===11&&a===0&&b===1&&c===0)&&(q!==5||t===16&&r===12&&a===1&&b===0&&c===0));
  t=9+8+a;r=t%10+(t+b)%10;q=(r+1)%10+(r+c)%10;
  add("eight_rows",{a,b,c,t,r,q},true,9<=q&&q<=16&&(q!==9||t===17&&r===14&&a===0&&b===0&&c===0)&&(q!==11||t===17&&r===15&&a===0&&b===1&&c===0)&&(q!==14||t===18&&r===16&&a===1&&b===0&&c===1));
 }
 for(const u of[7,8])for(let a=0;a<2;a++)for(let b=0;b<2;b++){const t=(u+1)%10+(u+a)%10,r=t%10+(t+b)%10;add("seven_eight_outgoing",{u,a,b,t,r},true,Math.floor((u+1)/10)===0&&Math.floor(t/10)===1&&Math.floor((r+1)/10)===1);}
 for(let q=0;q<=18;q++)for(let d=0;d<2;d++)for(let dd=0;dd<20;dd++){const v=(q+1)%10+(14+d)%10,compatible=d===Math.floor((q+dd)/10)&&v<=4;add("fourteen_next_Q_nine",{q,d,dd,v},compatible,!compatible||q===9&&d===0&&dd===0&&v===4);}
 for(let e=0;e<2;e++)for(let f=0;f<2;f++){const v=4+(4+e),compatible=Math.floor((v+f)/10)===0&&(v+1)%10+(v+f)%10<=9;add("four_future_C_nine",{e,f,v},compatible,!compatible||v===9&&e===1&&f===0);}
 return{schema:"source281-current-closed-scalar-data-v1",cases:rows.length,pass:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),rows,qualification:"Closed necessary arithmetic cases only, not Lean execution or admissible histories. For the Q14 helper, d≤1 and d=(q+dd)/10 imply dd<20, so that recorded bound covers the remaining Nat variable."};
}